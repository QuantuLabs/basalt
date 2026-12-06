use super::*;
use sol::{put, vault};
use std::panic::{AssertUnwindSafe, catch_unwind};

const W: u8 = 0x40;
const S: u8 = 0x80;
const RENT: Address = address!("SysvarRent111111111111111111111111111111111");

pub(super) fn run(demo: &mut Demo, key: &SlhKey, probe: bool) {
    if probe {
        demo.group("C1_reentry", |demo| reentry(demo, key));
    } else {
        demo.skip("C1_reentry", "probe ELF not provided");
    }
    demo.group("C2_rent_variants", |demo| rent_variants(demo, key));
    demo.group("C3_record_elsewhere", |demo| record_elsewhere(demo, key));
    demo.group("C4_largest_shapes", |demo| largest(demo, key, probe));
    demo.group("C5_initialize_matrix", |demo| initialize_matrix(demo, key));
    demo.group("C5_withdraw3_matrix", |demo| withdraw3_matrix(demo, key));
}

/// An `execute` of the probe that calls `inner` (forward opcode 3) with the same accounts and flags.
fn forward(wallet: &Wallet, receipt: Address, sponsor: Address, nonce: u64, inner: &Instruction) -> Instruction {
    let mut extra = vec![ro(inner.program_id)];
    let mut metas = vec![4u8];
    for m in &inner.accounts {
        let index = if m.pubkey == wallet.address {
            0
        } else if m.pubkey == sponsor {
            3
        } else {
            extra.push(AccountMeta { pubkey: m.pubkey, is_signer: false, is_writable: m.is_writable });
            extra.len() as u8 + 3
        };
        metas.push(index | if m.is_writable { W } else { 0 } | if m.is_signer { S } else { 0 });
    }
    wallet.execute(receipt, sponsor, PROBE, nonce, EXPIRY, &metas, &[&[3u8][..], &inner.data].concat(), extra)
}

/// C1: Basalt called again from the program its `execute` calls.
fn reentry(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = vault(demo, "C1", 0x11, key)?;
    let planned = vault(demo, "C1_plan", 0x12, key)?;
    let recipient = Keypair::new().pubkey();
    let (head, claims) = plan::chain(&planned, &[(recipient, AMOUNT)], 1, EXPIRY);
    plan::authorize(demo, "C1_plan", key, planned, 0, EXPIRY, head)?;
    let outer = Receipt::new(payer, "basalt-recpt-C1o");

    let memo = Instruction { program_id: MEMO, accounts: vec![AccountMeta::new_readonly(payer, true)], data: b"C1".to_vec() };
    let ix = forward(&wallet, outer.address, payer, 0, &memo);
    key.wallet(&outer, &wallet.execute_digest(&ix))?.verify(demo, "C1_forward_verify")?;
    demo.accept("C1_probe_forwards_call_accepted", Tx::v1(&[ix]), |demo, _| {
        equal(wallet.nonce(demo)?, 1).map(|_| Value::Null)
    })?;

    let inner_w = Receipt::new(payer, "basalt-recpt-C1w");
    let inner_e = Receipt::new(payer, "basalt-recpt-C1e");
    key.wallet(&inner_w, &wallet.withdrawal_digest(payer, recipient, AMOUNT, 2, EXPIRY))?.verify(demo, "C1_inner_withdraw_verify")?;
    let inner_execute = wallet.execute(inner_e.address, payer, MEMO, 2, EXPIRY, &[], b"C1", vec![]);
    key.wallet(&inner_e, &wallet.execute_digest(&inner_execute))?.verify(demo, "C1_inner_execute_verify")?;
    let inners = [
        ("withdraw", wallet.withdraw(inner_w.address, payer, recipient, AMOUNT, 2, EXPIRY)),
        ("execute", inner_execute),
        ("close", inner_w.close()),
        ("claim", claims[0].clone()),
    ];
    let t = [wallet.address, planned.address, recipient, outer.address, inner_w.address, inner_e.address];
    for (name, inner) in inners {
        let ix = forward(&wallet, outer.address, payer, 1, &inner);
        key.wallet(&outer, &wallet.execute_digest(&ix))?.verify(demo, &format!("C1_{name}_verify"))?;
        demo.reject_ix(&format!("C1_execute_calls_{name}_refused"), ix, ReentrancyNotAllowed, &t)?;
    }
    wallet.check(demo, DEPOSIT, 1, None)?;
    planned.check(demo, DEPOSIT, 1, Some((head, EXPIRY)))
}

fn set_rent(demo: &mut Demo, rate: u64, threshold: f64) -> Result<()> {
    let mut account = demo.svm.get_account(&RENT).ok_or("rent sysvar missing")?;
    account.data[..8].copy_from_slice(&rate.to_le_bytes());
    account.data[8..16].copy_from_slice(&threshold.to_le_bytes());
    demo.svm.set_account(RENT, account).map_err(|e| format!("{e:?}").into())
}

/// Submit and classify: accepted with the vault alive, refused by the runtime rent rule, or a host panic.
fn observe(demo: &mut Demo, label: &str, ixs: &[Instruction], vault: Address, alive: bool) -> Result<()> {
    let before = demo.svm.get_account(&vault);
    let run = catch_unwind(AssertUnwindSafe(|| demo.submit(Tx::v1(ixs))));
    let skipped = |demo: &Demo, reason: String| {
        println!("{}", json!({"stage": label, "status": "NOT_EXPRESSIBLE", "elf_sha256": demo.elf_sha256, "reason": reason}));
    };
    let outcome = match run {
        Err(panic) => {
            let text = panic.downcast_ref::<String>().cloned().or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
            skipped(demo, format!("LiteSVM host panicked: {text}"));
            return Ok(());
        }
        Ok(outcome) => outcome?,
    };
    if outcome.metadata.logs.is_empty() {
        skipped(demo, format!("refused before any program ran: {:?}", outcome.error));
        return Ok(());
    }
    let after = demo.svm.get_account(&vault);
    let check = match &outcome.error {
        None => match &after {
            Some(a) if a.lamports >= 1 && a.owner == BASALT && a.data.len() == before.as_ref().map_or(0, |b| b.data.len()) => {
                Ok(json!({"vault_lamports_before": before.map(|b| b.lamports), "vault_lamports_after": a.lamports}))
            }
            None if !alive => Ok(json!({"closed": true})),
            _ => Err("vault account not alive after an accepted exit".into()),
        },
        Some(TransactionError::InsufficientFundsForRent { .. }) if after == before => Ok(json!({"refused_by": "runtime rent rule"})),
        Some(_) => Err("refused other than by the runtime rent rule".into()),
    };
    let expected = outcome.error.clone();
    demo.record(label, &outcome, expected, check)
}

/// C2: Rent sysvar values the program cannot turn into a floor, and thresholds other than 1 and 2.
fn rent_variants(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let normal = demo.svm.get_account(&RENT).ok_or("rent sysvar missing")?;
    let rate = u64::from_le_bytes(normal.data[..8].try_into()?);
    let over = u64::MAX / (128 + VAULT_LEN as u64) + 1;
    let variants: [(&str, u64, f64); 5] = [
        ("threshold_0", rate, 0.0),
        ("threshold_1_5", rate, 1.5),
        ("rate_max_threshold_2", u64::MAX, 2.0),
        ("rate_overflow_threshold_1_5", over, 1.5),
        ("rate_max_threshold_0", u64::MAX, 0.0),
    ];
    for (i, (name, rate, threshold)) in variants.into_iter().enumerate() {
        let tag = 0x20 + 2 * i as u8;
        let label = format!("C2_{name}");
        let wallet = vault(demo, &label, tag, key)?;
        let planned = vault(demo, &format!("{label}_plan"), tag + 1, key)?;
        let recipient = Keypair::new().pubkey();
        let r = Receipt::new(payer, &format!("basalt-recpt-C2{i}"));
        let floor = |len: usize| (((128 + len as u64) * rate) as f64 * threshold) as u64;
        let fixed = i < 2;
        let (kept, kept_plan) = if fixed { (floor(VAULT_LEN).max(1), floor(PLAN_VAULT_LEN).max(1)) } else { (1, 1) };
        let amount = DEPOSIT - kept;
        let (head, claims) = plan::chain(&planned, &[(recipient, DEPOSIT - kept_plan)], 1, EXPIRY);
        plan::authorize(demo, &format!("{label}_plan"), key, planned, 0, EXPIRY, head)?;
        key.wallet(&r, &wallet.withdrawal_digest(payer, recipient, amount, 0, EXPIRY))?.verify(demo, &format!("{label}_verify"))?;
        let spare = Receipt::new(payer, &format!("basalt-recpt-C2{}", i + 5));
        demo.send(&format!("{label}_spare_receipt"), &[spare.create(demo)])?;
        let withdraw = wallet.withdraw(r.address, payer, recipient, amount, 0, EXPIRY);
        set_rent(demo, rate, threshold)?;
        let result = (|| {
            if fixed {
                let more = wallet.withdraw(r.address, payer, recipient, amount + 1, 0, EXPIRY);
                demo.reject_ix(&format!("{label}_withdraw_below_floor_refused"), more, InsufficientFunds, &[wallet.address, recipient])?;
                demo.accept(&format!("{label}_withdraw_to_floor_accepted"), Tx::v1(&[withdraw]), |demo, _| {
                    wallet.check(demo, kept, 1, None).map(|_| json!({"floor": kept}))
                })?;
                demo.accept(&format!("{label}_claim_to_floor_accepted"), Tx::v1(&claims), |demo, _| {
                    planned.check(demo, kept_plan, 2, Some((EMPTY, 0))).map(|_| json!({"floor": kept_plan}))
                })?;
                let before = demo.balance(payer);
                let rent = demo.balance(spare.address);
                demo.accept(&format!("{label}_close_accepted"), Tx::v1(&[spare.close()]), move |demo, meta| {
                    equal(demo.balance(payer) + meta.fee, before + rent).map(|_| Value::Null)
                })
            } else {
                observe(demo, &format!("{label}_withdraw_all_but_one"), &[withdraw], wallet.address, true)?;
                observe(demo, &format!("{label}_claim_all_but_one"), &claims, planned.address, true)?;
                observe(demo, &format!("{label}_close"), &[spare.close()], spare.address, false)
            }
        })();
        demo.svm.set_account(RENT, normal.clone()).map_err(|e| format!("{e:?}"))?;
        result?;
    }
    let mut short = normal.clone();
    short.data.truncate(8);
    let set = demo.svm.set_account(RENT, short);
    let reason = format!("LiteSVM set_account of an 8-byte Rent account: {set:?}");
    demo.svm.set_account(RENT, normal).map_err(|e| format!("{e:?}"))?;
    println!("{}", json!({"stage": "C2_rent_account_short", "status": if set.is_err() { "NOT_EXPRESSIBLE" } else { "OBSERVED" }, "elf_sha256": demo.elf_sha256, "reason": reason}));
    Ok(())
}

/// C3: a Basalt-owned copy of a wallet record at an address not derived from its key.
fn record_elsewhere(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = vault(demo, "C3", 0x13, key)?;
    let planned = vault(demo, "C3_plan", 0x14, key)?;
    let recipient = Keypair::new().pubkey();
    let (head, claims) = plan::chain(&planned, &[(recipient, AMOUNT)], 1, EXPIRY);
    plan::authorize(demo, "C3_plan", key, planned, 0, EXPIRY, head)?;
    let r = Receipt::new(payer, "basalt-recpt-C3r");
    for (len, source, nonce) in [(VAULT_LEN, wallet, 0u64), (PLAN_VAULT_LEN, planned, 1)] {
        let data = demo.svm.get_account(&source.address).ok_or("vault missing")?.data;
        equal(data.len(), len)?;
        let copy = put(demo, BASALT, data)?;
        let ixs = [
            ("withdraw", source.withdraw(r.address, payer, recipient, AMOUNT, nonce, EXPIRY)),
            ("authorize", source.authorize(r.address, payer, nonce, EXPIRY, &EMPTY)),
            ("claim", claims[0].clone()),
            ("execute", source.execute(r.address, payer, MEMO, nonce, EXPIRY, &[], b"C3", vec![])),
        ];
        for (name, mut ix) in ixs {
            if name != "claim" {
                key.wallet(&r, &digest_at(&source, copy, &ix, name))?.verify(demo, &format!("C3_{len}_{name}_verify"))?;
            }
            ix.accounts[0].pubkey = copy;
            demo.reject_ix(&format!("C3_{len}_{name}_record_elsewhere_refused"), ix, InvalidSeeds, &[copy, source.address, recipient, r.address])?;
        }
    }
    Ok(())
}

/// The digest of `ix` as if `copy` were its vault, so only the address decides.
fn digest_at(source: &Wallet, copy: Address, ix: &Instruction, name: &str) -> [u8; 32] {
    let scope = logic::Scope { domain: &source.domain, program: BASALT.as_array(), vault: copy.as_array(), key: &source.key };
    let d = &ix.data[1..];
    let word = |i: usize| u64::from_le_bytes(d[i..i + 8].try_into().unwrap());
    let sponsor = ix.accounts[if name == "authorize" { 2 } else { 3 }].pubkey;
    match name {
        "withdraw" => hash(&logic::withdraw_message(&scope, sponsor.as_array(), ix.accounts[1].pubkey.as_array(), word(0), word(8), word(16))),
        "authorize" => hash(&logic::plan_message(&scope, sponsor.as_array(), word(0), word(8), d[16..48].try_into().unwrap())),
        _ => wallet::execute_digest(&scope, ix),
    }
}

fn set_nonce(demo: &mut Demo, wallet: &Wallet, nonce: u64, head: Option<[u8; 32]>) -> Result<()> {
    let mut account = demo.svm.get_account(&wallet.address).ok_or("vault missing")?;
    account.data[72..80].copy_from_slice(&nonce.to_le_bytes());
    if let Some(head) = head {
        account.data[81..113].copy_from_slice(&head);
    }
    demo.svm.set_account(wallet.address, account).map_err(|e| format!("{e:?}").into())
}

fn set_lamports(demo: &mut Demo, address: Address, lamports: u64) -> Result<()> {
    let mut account = demo.svm.get_account(&address).unwrap_or_default();
    account.lamports = lamports;
    demo.svm.set_account(address, account).map_err(|e| format!("{e:?}").into())
}

/// C4: the widest `execute`, the last request number, and lamport sums at u64::MAX.
fn largest(demo: &mut Demo, key: &SlhKey, probe: bool) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = vault(demo, "C4", 0x15, key)?;
    let r = Receipt::new(payer, "basalt-recpt-C4r");
    if probe {
        let mut extra = vec![ro(BASALT)];
        extra.extend((0..59).map(|_| ro(Keypair::new().pubkey())));
        let mut metas: Vec<u8> = (4..64).collect();
        metas.push(63);
        let ix = wallet.execute(r.address, payer, PROBE, 0, EXPIRY, &metas, &[0], extra);
        key.wallet(&r, &wallet.execute_digest(&ix))?.verify(demo, "C4_60_further_verify")?;
        demo.accept("C4_60_further_accounts_61_entries_last_index_63_accepted", Tx::v1(&[ix]), |demo, _| {
            equal(wallet.nonce(demo)?, 1).map(|_| Value::Null)
        })?;
    } else {
        demo.skip("C4_60_further_accounts_61_entries_last_index_63_accepted", "probe ELF not provided");
    }

    let recipient = Keypair::new().pubkey();
    let t = [wallet.address, recipient, r.address];
    let last = u64::MAX;
    set_nonce(demo, &wallet, last - 1, None)?;
    key.wallet(&r, &wallet.withdrawal_digest(payer, recipient, AMOUNT, last - 1, EXPIRY))?.verify(demo, "C4_nonce_max_minus_1_verify")?;
    let lamports = demo.balance(wallet.address);
    demo.accept("C4_withdraw_at_nonce_max_minus_1_accepted", Tx::v1(&[wallet.withdraw(r.address, payer, recipient, AMOUNT, last - 1, EXPIRY)]), |demo, _| {
        wallet.check(demo, lamports - AMOUNT, last, None).map(|_| Value::Null)
    })?;
    let execute = wallet.execute(r.address, payer, MEMO, last, EXPIRY, &[], b"C4", vec![]);
    let signed = [
        ("withdraw", wallet.withdraw(r.address, payer, recipient, AMOUNT, last, EXPIRY), wallet.withdrawal_digest(payer, recipient, AMOUNT, last, EXPIRY)),
        ("authorize", wallet.authorize(r.address, payer, last, EXPIRY, &EMPTY), wallet.plan_digest(payer, last, EXPIRY, &EMPTY)),
        ("execute", execute.clone(), wallet.execute_digest(&execute)),
    ];
    for (name, ix, digest) in signed {
        key.wallet(&r, &digest)?.verify(demo, &format!("C4_{name}_nonce_max_verify"))?;
        demo.reject_ix(&format!("C4_{name}_at_nonce_max_refused"), ix, ArithmeticOverflow, &t)?;
    }
    wallet.check(demo, lamports - AMOUNT, last, None)?;

    let planned = vault(demo, "C4_plan", 0x16, key)?;
    let (head, _) = plan::chain(&planned, &[(recipient, AMOUNT)], 1, EXPIRY);
    plan::authorize(demo, "C4_plan", key, planned, 0, EXPIRY, head)?;
    let link = planned.link(recipient, AMOUNT, last, EXPIRY, &EMPTY);
    set_nonce(demo, &planned, last, Some(link))?;
    planned.check(demo, DEPOSIT, last, Some((link, EXPIRY)))?;
    demo.reject_ix("C4_claim_at_nonce_max_refused", planned.claim(recipient, AMOUNT, last, &EMPTY), ArithmeticOverflow, &[planned.address, recipient])?;

    let full = Keypair::new().pubkey();
    set_lamports(demo, full, u64::MAX - AMOUNT + 1)?;
    let fresh = vault(demo, "C4_sum", 0x17, key)?;
    key.wallet(&r, &fresh.withdrawal_digest(payer, full, AMOUNT, 0, EXPIRY))?.verify(demo, "C4_recipient_sum_verify")?;
    demo.reject_ix("C4_withdraw_recipient_sum_over_max_refused", fresh.withdraw(r.address, payer, full, AMOUNT, 0, EXPIRY), ArithmeticOverflow, &[fresh.address, full, r.address])?;
    let summed = vault(demo, "C4_sum_plan", 0x18, key)?;
    let (head, claims) = plan::chain(&summed, &[(full, AMOUNT)], 1, EXPIRY);
    plan::authorize(demo, "C4_sum_plan", key, summed, 0, EXPIRY, head)?;
    demo.reject("C4_claim_recipient_sum_over_max_refused", Tx::v1(&claims), ArithmeticOverflow, &[summed.address, full])?;

    let a = Keypair::new();
    let sa = a.pubkey();
    demo.svm.airdrop(&sa, 1_000_000_000).map_err(|e| format!("{e:?}"))?;
    let ra = Receipt::new(sa, "basalt-recpt-C4a");
    demo.accept("C4_sponsor_receipt_create", Tx::v1(&[ra.create(demo)]).cosigned(&[&a]), |_, _| Ok(Value::Null))?;
    let held = demo.balance(ra.address);
    set_lamports(demo, sa, u64::MAX - held + 1)?;
    demo.reject("C4_close_sponsor_sum_over_max_refused", Tx::v1(&[ra.close()]).cosigned(&[&a]), ArithmeticOverflow, &[sa, ra.address])?;
    set_lamports(demo, sa, u64::MAX - held)?;
    demo.accept("C4_close_sponsor_sum_at_max_accepted", Tx::v1(&[ra.close()]).cosigned(&[&a]), |demo, _| {
        equal((demo.balance(sa), demo.balance(ra.address)), (u64::MAX, 0)).map(|_| Value::Null)
    })
}

fn signing<'k>(ix: &Instruction, a: &'k Keypair) -> Vec<&'k Keypair> {
    if ix.accounts.iter().any(|m| m.is_signer && m.pubkey == a.pubkey()) { vec![a] } else { vec![] }
}

/// C5: `initialize` with each account missing, read-only, unsigned, of another owner, or repeated.
fn initialize_matrix(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let a = Keypair::new();
    let sa = a.pubkey();
    demo.svm.airdrop(&sa, 1_000_000_000).map_err(|e| format!("{e:?}"))?;
    let fresh = Wallet::new(sol::domain(0x19), key.public);
    let base = fresh.initialize(sa);
    let t = [fresh.address, sa];
    let mut cases: Vec<(String, Instruction, InstructionError)> = Vec::new();
    for (i, name) in ["payer", "vault", "system"].into_iter().enumerate() {
        let mut ix = base.clone();
        ix.accounts.remove(i);
        cases.push((format!("missing_{name}"), ix, InvalidArgument));
    }
    for (i, name) in [(0, "payer"), (1, "vault")] {
        let mut ix = base.clone();
        ix.accounts[i].is_writable = false;
        cases.push((format!("{name}_read_only"), ix, InvalidArgument));
    }
    let mut ix = base.clone();
    ix.accounts[0].is_signer = false;
    cases.push(("payer_not_signer".into(), ix, MissingRequiredSignature));
    for (name, from, to) in [("payer_as_vault", 0, 1), ("vault_as_system", 1, 2), ("payer_as_system", 0, 2)] {
        let mut ix = base.clone();
        ix.accounts[to].pubkey = ix.accounts[from].pubkey;
        cases.push((format!("duplicate_{name}"), ix, InvalidArgument));
    }
    for (name, ix, error) in cases {
        let signers = signing(&ix, &a);
        demo.reject(&format!("C5_initialize_{name}_refused"), Tx::v1(std::slice::from_ref(&ix)).cosigned(&signers), error, &t)?;
    }

    let mut account = demo.svm.get_account(&sa).ok_or("payer missing")?;
    account.owner = PROBE;
    demo.svm.set_account(sa, account.clone()).map_err(|e| format!("{e:?}"))?;
    let result = demo.reject("C5_initialize_payer_other_owner_refused", Tx::v1(std::slice::from_ref(&base)).cosigned(&[&a]), ExternalAccountLamportSpend, &t);
    account.owner = system::ID;
    demo.svm.set_account(sa, account).map_err(|e| format!("{e:?}"))?;
    result?;
    let lamports = demo.rent(0);
    demo.svm.set_account(fresh.address, solana_account::Account { lamports, data: vec![], owner: BASALT, executable: false, rent_epoch: 0 }).map_err(|e| format!("{e:?}"))?;
    demo.reject("C5_initialize_vault_other_owner_refused", Tx::v1(std::slice::from_ref(&base)).cosigned(&[&a]), InvalidAccountData, &t)?;
    demo.svm.set_account(fresh.address, solana_account::Account::default()).map_err(|e| format!("{e:?}"))?;

    let mut writable = base.clone();
    writable.accounts[2].is_writable = true;
    demo.accept("C5_initialize_system_marked_writable_accepted", Tx::v1(&[writable]).cosigned(&[&a]), |demo, _| {
        fresh.check(demo, demo.rent(VAULT_LEN), 0, None).map(|_| Value::Null)
    })
}

/// C5: the three-account `withdraw` (recipient = sponsor) with each account missing, read-only, of another owner, or repeated.
fn withdraw3_matrix(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let a = Keypair::new();
    let sa = a.pubkey();
    demo.svm.airdrop(&sa, 1_000_000_000).map_err(|e| format!("{e:?}"))?;
    let wallet = vault(demo, "C5w", 0x1A, key)?;
    let r = Receipt::new(payer, "basalt-recpt-C5w");
    key.wallet(&r, &wallet.withdrawal_digest(sa, sa, AMOUNT, 0, EXPIRY))?.verify(demo, "C5_withdraw3_verify")?;
    let base = wallet.withdraw(r.address, sa, sa, AMOUNT, 0, EXPIRY);
    equal(base.accounts.len(), 3)?;
    let t = [wallet.address, sa, r.address];
    let mut cases: Vec<(String, Instruction, InstructionError)> = Vec::new();
    for (i, name) in ["vault", "recipient", "receipt"].into_iter().enumerate() {
        let mut ix = base.clone();
        ix.accounts.remove(i);
        cases.push((format!("missing_{name}"), ix, InvalidArgument));
    }
    for (i, name) in [(0, "vault"), (1, "recipient")] {
        let mut ix = base.clone();
        ix.accounts[i].is_writable = false;
        cases.push((format!("{name}_read_only"), ix, InvalidArgument));
    }
    for (name, from, to) in [("vault_as_recipient", 0, 1), ("vault_as_receipt", 0, 2), ("recipient_as_receipt", 1, 2)] {
        let mut ix = base.clone();
        ix.accounts[to] = ix.accounts[from].clone();
        cases.push((format!("duplicate_{name}"), ix, InvalidArgument));
    }
    let copy = put(demo, system::ID, r.data(demo).ok_or("receipt missing")?)?;
    let mut ix = base.clone();
    ix.accounts[2].pubkey = copy;
    cases.push(("receipt_other_owner".into(), ix, Custom(1)));
    for (name, ix, error) in cases {
        let signers = signing(&ix, &a);
        demo.reject(&format!("C5_withdraw3_{name}_refused"), Tx::v1(std::slice::from_ref(&ix)).cosigned(&signers), error, &t)?;
    }

    let normal = demo.svm.get_account(&wallet.address).ok_or("vault missing")?;
    let mut moved = normal.clone();
    moved.owner = system::ID;
    demo.svm.set_account(wallet.address, moved).map_err(|e| format!("{e:?}"))?;
    let result = demo.reject("C5_withdraw3_vault_other_owner_refused", Tx::v1(std::slice::from_ref(&base)).cosigned(&[&a]), InvalidAccountData, &t);
    demo.svm.set_account(wallet.address, normal).map_err(|e| format!("{e:?}"))?;
    result?;

    let mut account = demo.svm.get_account(&sa).ok_or("sponsor missing")?;
    account.owner = PROBE;
    demo.svm.set_account(sa, account).map_err(|e| format!("{e:?}"))?;
    let before = demo.balance(sa);
    demo.accept("C5_withdraw3_recipient_other_owner_accepted", Tx::v1(&[base]).cosigned(&[&a]), |demo, _| {
        wallet.check(demo, DEPOSIT - AMOUNT, 1, None)?;
        equal(demo.balance(sa), before + AMOUNT).map(|_| Value::Null)
    })?;
    Ok(())
}
