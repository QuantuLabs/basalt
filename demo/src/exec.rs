use super::*;
use sol::{domain, put};

const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const ATA: Address = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
pub(super) const CORE: Address = address!("CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d");
const W: u8 = 0x40;
const S: u8 = 0x80;

/// One signed call: target, meta bytes, call data, and the accounts after vault, receipt, target.
#[derive(Clone)]
struct Call {
    target: Address,
    metas: Vec<u8>,
    data: Vec<u8>,
    extra: Vec<AccountMeta>,
}

impl Call {
    fn ix(&self, wallet: &Wallet, receipt: Address, nonce: u64, expiry: u64) -> Instruction {
        wallet.execute(receipt, self.target, nonce, expiry, &self.metas, &self.data, self.extra.clone())
    }
}

fn ata(owner: &Address, mint: &Address, program: &Address) -> Address {
    Address::find_program_address(&[owner.as_ref(), program.as_ref(), mint.as_ref()], &ATA).0
}

fn create_ata(payer: Address, owner: Address, mint: Address, program: Address) -> Instruction {
    Instruction {
        program_id: ATA,
        accounts: vec![
            AccountMeta::new(payer, true), rw(ata(&owner, &mint, &program)), ro(owner), ro(mint),
            ro(system::ID), ro(program),
        ],
        data: vec![],
    }
}

fn mint_to(program: Address, mint: Address, account: Address, authority: Address, amount: u64) -> Instruction {
    Instruction {
        program_id: program,
        accounts: vec![rw(mint), rw(account), AccountMeta::new_readonly(authority, true)],
        data: [&[7u8][..], &amount.to_le_bytes()].concat(),
    }
}

/// A mint with `authority`; Token-2022 mints with `fee` carry a TransferFeeConfig (bps, max).
fn mint(demo: &mut Demo, program: Address, decimals: u8, authority: Address, fee: Option<(u16, u64)>) -> Result<Address> {
    let mut data = vec![0u8; if fee.is_some() { 278 } else { 82 }];
    data[..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..36].copy_from_slice(authority.as_ref());
    data[44] = decimals;
    data[45] = 1;
    if let Some((bps, max)) = fee {
        data[165] = 1;
        data[166..168].copy_from_slice(&1u16.to_le_bytes());
        data[168..170].copy_from_slice(&108u16.to_le_bytes());
        for at in [170 + 72, 170 + 90] {
            data[at + 8..at + 16].copy_from_slice(&max.to_le_bytes());
            data[at + 16..at + 18].copy_from_slice(&bps.to_le_bytes());
        }
    }
    put(demo, program, data)
}

fn amount(demo: &Demo, account: &Address) -> u64 {
    demo.svm.get_account(account).map_or(0, |a| u64::from_le_bytes(a.data[64..72].try_into().unwrap()))
}

fn transfer_checked(program: Address, from: Address, mint: Address, to: Address, amount: u64, decimals: u8) -> Call {
    Call {
        target: program,
        metas: vec![3 | W, 4, 5 | W, S],
        data: [&[12u8][..], &amount.to_le_bytes(), &[decimals]].concat(),
        extra: vec![rw(from), ro(mint), rw(to)],
    }
}

struct Ctx<'a> {
    key: &'a SlhKey,
    wallet: Wallet,
    receipt: Receipt,
}

impl Ctx<'_> {
    /// Sign and run `call` at the vault's nonce in three V1 transactions.
    fn run(&self, demo: &mut Demo, label: &str, call: &Call, check: impl FnOnce(&Demo) -> Result<Value>) -> Result<()> {
        let nonce = self.wallet.nonce(demo)?;
        let ix = call.ix(&self.wallet, self.receipt.address, nonce, EXPIRY);
        let p = self.key.wallet(&self.receipt, &self.wallet.execute_digest(&ix))?;
        let mut tx3 = p.stage(demo, label, vec![], 5, false)?;
        tx3.extend([ix, self.receipt.close()]);
        let wallet = self.wallet;
        demo.accept(&format!("{label}_tx3_execute"), Tx::v1(&tx3), move |demo, _| {
            equal(wallet.nonce(demo)?, nonce + 1)?;
            check(demo)
        })
    }

    /// Leave the receipt verified for `ix`'s digest under `scope`.
    fn verify(&self, demo: &mut Demo, label: &str, digest: [u8; 32]) -> Result<()> {
        self.key.wallet(&self.receipt, &digest)?.verify(demo, label)
    }
}

pub(super) fn run(demo: &mut Demo, key: &SlhKey, other: &SlhKey, core: bool, probe: bool) {
    demo.group("E_execute", |demo| tokens(demo, key, core));
    demo.group("E_refusals", |demo| refusals(demo, key, other, probe));
    demo.group("G_domains", |demo| domains(demo, key));
    demo.group("V_receipt_named", |demo| receipt_named(demo, key));
}

fn tokens(demo: &mut Demo, key: &SlhKey, core: bool) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = Wallet::new(domain(0xE0), key.public);
    let v = wallet.address;
    let owner = Keypair::new().pubkey();
    let spl = mint(demo, TOKEN, 6, payer, None)?;
    let t22 = mint(demo, TOKEN_2022, 6, payer, None)?;
    let fee = mint(demo, TOKEN_2022, 6, payer, Some((100, 5_000)))?;
    let nft = mint(demo, TOKEN, 0, payer, None)?;
    let mints = [(spl, TOKEN, 1_000_000), (t22, TOKEN_2022, 1_000_000), (fee, TOKEN_2022, 1_000_000), (nft, TOKEN, 1)];
    demo.fund_vault("E_prefund", wallet, DEPOSIT)?;
    for (i, &(m, program, units)) in mints.iter().enumerate() {
        demo.send(&format!("E_receive_before_init_{i}"), &[create_ata(payer, v, m, program), mint_to(program, m, ata(&v, &m, &program), payer, units), create_ata(payer, owner, m, program)])?;
    }
    let asset = Keypair::new();
    if core {
        let name = b"Basalt test asset";
        let data = [&[0u8, 0][..], &(name.len() as u32).to_le_bytes(), name, &0u32.to_le_bytes(), &[0]].concat();
        let create = Instruction {
            program_id: CORE,
            accounts: vec![
                AccountMeta::new(asset.pubkey(), true), ro(CORE), ro(CORE), AccountMeta::new(payer, true),
                ro(v), ro(CORE), ro(system::ID), ro(CORE),
            ],
            data,
        };
        demo.accept("E_core_asset_to_vault_before_init", Tx::v1(&[create]).cosigned(&[&asset]), |demo, _| {
            let a = demo.svm.get_account(&asset.pubkey()).ok_or("asset missing")?;
            equal((a.owner, a.data[0], &a.data[1..33]), (CORE, 1, v.as_ref()))?;
            Ok(Value::Null)
        })?;
    }
    demo.initialize("E_initialize", wallet, DEPOSIT)?;
    let ctx = Ctx { key, wallet, receipt: Receipt::new(payer, "basalt-receipt-E") };
    let names = ["spl_token", "token_2022", "token_2022_transfer_fee", "nft"];
    for (i, &(m, program, units)) in mints.iter().enumerate() {
        let (from, to) = (ata(&v, &m, &program), ata(&owner, &m, &program));
        let sent = if units == 1 { 1 } else { 100_000 };
        let decimals = if units == 1 { 0 } else { 6 };
        let received = if m == fee { sent - sent / 100 } else { sent };
        ctx.run(demo, &format!("E_{}", names[i]), &transfer_checked(program, from, m, to, sent, decimals), |demo| {
            equal((amount(demo, &from), amount(demo, &to)), (units - sent, received))?;
            equal(demo.balance(v), DEPOSIT)?;
            Ok(json!({"sent": sent, "received": received}))
        })?;
    }
    let empty = ata(&v, &nft, &TOKEN);
    let rent = demo.balance(empty);
    let close = Call { target: TOKEN, metas: vec![3 | W, W | S, W | S], data: vec![9], extra: vec![rw(empty)] };
    ctx.run(demo, "E_close_empty_token_account", &close, |demo| {
        equal((demo.balance(empty), demo.balance(v)), (0, DEPOSIT + rent))?;
        Ok(json!({"vault_gained": rent}))
    })?;
    if core {
        let new_owner = Keypair::new().pubkey();
        let call = Call { target: CORE, metas: vec![3 | W, 2, W | S, 2, 4, 2, 2], data: vec![14, 0], extra: vec![rw(asset.pubkey()), ro(new_owner)] };
        ctx.run(demo, "E_core_transfer_v1", &call, |demo| {
            let a = demo.svm.get_account(&asset.pubkey()).ok_or("asset missing")?;
            equal(&a.data[1..33], new_owner.as_ref())?;
            Ok(Value::Null)
        })?;
        demo.note("E_receive_before_initialize_then_send", true, "tokens and Core asset sent to the vault address before initialize were sent out by execute");
    } else {
        demo.skip("E_core_transfer_v1", "SKIPPED: fixture missing");
    }

    let (head, _) = plan::chain(&wallet, &[(owner, 1)], wallet.nonce(demo)? + 1, EXPIRY);
    plan::authorize(demo, "E_plan", key, wallet, wallet.nonce(demo)?, EXPIRY, head)?;
    let call = transfer_checked(TOKEN, ata(&v, &spl, &TOKEN), spl, ata(&owner, &spl, &TOKEN), 1, 6);
    let lamports = demo.balance(v);
    ctx.run(demo, "E_execute_clears_plan", &call, |demo| {
        let nonce = wallet.nonce(demo)?;
        wallet.check(demo, lamports, nonce, Some((EMPTY, 0))).map(|_| Value::Null)
    })?;
    Ok(())
}

fn refusals(demo: &mut Demo, key: &SlhKey, other: &SlhKey, probe: bool) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = sol::vault(demo, "E_ref", 0xE1, key)?;
    let v = wallet.address;
    let owner = Keypair::new().pubkey();
    let spl = mint(demo, TOKEN, 6, payer, None)?;
    let (from, to) = (ata(&v, &spl, &TOKEN), ata(&owner, &spl, &TOKEN));
    let other_to = ata(&payer, &spl, &TOKEN);
    demo.send("E_ref_tokens", &[create_ata(payer, v, spl, TOKEN), mint_to(TOKEN, spl, from, payer, 1_000), create_ata(payer, owner, spl, TOKEN), create_ata(payer, payer, spl, TOKEN)])?;
    let ctx = Ctx { key, wallet, receipt: Receipt::new(payer, "basalt-receipt-R") };
    let r = ctx.receipt.address;
    let call = transfer_checked(TOKEN, from, spl, to, 10, 6);
    let ix = call.ix(&wallet, r, 0, EXPIRY);
    let t = [v, r, from, to, other_to];
    ctx.verify(demo, "E_ref_verify", wallet.execute_digest(&ix))?;
    let variant = |f: &dyn Fn(&mut Call)| {
        let mut c = call.clone();
        f(&mut c);
        c.ix(&wallet, r, 0, EXPIRY)
    };
    let cases: Vec<(&str, Instruction, InstructionError)> = vec![
        ("changed_call_data", variant(&|c| c.data[1] ^= 1), Custom(1)),
        ("changed_account", variant(&|c| c.extra[2].pubkey = other_to), Custom(1)),
        ("changed_writable_flag", variant(&|c| c.metas[1] |= W), Custom(1)),
        ("changed_signer_flag", variant(&|c| c.metas[0] |= S), Custom(1)),
        ("reordered_metas", variant(&|c| c.metas.swap(0, 2)), Custom(1)),
        ("extra_meta", variant(&|c| c.metas.push(4)), Custom(1)),
        ("duplicate_meta_other_flags", variant(&|c| c.metas.push(3)), InvalidArgument),
        ("index_out_of_range", variant(&|c| c.metas[1] = 10), InvalidArgument),
        ("n_larger_than_provided", { let mut i = ix.clone(); i.data[17] = 15; i }, InvalidInstructionData),
        ("n_over_61", { let mut i = ix.clone(); i.data[17] = 62; i.data.extend([0u8; 80]); i }, InvalidInstructionData),
        ("target_is_basalt", variant(&|c| c.target = BASALT), IncorrectProgramId),
        ("expired", call.ix(&wallet, r, 0, SLOT - 1), InvalidArgument),
        ("wrong_nonce", call.ix(&wallet, r, 1, EXPIRY), InvalidAccountData),
    ];
    for (name, ix, error) in cases {
        demo.reject_ix(&format!("E_refuse_{name}"), ix, error, &t)?;
    }
    demo.accept("E_ref_signed_call", Tx::v1(std::slice::from_ref(&ix)), |demo, _| {
        equal((amount(demo, &from), amount(demo, &to), wallet.nonce(demo)?), (990, 10, 1)).map(|_| Value::Null)
    })?;
    demo.reject_ix("E_refuse_replay", ix, InvalidAccountData, &t)?;

    let ix = call.ix(&wallet, r, 1, EXPIRY);
    let program = Address::new_from_array([0x61; 32]);
    let other_vault = Wallet::new(domain(0xE2), key.public);
    let other_domain = Wallet::new(domain(0xE3), key.public);
    let scopes = [
        ("other_vault", logic::Scope { domain: &wallet.domain, program: BASALT.as_array(), vault: other_vault.address.as_array(), key: &wallet.key }),
        ("other_domain", logic::Scope { domain: &other_domain.domain, program: BASALT.as_array(), vault: v.as_array(), key: &wallet.key }),
        ("other_program_id", logic::Scope { domain: &wallet.domain, program: program.as_array(), vault: v.as_array(), key: &wallet.key }),
    ];
    for (name, scope) in scopes {
        ctx.verify(demo, &format!("E_sig_{name}"), wallet::execute_digest(&scope, &ix))?;
        demo.reject_ix(&format!("E_refuse_signed_for_{name}"), ix.clone(), Custom(1), &t)?;
    }
    other.wallet(&ctx.receipt, &wallet.execute_digest(&ix))?.verify(demo, "E_sig_other_key")?;
    demo.reject_ix("E_refuse_signed_by_other_key", ix.clone(), Custom(1), &t)?;

    let drain = Call { target: system::ID, metas: vec![W | S, 3 | W], data: transfer(&v, &owner, 1).data, extra: vec![rw(owner)] };
    let dix = drain.ix(&wallet, r, 1, EXPIRY);
    ctx.verify(demo, "E_sig_system_transfer", wallet.execute_digest(&dix))?;
    demo.reject_ix("E_refuse_system_transfer_from_vault", dix, InvalidArgument, &[v, r, owner])?;

    let unsigned = Call { metas: vec![3 | W, 4, 5 | W, 6 | S], extra: vec![rw(from), ro(spl), rw(to), ro(owner)], ..call.clone() };
    let uix = unsigned.ix(&wallet, r, 1, EXPIRY);
    ctx.verify(demo, "E_sig_unsigned_signer", wallet.execute_digest(&uix))?;
    demo.reject_ix("E_refuse_signer_flag_not_signed", uix, PrivilegeEscalation, &t)?;

    if !probe {
        demo.skip("E_59_accounts", "probe ELF not provided");
        return Ok(());
    }
    let extra: Vec<AccountMeta> = (0..59).map(|_| ro(Keypair::new().pubkey())).collect();
    let wide = Call { target: PROBE, metas: (3..62).collect(), data: vec![0], extra: extra.clone() };
    let wix = wide.ix(&wallet, r, 1, EXPIRY);
    ctx.verify(demo, "E_sig_59_accounts", wallet.execute_digest(&wix))?;
    demo.accept("E_59_accounts", Tx::v1(&[wix]), |demo, _| {
        equal(wallet.nonce(demo)?, 2).map(|_| Value::Null)
    })?;
    let mut over = wide.clone();
    over.extra.extend_from_slice(&extra[..3]);
    demo.reject_ix("E_refuse_62_extra_accounts", over.ix(&wallet, r, 2, EXPIRY), InvalidArgument, &[v, r])?;

    let mut extra = extra;
    extra[0].is_writable = true;
    let mut metas: Vec<u8> = (3..62).collect();
    metas[0] |= W;
    metas.extend([3 | W, 4]);
    let seen: Vec<u8> = metas.iter().flat_map(|&m| [extra[usize::from(m & 0x3f) - 3].pubkey.as_ref(), &[m >> 6 & 1 | (m >> 7) << 1]].concat()).collect();
    let full = Call { target: PROBE, metas, data: [&[2u8][..], &hash(&seen)].concat(), extra };
    let fix = full.ix(&wallet, r, 2, EXPIRY);
    ctx.verify(demo, "E_sig_61_entries", wallet.execute_digest(&fix))?;
    demo.accept("E_61_entries", Tx::v1(&[fix]), |demo, _| {
        equal(wallet.nonce(demo)?, 3).map(|_| Value::Null)
    })?;
    let mut count = full.clone();
    count.metas.push(5);
    let cix = count.ix(&wallet, r, 3, EXPIRY);
    ctx.verify(demo, "E_sig_count_62", wallet.execute_digest(&cix))?;
    demo.reject_ix("E_refuse_count_62", cix, InvalidInstructionData, &[v, r])?;
    Ok(())
}

/// G: a receipt for one instruction's message is refused by the others with aligned fields.
fn domains(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = sol::vault(demo, "G", 0x60, key)?;
    let recipient = Keypair::new().pubkey();
    let ctx = Ctx { key, wallet, receipt: Receipt::new(payer, "basalt-receipt-G") };
    let r = ctx.receipt.address;
    let head = *recipient.as_array();
    let withdraw = wallet.withdraw(r, recipient, AMOUNT, 0, EXPIRY);
    let authorize = wallet.authorize(r, 0, EXPIRY, &head);
    let execute = Call { target: PROBE, metas: vec![3 | W], data: vec![0], extra: vec![rw(recipient)] }.ix(&wallet, r, 0, EXPIRY);
    let t = [wallet.address, recipient, r];
    let digests = [
        ("withdraw", wallet.withdrawal_digest(r, recipient, AMOUNT, 0, EXPIRY)),
        ("authorize", wallet.plan_digest(r, 0, EXPIRY, &head)),
        ("execute", wallet.execute_digest(&execute)),
    ];
    let ixs = [("withdraw", withdraw), ("authorize", authorize), ("execute", execute)];
    for (signed, digest) in digests {
        ctx.verify(demo, &format!("G_sig_{signed}"), digest)?;
        for (name, ix) in &ixs {
            if *name != signed {
                demo.reject_ix(&format!("G_{signed}_signature_refused_by_{name}"), ix.clone(), Custom(1), &t)?;
            }
        }
    }
    Ok(())
}

/// V: a signature names the receipt that carries it; the target and System program are checked by address only.
fn receipt_named(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = sol::vault(demo, "V", 0x71, key)?;
    let recipient = Keypair::new().pubkey();
    let mut sponsor = Keypair::new();
    demo.svm.airdrop(&sponsor.pubkey(), 1_000_000_000).map_err(|e| format!("{e:?}"))?;
    let memo = Call { target: MEMO, metas: vec![], data: b"V".to_vec(), extra: vec![] };
    for (n, name) in [(0u64, "withdraw"), (1, "authorize"), (2, "execute")] {
        let a = Receipt::new(payer, &format!("basalt-recpt-VA{n}"));
        let b = Receipt::new(sponsor.pubkey(), &format!("basalt-recpt-VB{n}"));
        let through = |r: Address| match n {
            0 => wallet.withdraw(r, recipient, AMOUNT, n, EXPIRY),
            1 => wallet.authorize(r, n, EXPIRY, &EMPTY),
            _ => memo.ix(&wallet, r, n, EXPIRY),
        };
        let digest = match n {
            0 => wallet.withdrawal_digest(a.address, recipient, AMOUNT, n, EXPIRY),
            1 => wallet.plan_digest(a.address, n, EXPIRY, &EMPTY),
            _ => wallet.execute_digest(&through(a.address)),
        };
        let pa = key.wallet(&a, &digest)?;
        let pb = wallet::Proof { receipt: &b, key: pa.key, context: pa.context.clone(), message: pa.message.clone(), signature: pa.signature.clone() };
        std::mem::swap(&mut demo.payer, &mut sponsor);
        let staged = pb.verify(demo, &format!("V_{name}_receipt_b"));
        std::mem::swap(&mut demo.payer, &mut sponsor);
        staged?;
        demo.reject_ix(&format!("V_{name}_signed_for_a_through_b_refused"), through(b.address), Custom(1), &[wallet.address, recipient, a.address, b.address])?;
        pa.verify(demo, &format!("V_{name}_receipt_a"))?;
        demo.accept(&format!("V_{name}_through_a_accepted"), Tx::v1(&[through(a.address)]), |demo, _| {
            equal(wallet.nonce(demo)?, n + 1).map(|_| Value::Null)
        })?;
    }

    let r = Receipt::new(payer, "basalt-recpt-VE0");
    let s = wallet.scope();
    let old = [&b"Basalt/withdraw/2"[..], s.domain, s.program, s.vault, s.key, recipient.as_ref(), &AMOUNT.to_le_bytes(), &3u64.to_le_bytes(), &EXPIRY.to_le_bytes()].concat();
    key.wallet(&r, &hash(&old))?.verify(demo, "V_label_2_verify")?;
    demo.reject_ix("V_label_2_refused", wallet.withdraw(r.address, recipient, AMOUNT, 3, EXPIRY), Custom(1), &[wallet.address, recipient, r.address])?;

    let plain = sol::put(demo, system::ID, vec![])?;
    let r = Receipt::new(payer, "basalt-recpt-VC0");
    let call = Call { target: plain, ..memo.clone() };
    let ix = call.ix(&wallet, r.address, 3, EXPIRY);
    key.wallet(&r, &wallet.execute_digest(&ix))?.verify(demo, "V_plain_target_verify")?;
    demo.reject_ix("V_plain_target_refused_by_runtime", ix, UnsupportedProgramId, &[wallet.address, r.address, plain])?;

    let fresh = Wallet::new(domain(0x72), key.public);
    demo.fund_vault("V_fresh_prefund", fresh, DEPOSIT)?;
    let mut other = fresh.initialize(payer);
    other.accounts[2] = ro(plain);
    demo.reject_ix("V_initialize_other_system_address", other, IncorrectProgramId, &[fresh.address, plain])?;
    demo.initialize("V_initialize_system_program", fresh, DEPOSIT)
}
