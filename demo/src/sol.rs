use super::*;
use wallet::{HEAD, LAYER};

pub(super) fn run(demo: &mut Demo, key: &SlhKey, other: &SlhKey) {
    let wallet = Wallet::new(DOMAIN, key.public);
    let recipient = Keypair::new().pubkey();
    demo.group("A_nominal", |demo| nominal(demo, key, wallet, recipient));
    demo.group("A_splits", |demo| splits(demo, key, wallet, recipient));
    demo.group("B_refusals", |demo| refusals(demo, key, other));
    demo.group("B_rent_minimum", |demo| rent_minimum(demo, key));
}

pub(super) fn domain(tag: u8) -> [u8; 32] {
    let mut domain = DOMAIN;
    domain[31] = tag;
    domain
}

pub(super) fn put(demo: &mut Demo, owner: Address, data: Vec<u8>) -> Result<Address> {
    let address = Keypair::new().pubkey();
    let lamports = demo.rent(data.len());
    demo.svm.set_account(address, solana_account::Account { lamports, data, owner, executable: false, rent_epoch: 0 })
        .map_err(|e| format!("{e:?}"))?;
    Ok(address)
}

/// A funded, initialized vault in its own domain.
pub(super) fn vault(demo: &mut Demo, label: &str, tag: u8, key: &SlhKey) -> Result<Wallet> {
    let wallet = Wallet::new(domain(tag), key.public);
    demo.fund_vault(&format!("{label}_prefund"), wallet, DEPOSIT)?;
    demo.initialize(&format!("{label}_initialize"), wallet, DEPOSIT)?;
    Ok(wallet)
}

fn refusals(demo: &mut Demo, key: &SlhKey, other: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let wallet = vault(demo, "B", 0xB0, key)?;
    let recipient = Keypair::new().pubkey();
    let elsewhere = Keypair::new().pubkey();
    let r = Receipt::new(payer, "basalt-receipt-B");
    let w = |amount, nonce, expiry| wallet.withdraw(r.address, r.sponsor, recipient, amount, nonce, expiry);
    let t = [wallet.address, recipient, r.address];
    let p0 = key.wallet(&r, &wallet.withdrawal_digest(r.sponsor, recipient, AMOUNT, 0, EXPIRY))?;
    p0.verify(demo, "B_verify_nonce0")?;
    demo.reject_ix("B_wrong_nonce", w(AMOUNT, 1, EXPIRY), InvalidAccountData, &t)?;
    demo.reject_ix("B_changed_amount", w(AMOUNT + 1, 0, EXPIRY), Custom(1), &t)?;
    demo.reject_ix("B_changed_recipient", wallet.withdraw(r.address, r.sponsor, elsewhere, AMOUNT, 0, EXPIRY), Custom(1), &t)?;
    demo.reject_ix("B_changed_expiry", w(AMOUNT, 0, EXPIRY + 1), Custom(1), &t)?;
    demo.reject_ix("B_expired", w(AMOUNT, 0, SLOT - 1), InvalidArgument, &t)?;
    demo.reject_ix("B_expiry_zero", w(AMOUNT, 0, 0), InvalidArgument, &t)?;
    demo.reject_ix("B_amount_zero", w(0, 0, EXPIRY), InvalidArgument, &t)?;
    let floor = DEPOSIT - demo.rent(VAULT_LEN) + 1;
    demo.reject_ix("B_below_rent_floor", w(floor, 0, EXPIRY), InsufficientFunds, &t)?;
    demo.reject_ix("B_recipient_is_vault", wallet.withdraw(r.address, r.sponsor, wallet.address, AMOUNT, 0, EXPIRY), InvalidArgument, &t)?;
    let mut extra = w(AMOUNT, 0, EXPIRY);
    extra.accounts.push(ro(elsewhere));
    demo.reject_ix("B_extra_account", extra, InvalidArgument, &t)?;
    let mut missing = w(AMOUNT, 0, EXPIRY);
    missing.accounts.truncate(2);
    demo.reject_ix("B_missing_account", missing, InvalidArgument, &t)?;
    let verified = r.data(demo).ok_or("receipt missing")?;
    for (label, owner, data) in [
        ("B_receipt_94_bytes", BASALT, [&verified[..], &[0]].concat()),
        ("B_receipt_92_bytes", BASALT, verified[..92].to_vec()),
        ("B_receipt_not_program_owned", system::ID, verified.clone()),
    ] {
        let fake = put(demo, owner, data)?;
        demo.reject_ix(label, wallet.withdraw(fake, payer, recipient, AMOUNT, 0, EXPIRY), Custom(1), &t)?;
    }
    demo.accept("B_withdraw_nonce0", Tx::v1(&[w(AMOUNT, 0, EXPIRY)]), |demo, _| {
        wallet.check(demo, DEPOSIT - AMOUNT, 1, None)?;
        equal(demo.balance(recipient), AMOUNT)?;
        Ok(Value::Null)
    })?;
    demo.reject_ix("B_replay", w(AMOUNT, 0, EXPIRY), InvalidAccountData, &t)?;

    let digest = wallet.withdrawal_digest(r.sponsor, recipient, AMOUNT, 1, EXPIRY);
    other.wallet(&r, &digest)?.verify(demo, "B_other_key")?;
    demo.reject_ix("B_signed_by_other_key", w(AMOUNT, 1, EXPIRY), Custom(1), &t)?;
    for (label, at) in [("head", 100), ("middle_layer", HEAD + 3 * LAYER + 100), ("last_layer", HEAD + 6 * LAYER + 100)] {
        let mut p = key.wallet(&r, &digest)?;
        p.signature[at] ^= 1;
        p.stage(demo, &format!("B_changed_{label}"), vec![], 5, false)?;
        demo.send(&format!("B_changed_{label}_layer6"), &[p.advance(5, 6)])?;
        demo.reject_ix(&format!("B_changed_byte_{label}_last_advance"), p.advance(6, 7), Custom(1), &t)?;
        equal(r.stage(demo), Some(7))?;
        demo.reject_ix(&format!("B_changed_byte_{label}_withdraw"), w(AMOUNT, 1, EXPIRY), Custom(1), &t)?;
    }
    let p1 = key.wallet(&r, &digest)?;
    demo.send("B_stage1_begin", &[p1.begin()])?;
    for stage in 1..=7 {
        if stage > 1 {
            demo.send(&format!("B_stage{stage}_advance"), &[p1.advance(stage - 2, stage - 1)])?;
        }
        equal(r.stage(demo), Some(stage as u8))?;
        demo.reject_ix(&format!("B_receipt_stage{stage}"), w(AMOUNT, 1, EXPIRY), Custom(1), &t)?;
    }
    let blank = Receipt::new(payer, "basalt-blank-B01");
    demo.send("B_blank_create", &[blank.create(demo)])?;
    demo.reject_ix("B_receipt_blank", wallet.withdraw(blank.address, blank.sponsor, recipient, AMOUNT, 1, EXPIRY), Custom(1), &t)?;
    demo.accept("B_last_advance_then_withdraw", Tx::v1(&[p1.advance(6, 7), w(AMOUNT, 1, EXPIRY)]), |demo, _| {
        wallet.check(demo, DEPOSIT - 2 * AMOUNT, 2, None)?;
        Ok(Value::Null)
    })?;

    for op in [8u8, 255] {
        demo.reject_ix(&format!("B_unknown_opcode_{op}"), ix(op, &[], vec![rw(wallet.address)]), InvalidInstructionData, &t)?;
    }
    let empty = Instruction { program_id: BASALT, accounts: vec![rw(wallet.address)], data: vec![] };
    demo.reject_ix("B_empty_data", empty, InvalidInstructionData, &t)?;
    let fresh = Wallet::new(domain(0xB1), key.public);
    let blank_rw = |r: &Receipt| vec![AccountMeta::new_readonly(r.sponsor, true), rw(r.address)];
    let ops: Vec<(&str, u8, usize, Vec<AccountMeta>, bool)> = vec![
        ("initialize", 0, 64, fresh.initialize(payer).accounts, true),
        ("withdraw", 1, 24, w(AMOUNT, 2, EXPIRY).accounts, true),
        ("authorize", 2, 48, wallet.authorize(r.address, r.sponsor, 2, EXPIRY, &EMPTY).accounts, true),
        ("claim", 3, 48, wallet.claim(recipient, AMOUNT, 2, &EMPTY).accounts, true),
        ("execute", 4, 17, vec![rw(wallet.address), ro(r.address), ro(MEMO), AccountMeta::new_readonly(payer, true)], false),
        ("begin", 5, 16 + 32 + HEAD + 1, blank_rw(&r), false),
        ("advance", 6, 16, blank_rw(&r), false),
        ("close", 7, 16, vec![AccountMeta::new(payer, true), rw(r.address)], true),
    ];
    for (name, op, len, accounts, long) in ops {
        let mut data = vec![0u8; len - 1];
        if op >= 5 {
            data[..15].copy_from_slice(&r.seed.as_bytes()[..15]);
        }
        let refused = if op == 7 { InvalidSeeds } else { InvalidInstructionData };
        demo.reject_ix(&format!("B_{name}_data_short"), ix(op, &[&data], accounts.clone()), refused.clone(), &t)?;
        if long {
            data.extend([0, 0]);
            if op == 7 {
                data[..16].copy_from_slice(r.seed.as_bytes());
            }
            demo.reject_ix(&format!("B_{name}_data_long"), ix(op, &[&data], accounts), refused, &t)?;
        }
    }
    Ok(())
}

fn rent_minimum(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let recipient = Keypair::new().pubkey();
    let wallet = vault(demo, "B_rent", 0xB2, key)?;
    let t = [wallet.address, recipient];
    let rent = demo.rent(VAULT_LEN);
    let r = Receipt::new(payer, "basalt-rent-B201");
    let p = key.wallet(&r, &wallet.withdrawal_digest(r.sponsor, recipient, DEPOSIT - rent, 0, EXPIRY))?;
    let mut tx3 = p.stage(demo, "B_rent_floor", vec![], 5, false)?;
    tx3.extend([wallet.withdraw(r.address, r.sponsor, recipient, DEPOSIT - rent, 0, EXPIRY), r.close()]);
    demo.accept("B_withdraw_to_rent_minimum", Tx::v1(&tx3), |demo, _| {
        wallet.check(demo, rent, 1, None)?;
        Ok(json!({"vault_lamports": rent}))
    })?;
    let plan = vault(demo, "B_rent_plan", 0xB3, key)?;
    let (head, claims) = plan::chain(&plan, &[(recipient, DEPOSIT)], 1, EXPIRY);
    plan::authorize(demo, "B_rent_plan_authorize", key, plan, 0, EXPIRY, head)?;
    let r = Receipt::new(payer, "basalt-rent-B202");
    key.wallet(&r, &wallet.withdrawal_digest(r.sponsor, recipient, rent, 1, EXPIRY))?.verify(demo, "B_rent_zero_verify")?;
    let sysvar = address!("SysvarRent111111111111111111111111111111111");
    let normal = demo.svm.get_account(&sysvar).ok_or("rent sysvar missing")?;
    let mut zero = normal.clone();
    zero.data[..8].fill(0);
    demo.svm.set_account(sysvar, zero).map_err(|e| format!("{e:?}"))?;
    let result = (|| {
        equal(demo.rent(VAULT_LEN), 1)?;
        demo.reject_ix("B_withdraw_whole_balance_zero_rent", wallet.withdraw(r.address, r.sponsor, recipient, rent, 1, EXPIRY), InsufficientFunds, &t)?;
        wallet.check(demo, rent, 1, None)?;
        demo.reject("B_claim_whole_balance_zero_rent", Tx::legacy(&claims), InsufficientFunds, &[plan.address, recipient])?;
        plan.check(demo, DEPOSIT, 1, Some((head, EXPIRY)))?;
        let fresh = Wallet::new(domain(0xB4), key.public);
        demo.accept("B_initialize_zero_rent", Tx::v1(&[fresh.initialize(payer)]), |demo, _| {
            fresh.check(demo, 1, 0, None)?;
            equal(demo.svm.get_account(&fresh.address).map(|a| a.data.len()), Some(81)).map(|_| Value::Null)
        })
    })();
    demo.svm.set_account(sysvar, normal).map_err(|e| format!("{e:?}"))?;
    result
}

fn nominal(demo: &mut Demo, key: &SlhKey, wallet: Wallet, recipient: Address) -> Result<()> {
    let payer = demo.payer.pubkey();
    let receipt = Receipt::new(payer, "basalt-receipt-A");
    demo.fund_vault("A_prefund_vault", wallet, DEPOSIT)?;
    let proof = key.wallet(&receipt, &wallet.withdrawal_digest(receipt.sponsor, recipient, AMOUNT, 0, EXPIRY))?;
    let (before, fees) = (demo.balance(payer), demo.fees);
    let mut tx3 = proof.stage(demo, "A", vec![wallet.initialize(payer)], 5, false)?;
    tx3.extend([wallet.withdraw(receipt.address, receipt.sponsor, recipient, AMOUNT, 0, EXPIRY), receipt.close()]);
    let rent = demo.rent(RECEIPT_LEN);
    demo.accept("A_tx3_advance_withdraw_close", Tx::v1(&tx3), |demo, _| {
        wallet.check(demo, DEPOSIT - AMOUNT, 1, None)?;
        equal(demo.balance(recipient), AMOUNT)?;
        equal(demo.balance(receipt.address), 0)?;
        equal(demo.balance(payer) + (demo.fees - fees), before)?;
        Ok(json!({"receipt_rent_returned": rent, "vault_lamports": DEPOSIT - AMOUNT}))
    })?;
    let txs: Vec<_> = ["A_tx1_begin", "A_tx2_advance", "A_tx3_advance_withdraw_close"].iter().map(|l| demo.stat(l)).collect();
    report(demo, json!({"case": "A_nominal", "transactions": txs}));
    Ok(())
}

pub(super) fn report(demo: &mut Demo, row: Value) {
    let mut row = row;
    row["elf_sha256"] = json!(demo.elf_sha256);
    println!("{row}");
    demo.measurements.push(row);
}

fn splits(demo: &mut Demo, key: &SlhKey, wallet: Wallet, recipient: Address) -> Result<()> {
    let payer = demo.payer.pubkey();
    let receipt = Receipt::new(payer, "basalt-split-000");
    let amount = 100_000;
    let mut best: Option<(u64, String)> = None;
    let mut rows = Vec::new();
    let variants: Vec<(usize, bool)> = (1..=6).map(|k| (k, false)).chain([(5, true)]).collect();
    for (split, single) in variants {
        let name = if single { format!("A_split_{split}+{}_one_layer_per_ix", 7 - split) } else { format!("A_split_{split}+{}", 7 - split) };
        let nonce = wallet.nonce(demo)?;
        let paid = demo.balance(recipient);
        let proof = key.wallet(&receipt, &wallet.withdrawal_digest(receipt.sponsor, recipient, amount, nonce, EXPIRY))?;
        let mut tx3 = proof.advances(split, 7, single);
        tx3.extend([wallet.withdraw(receipt.address, receipt.sponsor, recipient, amount, nonce, EXPIRY), receipt.close()]);
        let tx2 = proof.advances(0, split, single);
        if !demo.fits(&Tx::v1(&tx2))? || !demo.fits(&Tx::v1(&tx3))? {
            let bytes = [&tx2, &tx3].map(|t| demo.build(&Tx::v1(t)).map(|b| b.2).unwrap_or(0));
            println!("{}", json!({"stage": name, "status": "DOES_NOT_FIT", "wire_bytes": bytes}));
            rows.push(json!({"split": name, "fits": false, "wire_bytes": bytes}));
            continue;
        }
        let rest = proof.stage(demo, &name, vec![], split, single)?;
        equal(rest.len(), tx3.len() - 2)?;
        let lamports = demo.balance(wallet.address);
        demo.accept(&format!("{name}_tx3"), Tx::v1(&tx3), |demo, _| {
            wallet.check(demo, lamports - amount, nonce + 1, None)?;
            equal(demo.balance(recipient), paid + amount)?;
            Ok(Value::Null)
        })?;
        let txs: Vec<_> = ["_tx1_begin", "_tx2_advance", "_tx3"].iter().map(|s| demo.stat(&format!("{name}{s}"))).collect();
        let max = txs.iter().filter_map(|t| t["compute_units"].as_u64()).max().unwrap_or(0);
        if best.as_ref().is_none_or(|(m, _)| max < *m) {
            best = Some((max, name.clone()));
        }
        rows.push(json!({"split": name, "fits": true, "max_compute_units": max, "transactions": txs}));
    }
    let best = best.ok_or("no split fits")?;
    report(demo, json!({"case": "A_splits", "splits": rows, "lowest_max_cu_split": best.1, "lowest_max_cu": best.0}));
    Ok(())
}

/// H: one table of compute units, bytes, fees and rents from the recorded transactions.
pub(super) fn measurements(demo: &mut Demo) {
    let unit = |demo: &Demo, label: &str, i: usize| demo.stat(label)["basalt_units"][i].clone();
    let mut advance = serde_json::Map::new();
    advance.insert("1".into(), unit(demo, "A_split_5+2_one_layer_per_ix_tx2_advance", 0));
    for k in 2..=5 {
        advance.insert(k.to_string(), unit(demo, &format!("A_split_{k}+{}_tx2_advance", 7 - k), 0));
    }
    advance.insert("6".into(), json!("not representable: 6 layers need more than 4,096 bytes with the seed and transaction overhead"));
    let txs: serde_json::Map<String, Value> = [
        "A_tx1_begin", "A_tx2_advance", "A_tx3_advance_withdraw_close", "D_authorize_tx3_authorize", "D_claim_1",
        "E_spl_token_tx3_execute", "E_core_transfer_v1_tx3_execute", "E_59_accounts", "F_probe_accepts_receipt",
    ].iter().map(|l| (l.to_string(), demo.stat(l))).collect();
    let bytes = |len: usize| (128 + len as u64) * 6_960;
    let row = json!({
        "case": "H_measurements",
        "begin_cu": unit(demo, "A_split_2+5_tx1_begin", 0),
        "advance_cu_by_layers": advance,
        "withdraw_cu": unit(demo, "A_tx3_advance_withdraw_close", 1),
        "authorize_cu": unit(demo, "D_authorize_tx3_authorize", 1),
        "claim_cu": unit(demo, "D_claim_1", 0),
        "execute_token_transfer_cu": unit(demo, "E_spl_token_tx3_execute", 1),
        "close_cu": unit(demo, "A_tx3_advance_withdraw_close", 2),
        "initialize_cu": unit(demo, "A_tx1_begin", 0),
        "transactions": txs,
        "fee_per_signature_lamports": FEE_PER_SIGNATURE,
        "nominal_withdrawal_fees_lamports": 3 * FEE_PER_SIGNATURE,
        "receipt_rent_test_bank": demo.rent(RECEIPT_LEN),
        "receipt_rent_at_6960": bytes(RECEIPT_LEN),
        "vault_rent_test_bank": demo.rent(VAULT_LEN),
        "vault_rent_at_6960": bytes(VAULT_LEN),
        "plan_vault_rent_test_bank": demo.rent(PLAN_VAULT_LEN),
        "plan_vault_rent_at_6960": bytes(PLAN_VAULT_LEN),
    });
    report(demo, row);
}
