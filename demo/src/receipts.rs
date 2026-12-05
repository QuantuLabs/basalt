use super::*;
use sol::{put, vault};
use solana_system_interface::instruction::{allocate, assign};
use wallet::{HEAD, LAYER};

pub(super) fn run(demo: &mut Demo, key: &SlhKey, probe: bool) {
    demo.group("C_receipts", |demo| separation(demo, key));
    demo.group("F_generic", |demo| generic(demo, key, probe));
}

fn as_signer(mut ix: Instruction, signer: Address) -> Instruction {
    ix.accounts[0] = AccountMeta { pubkey: signer, is_signer: true, is_writable: ix.accounts[0].is_writable };
    ix
}

fn with_seed(mut ix: Instruction) -> Instruction {
    ix.data[1] ^= 1;
    ix
}

fn with_receipt(mut ix: Instruction, receipt: Address) -> Instruction {
    ix.accounts[1].pubkey = receipt;
    ix
}

fn with_vault(mut ix: Instruction, vault: Address) -> Instruction {
    ix.accounts[0].pubkey = vault;
    ix
}

fn separation(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let payer = demo.payer.pubkey();
    let stranger = Keypair::new();
    demo.svm.airdrop(&stranger.pubkey(), 1_000_000_000).map_err(|e| format!("{e:?}"))?;
    let wallet = vault(demo, "C", 0xC0, key)?;
    let recipient = Keypair::new().pubkey();
    let r = Receipt::new(payer, "basalt-receipt-C");
    let t = [wallet.address, recipient, r.address, stranger.pubkey()];
    let digest = wallet.withdrawal_digest(r.sponsor, recipient, AMOUNT, 0, EXPIRY);
    let p = key.wallet(&r, &digest)?;
    demo.send("C_create_blank", &[r.create(demo)])?;
    demo.reject_ix("C_advance_before_begin", p.advance(0, 1), InvalidAccountData, &t)?;
    demo.reject_ix("C_withdraw_blank_receipt", wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 0, EXPIRY), Custom(1), &t)?;
    demo.send("C_begin", &[p.begin()])?;
    equal(r.stage(demo), Some(1))?;
    for (name, ix) in [("begin", p.begin()), ("advance", p.advance(0, 1)), ("close", r.close())] {
        let other = as_signer(ix.clone(), stranger.pubkey());
        demo.reject(&format!("C_{name}_other_signer"), Tx::v1(&[other]).cosigned(&[&stranger]), InvalidSeeds, &t)?;
        demo.reject_ix(&format!("C_{name}_wrong_seed"), with_seed(ix.clone()), InvalidSeeds, &t)?;
        demo.reject_ix(&format!("C_{name}_vault_as_receipt"), with_receipt(ix, wallet.address), InvalidAccountData, &t)?;
    }
    let seed = r.seed.as_bytes();
    for (name, len) in [("0", 0), ("703", LAYER - 1), ("705", LAYER + 1)] {
        let bytes = &p.signature[HEAD..HEAD + len];
        demo.reject_ix(&format!("C_advance_{name}_bytes"), ix(6, &[seed, bytes], p.advance(0, 1).accounts), InvalidInstructionData, &t)?;
    }
    let eight = ix(6, &[seed, &p.signature[HEAD..], &p.signature[HEAD..HEAD + LAYER]], p.advance(0, 1).accounts);
    let bytes = demo.build(&Tx::v1(&[eight]))?.2;
    demo.note("C_advance_8_layers_not_representable", bytes > 4096, &format!("8 layers need a {bytes}-byte transaction, limit 4096"));
    demo.send("C_advance_5", &[p.advance(0, 5)])?;
    let extra = [&p.signature[HEAD + 5 * LAYER..], &p.signature[HEAD + 6 * LAYER..]].concat();
    demo.reject_ix("C_advance_more_than_remain", ix(6, &[seed, &extra], p.advance(0, 1).accounts), InvalidInstructionData, &t)?;
    let swapped = [&p.signature[HEAD + 6 * LAYER..], &p.signature[HEAD + 5 * LAYER..HEAD + 6 * LAYER]].concat();
    demo.reject_ix("C_layers_wrong_order", ix(6, &[seed, &swapped], p.advance(0, 1).accounts), Custom(1), &t)?;
    equal(r.stage(demo), Some(6))?;
    demo.send("C_advance_last_2", &[p.advance(5, 7)])?;
    equal(r.stage(demo), Some(8))?;
    let verified = r.data(demo).ok_or("receipt missing")?;

    let blank = Receipt::new(payer, "basalt-blank-C01");
    demo.send("C_create_second_blank", &[blank.create(demo)])?;
    let tb = [wallet.address, recipient, r.address, blank.address];
    let as_vault = [
        ("withdraw", wallet.withdraw(blank.address, blank.sponsor, recipient, AMOUNT, 0, EXPIRY)),
        ("authorize", wallet.authorize(blank.address, blank.sponsor, 0, EXPIRY, &[7; 32])),
        ("claim", wallet.claim(recipient, AMOUNT, 0, &EMPTY)),
        ("execute", wallet.execute(blank.address, blank.sponsor, MEMO, 0, EXPIRY, &[], b"x", vec![])),
    ];
    for (name, ix) in as_vault {
        demo.reject_ix(&format!("C_receipt_as_vault_{name}"), with_vault(ix, r.address), InvalidAccountData, &tb)?;
    }

    let other_vault = vault(demo, "C_other", 0xC1, key)?;
    demo.reject_ix("C_receipt_for_other_vault", other_vault.withdraw(r.address, r.sponsor, recipient, AMOUNT, 0, EXPIRY), Custom(1), &[other_vault.address, recipient, r.address])?;
    demo.reject_ix("C_receipt_for_other_nonce", wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 1, EXPIRY), InvalidAccountData, &t)?;

    demo.send("C_begin_restarts_verified", &[p.begin()])?;
    equal(r.stage(demo), Some(1))?;
    equal(&r.data(demo).ok_or("receipt missing")?[..65], &verified[..65].iter().enumerate().map(|(i, b)| if i == 0 { 1 } else { *b }).collect::<Vec<_>>()[..])?;
    demo.send("C_reverify", &[p.advance(0, 5)])?;
    demo.accept("C_use_verified", Tx::v1(&[p.advance(5, 7), wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 0, EXPIRY)]), |demo, _| {
        wallet.check(demo, DEPOSIT - AMOUNT, 1, None)
            .map(|_| Value::Null)
    })?;
    demo.reject_ix("C_same_receipt_twice", wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 0, EXPIRY), InvalidAccountData, &t)?;

    let digest = wallet.withdrawal_digest(r.sponsor, recipient, AMOUNT, 1, EXPIRY);
    for (name, context) in [("empty", &b""[..]), ("other", &b"Basalt/wallet/1"[..])] {
        key.proof(&r, context, &digest)?.verify(demo, &format!("C_context_{name}"))?;
        demo.reject_ix(&format!("C_context_{name}_refused"), wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 1, EXPIRY), Custom(1), &t)?;
    }

    let rent = demo.rent(RECEIPT_LEN);
    let before = demo.balance(payer);
    demo.accept("C_close_recreate_same_tx", Tx::v1(&[r.close(), r.create(demo), p.begin()]), |demo, meta| {
        equal(r.stage(demo), Some(1))?;
        equal(demo.balance(payer) + meta.fee, before)?;
        Ok(Value::Null)
    })?;
    demo.send("C_advance_2", &[p.advance(0, 2)])?;
    let before = demo.balance(payer);
    demo.accept("C_close_incomplete_refunds_sponsor", Tx::v1(&[r.close()]), |demo, meta| {
        equal(demo.balance(r.address), 0)?;
        equal(demo.balance(payer) + meta.fee, before + rent)?;
        Ok(json!({"refund_lamports": rent}))
    })?;
    let p1 = key.wallet(&r, &digest)?;
    let rest = p1.stage(demo, "C_recreate_later", vec![], 5, false)?;
    demo.accept("C_reuse_after_recreate", Tx::v1(&[rest, vec![wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 1, EXPIRY), r.close()]].concat()), |demo, _| {
        wallet.check(demo, DEPOSIT - 2 * AMOUNT, 2, None).map(|_| Value::Null)
    })?;

    for len in [RECEIPT_LEN, VAULT_LEN, PLAN_VAULT_LEN] {
        let k = Keypair::new();
        let ixs = [transfer(&payer, &k.pubkey(), demo.rent(len)), allocate(&k.pubkey(), len as u64), assign(&k.pubkey(), &BASALT)];
        demo.accept(&format!("C_allocate_assign_{len}"), Tx::v1(&ixs).cosigned(&[&k]), |demo, _| {
            let account = demo.svm.get_account(&k.pubkey()).ok_or("missing")?;
            equal((account.owner, account.data.len(), account.data.iter().all(|b| *b == 0)), (BASALT, len, true))?;
            Ok(Value::Null)
        })?;
        let a = k.pubkey();
        let ta = [wallet.address, recipient, a];
        if len == RECEIPT_LEN {
            demo.reject_ix("C_blank93_withdraw", wallet.withdraw(a, payer, recipient, AMOUNT, 2, EXPIRY), Custom(1), &ta)?;
            demo.reject_ix("C_blank93_begin", with_receipt(p1.begin(), a), InvalidSeeds, &ta)?;
            demo.reject_ix("C_blank93_advance", with_receipt(p1.advance(0, 1), a), InvalidSeeds, &ta)?;
            demo.reject_ix("C_blank93_close", with_receipt(r.close(), a), InvalidSeeds, &ta)?;
        }
        demo.reject_ix(&format!("C_blank{len}_as_vault"), with_vault(wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 2, EXPIRY), a), InvalidAccountData, &ta)?;
    }
    let _ = put;
    Ok(())
}

fn generic(demo: &mut Demo, key: &SlhKey, probe: bool) -> Result<()> {
    let payer = demo.payer.pubkey();
    let r = Receipt::new(payer, "basalt-receipt-F");
    let contexts = [b"".to_vec(), b"Example/session/1".to_vec(), vec![b'x'; 255]];
    for context in &contexts {
        for len in [1usize, 32, 256] {
            let message: Vec<u8> = (0..len).map(|i| i as u8 ^ 0x5a).collect();
            let label = format!("F_context{}_message{len}", context.len());
            let p = key.proof(&r, context, &message)?;
            p.verify(demo, &label)?;
            let expected = hash(&[&[0, context.len() as u8][..], context, &message].concat());
            let stored = r.data(demo).ok_or("receipt missing")?;
            let ok = p.binding() == expected && stored[0] == 8 && stored[33..65] == expected;
            demo.note(&format!("{label}_binding"), ok, &hex(&expected));
        }
    }
    let p = key.proof(&r, b"Example/session/1", &[1; 32])?;
    let long = r.begin(&key.public, b"Example/session/1", &[0; 257], &p.signature);
    demo.reject_ix("F_message_257_refused", long, InvalidInstructionData, &[r.address])?;

    let wallet = vault(demo, "F", 0xF0, key)?;
    let recipient = Keypair::new().pubkey();
    let t = [wallet.address, recipient, r.address];
    let digest = wallet.withdrawal_digest(r.sponsor, recipient, AMOUNT, 0, EXPIRY);
    key.proof(&r, b"Example/session/1", &digest)?.verify(demo, "F_session_receipt")?;
    demo.reject_ix("F_session_receipt_withdraw", wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 0, EXPIRY), Custom(1), &t)?;
    demo.reject_ix("F_session_receipt_authorize", wallet.authorize(r.address, r.sponsor, 0, EXPIRY, &[7; 32]), Custom(1), &t)?;
    demo.reject_ix("F_session_receipt_execute", wallet.execute(r.address, r.sponsor, MEMO, 0, EXPIRY, &[], b"x", vec![]), Custom(1), &t)?;

    if !probe {
        demo.skip("F_probe_program", "probe ELF not provided");
        return Ok(());
    }
    let action = b"open session 1".to_vec();
    let message = hash(&[PROBE.as_ref(), &action].concat());
    key.proof(&r, b"Example/session/1", &message)?.verify(demo, "F_probe_receipt")?;
    let call = |action: &[u8], receipt: Address| Instruction {
        program_id: PROBE,
        accounts: vec![ro(receipt)],
        data: [&[1u8][..], &key.public, action].concat(),
    };
    demo.accept("F_probe_accepts_receipt", Tx::v1(&[call(&action, r.address)]), |_, meta| {
        Ok(json!({"probe_compute_units": meta.compute_units_consumed}))
    })?;
    demo.reject_ix("F_probe_other_action", call(b"open session 2", r.address), Custom(7), &[r.address])?;
    key.wallet(&r, &message)?.verify(demo, "F_probe_wallet_context")?;
    demo.reject_ix("F_probe_wallet_context_refused", call(&action, r.address), Custom(7), &[r.address])?;
    Ok(())
}
