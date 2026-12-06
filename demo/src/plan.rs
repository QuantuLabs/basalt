use super::*;
use sol::{domain, vault};

pub(super) fn run(demo: &mut Demo, key: &SlhKey) {
    demo.group("D_plans", |demo| plans(demo, key));
}

/// Claim instructions of a plan whose first claim uses `nonce`, and its head.
pub(super) fn chain(wallet: &Wallet, payments: &[(Address, u64)], nonce: u64, expiry: u64) -> ([u8; 32], Vec<Instruction>) {
    let mut next = EMPTY;
    let mut claims = Vec::new();
    for (i, &(recipient, amount)) in payments.iter().enumerate().rev() {
        let n = nonce + i as u64;
        claims.push(wallet.claim(recipient, amount, n, &next));
        next = wallet.link(recipient, amount, n, expiry, &next);
    }
    claims.reverse();
    (next, claims)
}

/// Authorize `head` in three transactions; the receipt is closed in the last one.
pub(super) fn authorize(demo: &mut Demo, label: &str, key: &SlhKey, wallet: Wallet, nonce: u64, expiry: u64, head: [u8; 32]) -> Result<()> {
    let r = Receipt::new(demo.payer.pubkey(), "basalt-receipt-D");
    let p = key.wallet(&r, &wallet.plan_digest(r.sponsor, nonce, expiry, &head))?;
    let mut tx3 = p.stage(demo, label, vec![], 5, false)?;
    tx3.extend([wallet.authorize(r.address, r.sponsor, nonce, expiry, &head), r.close()]);
    let lamports = demo.balance(wallet.address);
    demo.accept(&format!("{label}_tx3_authorize"), Tx::v1(&tx3), |demo, _| {
        let stored = if head == EMPTY { (EMPTY, 0) } else { (head, expiry) };
        wallet.check(demo, lamports, nonce + 1, Some(stored))?;
        equal(demo.balance(r.address), 0)?;
        Ok(Value::Null)
    })
}

fn plans(demo: &mut Demo, key: &SlhKey) -> Result<()> {
    let wallet = vault(demo, "D", 0xD0, key)?;
    let recipients: Vec<Address> = (0..3).map(|_| Keypair::new().pubkey()).collect();
    let amounts = [1_100_000, 1_300_000, 1_700_000];
    let payments: Vec<_> = recipients.iter().copied().zip(amounts).collect();
    let t: Vec<Address> = [wallet.address].into_iter().chain(recipients.iter().copied()).collect();
    let (head, claims) = chain(&wallet, &payments, 1, EXPIRY);
    demo.reject_ix("D_claim_without_plan", claims[0].clone(), InvalidArgument, &t)?;
    authorize(demo, "D_authorize", key, wallet, 0, EXPIRY, head)?;
    equal(demo.svm.get_account(&wallet.address).map(|a| a.data.len()), Some(PLAN_VAULT_LEN))?;
    demo.reject("D_claim_wrong_order", Tx::legacy(&claims[1..2]), InvalidArgument, &t)?;
    let mut changed = claims[0].clone();
    changed.accounts[1].pubkey = recipients[1];
    demo.reject("D_claim_changed_recipient", Tx::legacy(&[changed]), InvalidArgument, &t)?;
    let mut changed = claims[0].clone();
    changed.data[1] ^= 1;
    demo.reject("D_claim_changed_amount", Tx::legacy(&[changed]), InvalidArgument, &t)?;
    let mut changed = claims[0].clone();
    changed.data[20] ^= 1;
    demo.reject("D_claim_changed_next", Tx::legacy(&[changed]), InvalidArgument, &t)?;
    let mut changed = claims[0].clone();
    changed.data[9] ^= 1;
    demo.reject("D_claim_changed_nonce", Tx::legacy(&[changed]), InvalidArgument, &t)?;
    let mut paid = 0;
    for (i, claim) in claims.iter().enumerate() {
        paid += amounts[i];
        let next = chain(&wallet, &payments[i + 1..], 2 + i as u64, EXPIRY).0;
        let lamports = DEPOSIT - paid;
        demo.accept(&format!("D_claim_{}", i + 1), Tx::legacy(std::slice::from_ref(claim)), |demo, _| {
            wallet.check(demo, lamports, 2 + i as u64, Some((next, if next == EMPTY { 0 } else { EXPIRY })))?;
            equal(demo.balance(recipients[i]), amounts[i])?;
            Ok(Value::Null)
        })?;
    }
    demo.reject("D_claim_replay", Tx::legacy(&claims[2..3]), InvalidArgument, &t)?;
    let claim_rows: Vec<_> = (1..=3).map(|i| demo.stat(&format!("D_claim_{i}"))).collect();
    sol::report(demo, json!({"case": "D_claims_legacy", "claims": claim_rows, "authorize": [
        demo.stat("D_authorize_tx1_begin"), demo.stat("D_authorize_tx2_advance"), demo.stat("D_authorize_tx3_authorize")]}));

    let (old, old_claims) = chain(&wallet, &payments[..1], 5, EXPIRY);
    authorize(demo, "D_plan_old", key, wallet, 4, EXPIRY, old)?;
    let (new, new_claims) = chain(&wallet, &payments[1..2], 6, EXPIRY);
    authorize(demo, "D_replace", key, wallet, 5, EXPIRY, new)?;
    let mut stale = old_claims[0].clone();
    stale.data[9..17].copy_from_slice(&6u64.to_le_bytes());
    demo.reject("D_replaced_plan_claim", Tx::legacy(&[stale]), InvalidArgument, &t)?;
    authorize(demo, "D_cancel", key, wallet, 6, EXPIRY, EMPTY)?;
    demo.reject("D_cancelled_claim", Tx::legacy(&new_claims), InvalidArgument, &t)?;

    let (soon, soon_claims) = chain(&wallet, &payments[..1], 8, SLOT);
    authorize(demo, "D_short_expiry", key, wallet, 7, SLOT, soon)?;
    demo.svm.warp_to_slot(SLOT + 1);
    demo.reject("D_claim_expired", Tx::legacy(&soon_claims), InvalidArgument, &t)?;

    let (live, live_claims) = chain(&wallet, &payments[..1], 9, EXPIRY);
    authorize(demo, "D_before_withdraw", key, wallet, 8, EXPIRY, live)?;
    let r = Receipt::new(demo.payer.pubkey(), "basalt-receipt-D");
    let recipient = recipients[2];
    let p = key.wallet(&r, &wallet.withdrawal_digest(r.sponsor, recipient, AMOUNT, 9, EXPIRY))?;
    let mut tx3 = p.stage(demo, "D_withdraw", vec![], 5, false)?;
    tx3.extend([wallet.withdraw(r.address, r.sponsor, recipient, AMOUNT, 9, EXPIRY), r.close()]);
    let lamports = demo.balance(wallet.address);
    demo.accept("D_withdraw_clears_plan", Tx::v1(&tx3), |demo, _| {
        wallet.check(demo, lamports - AMOUNT, 10, Some((EMPTY, 0))).map(|_| Value::Null)
    })?;
    let mut after = live_claims[0].clone();
    after.data[9..17].copy_from_slice(&10u64.to_le_bytes());
    demo.reject("D_claim_after_withdraw", Tx::legacy(&[after]), InvalidArgument, &t)?;

    let poor = Wallet::new(domain(0xD1), key.public);
    let floor = demo.rent(VAULT_LEN);
    demo.fund_vault("D_poor_prefund", poor, floor)?;
    demo.initialize("D_poor_initialize", poor, floor)?;
    let r = Receipt::new(demo.payer.pubkey(), "basalt-receipt-D");
    let p = key.wallet(&r, &poor.plan_digest(r.sponsor, 0, EXPIRY, &head))?;
    let tx3 = p.stage(demo, "D_poor", vec![], 5, false)?;
    demo.send("D_poor_verify", &tx3)?;
    demo.reject_ix("D_first_plan_rent_check", poor.authorize(r.address, r.sponsor, 0, EXPIRY, &head), InsufficientFunds, &[poor.address, r.address])?;
    equal(demo.svm.get_account(&poor.address).map(|a| a.data.len()), Some(VAULT_LEN))?;
    let top = demo.rent(PLAN_VAULT_LEN) - floor;
    demo.send("D_poor_top_up", &[transfer(&demo.payer.pubkey(), &poor.address, top)])?;
    demo.accept("D_first_plan_extends_81_to_121", Tx::v1(&[poor.authorize(r.address, r.sponsor, 0, EXPIRY, &head), r.close()]), |demo, _| {
        equal(demo.svm.get_account(&poor.address).map(|a| a.data.len()), Some(PLAN_VAULT_LEN))?;
        poor.check(demo, floor + top, 1, Some((head, EXPIRY))).map(|_| json!({"rent_81": floor, "rent_121": floor + top}))
    })?;
    Ok(())
}
