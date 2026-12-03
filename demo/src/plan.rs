use super::*;

const EMPTY: [u8; 32] = [0; 32];
const PLAN_STATE_BYTES: usize = STATE_BYTES + 40;
const AMOUNTS: [u64; 3] = [1_100_000, 1_300_000, 1_700_000];

struct SignedPlan {
    signature: [u8; SIGNATURE_BYTES],
    authorize: Instruction,
    head: [u8; 32],
    claims: Vec<Instruction>,
}

struct Fixture {
    vault: Address,
    bump: u8,
    key: [u8; 32],
    expiry: u64,
    recipients: [Address; 3],
    funded: u64,
}

impl Fixture {
    fn sign(
        &self,
        demo: &Demo,
        script: &Path,
        key: &Path,
        nonce: u64,
        cancel: bool,
    ) -> Result<SignedPlan> {
        let domain = hex(&DOMAIN);
        let program = hex(WALLET.as_ref());
        let vault = hex(self.vault.as_ref());
        let nonce_arg = nonce.to_string();
        let expiry_arg = self.expiry.to_string();
        let payments = std::array::from_fn::<_, 3, _>(|i| {
            format!("{}:{}", hex(self.recipients[i].as_ref()), AMOUNTS[i])
        });
        let mut args = vec![
            "--domain",
            &domain,
            "--program",
            &program,
            "--vault",
            &vault,
            "--nonce",
            &nonce_arg,
            "--expiry-slot",
            &expiry_arg,
        ];
        if cancel {
            args.push("--cancel");
        } else {
            for payment in &payments {
                args.extend(["--pay", payment]);
            }
        }
        let response = client(script, "plan", key, &args)?;
        assert_eq!(read_hex::<32>(&response, "public_key")?, self.key);
        let head = read_hex::<32>(&response, "head")?;
        assert_eq!(head == EMPTY, cancel);
        let authorize_data = read_hex::<49>(&response, "authorize_data")?;
        assert_eq!(authorize_data[0], 2);
        assert_eq!(authorize_data[1..9], nonce.to_le_bytes());
        assert_eq!(authorize_data[9..17], self.expiry.to_le_bytes());
        assert_eq!(authorize_data[17..], head);
        let authorize = Instruction::new_with_bytes(
            WALLET,
            &authorize_data,
            vec![
                AccountMeta::new(self.vault, false),
                AccountMeta::new_readonly(demo.staging.pubkey(), false),
                AccountMeta::new_readonly(VERIFIER, false),
            ],
        );
        let rows = response["payments"]
            .as_array()
            .ok_or("missing client payments")?;
        assert_eq!(rows.len(), if cancel { 0 } else { AMOUNTS.len() });
        let mut claims = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let recipient = self.recipients[i];
            assert_eq!(read_hex::<32>(row, "recipient")?, recipient.to_bytes());
            assert_eq!(row["amount"].as_u64(), Some(AMOUNTS[i]));
            let claim_nonce = nonce + 1 + i as u64;
            assert_eq!(row["nonce"].as_u64(), Some(claim_nonce));
            let next = read_hex::<32>(row, "next")?;
            assert_eq!(next == EMPTY, i + 1 == rows.len());
            let data = read_hex::<49>(row, "claim_data")?;
            assert_eq!(data[0], 3);
            assert_eq!(data[1..9], AMOUNTS[i].to_le_bytes());
            assert_eq!(data[9..17], claim_nonce.to_le_bytes());
            assert_eq!(data[17..], next);
            claims.push(Instruction::new_with_bytes(
                WALLET,
                &data,
                vec![
                    AccountMeta::new(self.vault, false),
                    AccountMeta::new(recipient, false),
                ],
            ));
        }
        Ok(SignedPlan {
            signature: read_hex(&response, "signature")?,
            authorize,
            head,
            claims,
        })
    }

    fn check(&self, demo: &Demo, nonce: u64, head: Option<[u8; 32]>, paid: [u64; 3]) {
        let mut expected = vault_state(&self.key, self.bump, nonce);
        let expiry = if let Some(head) = head {
            let expiry = if head == EMPTY { 0 } else { self.expiry };
            expected.extend_from_slice(&head);
            expected.extend_from_slice(&expiry.to_le_bytes());
            assert_eq!(expected.len(), PLAN_STATE_BYTES);
            expiry
        } else {
            0
        };
        let vault = demo
            .svm
            .get_account(&self.vault)
            .expect("plan vault exists");
        assert_eq!(vault.owner, WALLET);
        assert!(!vault.executable);
        assert_eq!(vault.data, expected);
        assert_eq!(vault.lamports, self.funded - paid.iter().sum::<u64>());
        let balances = self.recipients.map(|address| demo.balance(address));
        assert_eq!(balances, paid);
        println!(
            "{}",
            json!({
                "stage": "plan_state", "nonce": nonce, "head": head.map(|head| hex(&head)),
                "expiry_slot": expiry, "account_bytes": vault.data.len(),
                "vault_lamports": vault.lamports, "recipient_lamports": balances,
            })
        );
    }
}

fn authorize(
    demo: &mut Demo,
    label: &str,
    plan: &SignedPlan,
    claims: &[Instruction],
    rent: u64,
) -> Result<()> {
    let staging = demo.staging.pubkey();
    let payer = demo.payer.pubkey();
    let (prefix, tail) = plan.signature.split_at(2 * V1_CHUNK_BYTES);
    let tx_start = demo.transactions;
    demo.upload(label, prefix, rent, true)?;
    let payer_before = demo.balance(payer);
    let mut instructions = vec![
        write_chunk(staging, prefix.len(), tail)?,
        plan.authorize.clone(),
    ];
    instructions.extend_from_slice(claims);
    instructions.push(demo.staging_close());
    let meta = demo.send(&format!("{label}_tail"), &instructions, true, None)?;
    assert!(
        meta.logs
            .contains(&format!("Program {VERIFIER} invoke [2]"))
    );
    assert!(meta.logs.contains(&format!("Program {VERIFIER} success")));
    assert!(demo.svm.get_account(&staging).is_none());
    let payer_after = demo.balance(payer);
    assert_eq!(payer_after + meta.fee, payer_before + rent);
    assert_eq!(demo.transactions - tx_start, 3);
    println!(
        "{}",
        json!({
            "stage": "plan_staging_refund", "authorization": label, "signature": meta.signature.to_string(),
            "rent_refunded": rent, "payer_before": payer_before, "payer_after": payer_after,
        })
    );
    Ok(())
}

fn claim(demo: &mut Demo, label: &str, instruction: &Instruction, reject: bool) -> Result<()> {
    let payer = demo.payer.pubkey();
    let vault = instruction.accounts[0].pubkey;
    let recipient = instruction.accounts[1].pubkey;
    let before = [vault, recipient].map(|address| demo.svm.get_account(&address));
    let payer_before = demo.balance(payer);
    let (error, meta) = demo.submit(label, std::slice::from_ref(instruction), false, true)?;
    assert!(meta.logs.contains(&format!("Program {WALLET} invoke [1]")));
    assert_eq!(payer_before - demo.balance(payer), meta.fee);
    if reject {
        assert!(
            matches!(error, Some(TransactionError::InstructionError(0, _))),
            "{label}: {error:?}"
        );
        assert_eq!(
            [vault, recipient].map(|address| demo.svm.get_account(&address)),
            before
        );
        println!(
            "{}",
            json!({
                "stage": "plan_rejected_state_unchanged", "attempt": label,
                "recipient": recipient.to_string(), "recipient_lamports": demo.balance(recipient),
                "vault_lamports": demo.balance(vault), "payer_fee": meta.fee,
            })
        );
    } else {
        assert_eq!(error, None, "{label}");
    }
    Ok(())
}

fn at_nonce(instruction: &Instruction, nonce: u64) -> Instruction {
    let mut instruction = instruction.clone();
    instruction.data[9..17].copy_from_slice(&nonce.to_le_bytes());
    instruction
}

pub(super) fn run(
    demo: &mut Demo,
    script: &Path,
    direct_vault: Address,
    pay_together: bool,
) -> Result<()> {
    demo.staging = Keypair::new();
    let payer = demo.payer.pubkey();
    let key_dir = tempfile::tempdir()?;
    let key = key_dir.path().join("slh-plan.pem");
    let public_key = read_hex::<32>(&client(script, "keygen", &key, &[])?, "public_key")?;
    assert_ne!(public_key, EMPTY);
    assert_eq!(fs::metadata(&key)?.permissions().mode() & 0o7777, 0o600);
    let (vault, bump) =
        Address::find_program_address(&[b"quantu-keep-v1", &DOMAIN, &public_key], &WALLET);
    assert_ne!(vault, direct_vault);
    assert!(demo.svm.get_account(&vault).is_none());
    let fixture = Fixture {
        vault,
        bump,
        key: public_key,
        expiry: demo.svm.get_sysvar::<Clock>().slot + 50,
        recipients: std::array::from_fn(|_| Keypair::new().pubkey()),
        funded: demo.svm.minimum_balance_for_rent_exemption(STATE_BYTES) + DEPOSIT,
    };
    let (payer_start, tx_start, fees_start, compute_start) = (
        demo.balance(payer),
        demo.transactions,
        demo.fees,
        demo.compute_units,
    );
    demo.initialize_vault(
        if pay_together {
            "bulk_fund_initialize_vault"
        } else {
            "plan_fund_initialize_vault"
        },
        vault,
        &public_key,
        fixture.funded,
    )?;
    let mut paid = [0; 3];
    fixture.check(demo, 0, None, paid);
    println!(
        "{}",
        json!({
            "stage": "plan_context", "payer": payer.to_string(), "vault": vault.to_string(),
            "staging": demo.staging.pubkey().to_string(), "expiry_slot": fixture.expiry,
            "recipients": fixture.recipients.map(|address| address.to_string()), "amounts": AMOUNTS,
            "plan_rent_minimum": demo.svm.minimum_balance_for_rent_exemption(PLAN_STATE_BYTES),
        })
    );

    let staging_rent = demo.svm.minimum_balance_for_rent_exemption(SIGNATURE_BYTES);
    let plan = fixture.sign(demo, script, &key, 0, false)?;
    let next = |i: usize| <[u8; 32]>::try_from(&plan.claims[i].data[17..]).unwrap();
    let (funded_tx, funded_fees, funded_compute) =
        (demo.transactions, demo.fees, demo.compute_units);
    if pay_together {
        authorize(
            demo,
            "bulk_three_payments",
            &plan,
            &plan.claims,
            staging_rent,
        )?;
        fixture.check(demo, 4, Some(EMPTY), AMOUNTS);
        assert_eq!(demo.transactions - funded_tx, 3);
        println!(
            "{}",
            json!({
                "stage": "bulk_accepted", "payment_transactions": demo.transactions - funded_tx,
                "funding_transactions": funded_tx - tx_start, "payments": AMOUNTS.len(),
                "payment_fees": demo.fees - funded_fees, "payment_compute_units": demo.compute_units - funded_compute,
                "nonce": 4
            })
        );
        return Ok(());
    }
    authorize(
        demo,
        "plan_first_payment",
        &plan,
        &plan.claims[..1],
        staging_rent,
    )?;
    paid[0] = AMOUNTS[0];
    fixture.check(demo, 2, Some(next(0)), paid);
    let first_payment_tx = demo.transactions - funded_tx;
    assert_eq!(first_payment_tx, 3);

    for (i, label) in [(1, "plan_second_payment"), (2, "plan_third_payment")] {
        claim(demo, label, &plan.claims[i], false)?;
        paid[i] = AMOUNTS[i];
        fixture.check(demo, (i + 2) as u64, Some(next(i)), paid);
    }
    let nominal_transactions = demo.transactions - funded_tx;
    assert_eq!(nominal_transactions, 5);
    println!(
        "{}",
        json!({
            "stage": "plan_nominal_accepted", "transactions_through_first_payment": first_payment_tx,
            "nominal_payment_transactions": nominal_transactions, "funding_transactions": funded_tx - tx_start,
            "nominal_payment_compute_units": demo.compute_units - funded_compute,
            "nominal_payment_fees": demo.fees - funded_fees,
            "nonce": 4,
        })
    );
    claim(
        demo,
        "plan_reject_consumed",
        &at_nonce(&plan.claims[2], 4),
        true,
    )?;
    fixture.check(demo, 4, Some(EMPTY), paid);

    let active = fixture.sign(demo, script, &key, 4, false)?;
    authorize(demo, "plan_rearm", &active, &[], staging_rent)?;
    fixture.check(demo, 5, Some(active.head), paid);
    let mut substitution = active.claims[0].clone();
    substitution.accounts[1].pubkey = Keypair::new().pubkey();
    claim(
        demo,
        "plan_reject_recipient_substitution",
        &substitution,
        true,
    )?;
    let blockhash = demo.svm.latest_blockhash();
    demo.svm.expire_blockhash();
    assert_ne!(demo.svm.latest_blockhash(), blockhash);
    claim(demo, "plan_reject_active_replay", &plan.claims[1], true)?;
    fixture.check(demo, 5, Some(active.head), paid);
    claim(
        demo,
        "plan_legitimate_after_rejections",
        &active.claims[0],
        false,
    )?;
    paid[0] += AMOUNTS[0];
    fixture.check(demo, 6, Some(active.claims[0].data[17..].try_into()?), paid);

    let cancel = fixture.sign(demo, script, &key, 6, true)?;
    authorize(demo, "plan_cancel", &cancel, &[], staging_rent)?;
    fixture.check(demo, 7, Some(EMPTY), paid);
    claim(
        demo,
        "plan_reject_cancelled",
        &at_nonce(&active.claims[1], 7),
        true,
    )?;
    fixture.check(demo, 7, Some(EMPTY), paid);

    let expiring = fixture.sign(demo, script, &key, 7, false)?;
    authorize(demo, "plan_before_expiry", &expiring, &[], staging_rent)?;
    demo.svm.warp_to_slot(fixture.expiry + 1);
    claim(demo, "plan_reject_expired", &expiring.claims[0], true)?;
    fixture.check(demo, 8, Some(expiring.head), paid);

    let fees = demo.fees - fees_start;
    let payer_after = demo.balance(payer);
    let vault_after = demo.balance(vault);
    let balances = fixture.recipients.map(|address| demo.balance(address));
    assert_eq!(
        payer_start,
        payer_after + vault_after + balances.iter().sum::<u64>() + fees
    );
    println!(
        "{}",
        json!({
            "stage": "plan_accepted", "transactions": demo.transactions - tx_start,
            "compute_units": demo.compute_units - compute_start, "total_fees": fees, "nonce": 8,
            "payer_before_fixture": payer_start, "payer_after_fixture": payer_after,
            "vault_lamports": vault_after, "recipient_lamports": balances,
        })
    );
    Ok(())
}
