use litesvm::{LiteSVM, types::TransactionMetadata};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage, v1};
use solana_signer::Signer;
use solana_system_interface::{
    instruction::{create_account, transfer},
    program as system,
};
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::{
    env, error::Error, fmt::Write, fs, os::unix::fs::PermissionsExt, path::Path, process::Command,
    time::Instant,
};

mod plan;
#[allow(dead_code)]
#[path = "../stager/src/protocol.rs"]
mod protocol;
use protocol::{CLOSE, SIGNATURE_BYTES, V1_CHUNK_BYTES, VERIFIER, WRITE};

const WALLET: Address = Address::new_from_array([0x60; 32]);
const STAGER: Address = Address::new_from_array([0x52; 32]);
const DOMAIN: [u8; 32] = [0x42; 32];
const STATE_BYTES: usize = 81;
const STARTING_LAMPORTS: u64 = 1_000_000_000;
const DEPOSIT: u64 = 10_000_000;
const AMOUNT: u64 = 2_000_000;
const FEE_PER_SIGNATURE: u64 = 5_000;
const USAGE: &str = "Usage: pqs-wallet-demo WALLET.so PQS.so STAGER.so client/wallet.py\n\
     Set PQS_OPENSSL to a local OpenSSL with SLH-DSA support when needed.";

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn hex(bytes: &[u8]) -> String {
    let mut encoded = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(encoded, "{byte:02x}").unwrap();
    }
    encoded
}

fn read_hex<const N: usize>(json: &Value, field: &str) -> Result<[u8; N]> {
    let value = json[field].as_str().ok_or("missing client JSON field")?;
    if !value.is_ascii() || value.len() != 2 * N {
        return Err(format!("invalid client field length for {field}").into());
    }
    let mut bytes = [0; N];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&value[2 * index..2 * index + 2], 16)?;
    }
    Ok(bytes)
}

fn client(script: &Path, operation: &str, key: &Path, arguments: &[&str]) -> Result<Value> {
    let started = Instant::now();
    let output = Command::new("python3")
        .arg(script)
        .arg(operation)
        .arg(key)
        .args(arguments)
        .output()?;
    if !output.status.success() {
        return Err(format!("local client {operation} failed ({})", output.status).into());
    }
    println!(
        "{}",
        json!({"stage": operation, "local_us": started.elapsed().as_micros()})
    );
    Ok(serde_json::from_slice(&output.stdout)?)
}

struct Intent {
    vault: Address,
    recipient: Address,
    amount: u64,
    nonce: u64,
    expiry: u64,
}

impl Intent {
    fn fields(&self) -> impl Iterator<Item = u8> {
        self.amount
            .to_le_bytes()
            .into_iter()
            .chain(self.nonce.to_le_bytes())
            .chain(self.expiry.to_le_bytes())
    }

    fn sign(
        &self,
        script: &Path,
        key: &Path,
        public_key: &[u8; 32],
    ) -> Result<[u8; SIGNATURE_BYTES]> {
        let response = client(
            script,
            "sign",
            key,
            &[
                "--domain",
                &hex(&DOMAIN),
                "--program",
                &hex(WALLET.as_ref()),
                "--vault",
                &hex(self.vault.as_ref()),
                "--recipient",
                &hex(self.recipient.as_ref()),
                "--amount",
                &self.amount.to_string(),
                "--nonce",
                &self.nonce.to_string(),
                "--expiry-slot",
                &self.expiry.to_string(),
            ],
        )?;
        assert_eq!(&read_hex::<32>(&response, "public_key")?, public_key);
        let mut digest = Sha256::new();
        digest.update(b"QuantuKeep/withdraw/1");
        for bytes in [
            &DOMAIN[..],
            WALLET.as_ref(),
            self.vault.as_ref(),
            public_key,
            self.recipient.as_ref(),
            VERIFIER.as_ref(),
        ] {
            digest.update(bytes);
        }
        digest.update(self.fields().collect::<Vec<_>>());
        let expected: [u8; 32] = digest.finalize().into();
        assert_eq!(read_hex::<32>(&response, "digest")?, expected);
        read_hex(&response, "signature")
    }

    fn withdraw(&self, staging: Address) -> Instruction {
        Instruction::new_with_bytes(
            WALLET,
            &std::iter::once(1).chain(self.fields()).collect::<Vec<_>>(),
            vec![
                AccountMeta::new(self.vault, false),
                AccountMeta::new(self.recipient, false),
                AccountMeta::new_readonly(staging, false),
                AccountMeta::new_readonly(VERIFIER, false),
            ],
        )
    }
}

struct Demo {
    svm: LiteSVM,
    payer: Keypair,
    staging: Keypair,
    fees: u64,
    max_wire_bytes: usize,
    transactions: usize,
    compute_units: u64,
}

impl Demo {
    fn send(
        &mut self,
        label: &str,
        instructions: &[Instruction],
        stage_signs: bool,
        expected_error: Option<InstructionError>,
    ) -> Result<TransactionMetadata> {
        let (error, meta) = self.submit(label, instructions, stage_signs, false)?;
        assert_eq!(
            error,
            expected_error.map(|error| TransactionError::InstructionError(0, error)),
            "{label}"
        );
        Ok(meta)
    }

    fn submit(
        &mut self,
        label: &str,
        instructions: &[Instruction],
        stage_signs: bool,
        legacy: bool,
    ) -> Result<(Option<TransactionError>, TransactionMetadata)> {
        let started = Instant::now();
        let mut signers = vec![&self.payer];
        if stage_signs {
            signers.push(&self.staging);
        }
        let blockhash = self.svm.latest_blockhash();
        let payer = self.payer.pubkey();
        let (message, format, max_wire) = if legacy {
            (
                VersionedMessage::Legacy(Message::new_with_blockhash(
                    instructions,
                    Some(&payer),
                    &blockhash,
                )),
                "legacy",
                1232,
            )
        } else {
            let config = v1::TransactionConfig::empty()
                .with_compute_unit_limit(1_400_000)
                .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
            (
                VersionedMessage::V1(v1::Message::try_compile_with_config(
                    &payer,
                    instructions,
                    blockhash,
                    config,
                )?),
                "v1",
                v1::MAX_TRANSACTION_SIZE,
            )
        };
        let tx = VersionedTransaction::try_new(message, &signers)?;
        let wire = wincode::serialize(&tx)?;
        assert_eq!(v1::MAX_TRANSACTION_SIZE, 4096);
        assert!(wire.len() <= max_wire, "{label}");
        let tx: VersionedTransaction = wincode::deserialize(&wire)?;
        let signatures: Vec<_> = tx.signatures.iter().map(ToString::to_string).collect();
        assert_eq!(signatures.len(), signers.len());
        let (error, meta) = match self.svm.send_transaction(tx) {
            Ok(meta) => (None, meta),
            Err(failure) => (Some(failure.err), failure.meta),
        };
        println!(
            "{}",
            json!({
                "stage": label,
                "format": format,
                "blockhash": blockhash.to_string(),
                "signatures": signatures,
                "wire_bytes": wire.len(),
                "compute_units": meta.compute_units_consumed,
                "fee_lamports": meta.fee,
                "local_us": started.elapsed().as_micros(),
                "error": error.as_ref().map(|error| format!("{error:?}")),
                "logs": meta.logs,
            })
        );
        assert_eq!(meta.signature.to_string(), signatures[0], "{label}");
        assert_eq!(
            meta.fee,
            FEE_PER_SIGNATURE * signers.len() as u64,
            "{label}"
        );
        self.fees += meta.fee;
        self.max_wire_bytes = self.max_wire_bytes.max(wire.len());
        self.transactions += 1;
        self.compute_units += meta.compute_units_consumed;
        Ok((error, meta))
    }

    fn balance(&self, address: Address) -> u64 {
        self.svm.get_balance(&address).unwrap_or_default()
    }

    fn upload(&mut self, label: &str, signature: &[u8], rent: u64, create: bool) -> Result<()> {
        let staging = self.staging.pubkey();
        for (index, chunk) in signature.chunks(V1_CHUNK_BYTES).enumerate() {
            let mut instructions = Vec::new();
            if create && index == 0 {
                instructions.push(create_account(
                    &self.payer.pubkey(),
                    &staging,
                    rent,
                    SIGNATURE_BYTES as u64,
                    &STAGER,
                ));
            }
            instructions.push(write_chunk(staging, index * V1_CHUNK_BYTES, chunk)?);
            self.send(&format!("{label}_{}", index + 1), &instructions, true, None)?;
        }
        let staged = self
            .svm
            .get_account(&staging)
            .ok_or("missing staging account")?;
        assert_eq!(staged.owner, STAGER);
        assert_eq!(staged.lamports, rent);
        assert!(!staged.executable);
        assert_eq!(staged.data.len(), SIGNATURE_BYTES);
        assert_eq!(&staged.data[..signature.len()], signature);
        assert!(staged.data[signature.len()..].iter().all(|&byte| byte == 0));
        Ok(())
    }

    fn check_vault(
        &self,
        intent: &Intent,
        public_key: &[u8; 32],
        bump: u8,
        lamports: u64,
        nonce: u64,
    ) {
        let account = self.svm.get_account(&intent.vault).expect("vault exists");
        assert_eq!(account.owner, WALLET);
        assert!(!account.executable);
        assert_eq!(account.data, vault_state(public_key, bump, nonce));
        assert_eq!(account.lamports, lamports);
    }

    fn initialize_vault(
        &mut self,
        label: &str,
        vault: Address,
        public_key: &[u8; 32],
        lamports: u64,
    ) -> Result<()> {
        let payer = self.payer.pubkey();
        let init = Instruction::new_with_bytes(
            WALLET,
            &[&[0], &DOMAIN[..], &public_key[..]].concat(),
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(vault, false),
                AccountMeta::new_readonly(system::ID, false),
            ],
        );
        self.send(
            label,
            &[transfer(&payer, &vault, lamports), init],
            false,
            None,
        )?;
        Ok(())
    }

    fn staging_close(&self) -> Instruction {
        Instruction::new_with_bytes(
            STAGER,
            &[CLOSE],
            vec![
                AccountMeta::new(self.staging.pubkey(), true),
                AccountMeta::new(self.payer.pubkey(), true),
            ],
        )
    }
}

fn vault_state(public_key: &[u8; 32], bump: u8, nonce: u64) -> Vec<u8> {
    let mut state = b"QKEEPV01".to_vec();
    state.extend_from_slice(&DOMAIN);
    state.extend_from_slice(public_key);
    state.extend_from_slice(&nonce.to_le_bytes());
    state.push(bump);
    state
}

fn write_chunk(staging: Address, offset: usize, chunk: &[u8]) -> Result<Instruction> {
    let mut data = vec![WRITE];
    data.extend_from_slice(&u16::try_from(offset)?.to_le_bytes());
    data.extend_from_slice(chunk);
    Ok(Instruction::new_with_bytes(
        STAGER,
        &data,
        vec![AccountMeta::new(staging, true)],
    ))
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let [wallet_elf, pqs_elf, stager_elf, script] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let script = Path::new(script);
    let started = Instant::now();
    let mut demo = Demo {
        svm: LiteSVM::new()
            .with_sigverify(true)
            .with_blockhash_check(true)
            .with_log_bytes_limit(None),
        payer: Keypair::new(),
        staging: Keypair::new(),
        fees: 0,
        max_wire_bytes: 0,
        transactions: 0,
        compute_units: 0,
    };
    for (id, elf) in [
        (WALLET, wallet_elf),
        (VERIFIER, pqs_elf),
        (STAGER, stager_elf),
    ] {
        let bytes = fs::read(elf)?;
        demo.svm.add_program(id, &bytes)?;
        assert!(
            demo.svm
                .get_account(&id)
                .is_some_and(|program| program.executable)
        );
        println!(
            "{}",
            json!({
                "stage": "load_program",
                "id": id.to_string(),
                "elf_sha256": hex(&Sha256::digest(&bytes)),
            })
        );
    }
    let payer = demo.payer.pubkey();
    let staging = demo.staging.pubkey();
    let recipient = Keypair::new().pubkey();
    let airdrop = demo
        .svm
        .airdrop(&payer, STARTING_LAMPORTS)
        .map_err(|error| format!("{error:?}"))?;
    println!(
        "{}",
        json!({"stage": "local_airdrop", "signature": airdrop.signature.to_string()})
    );
    assert_eq!(demo.balance(payer), STARTING_LAMPORTS);
    assert_eq!(demo.balance(recipient), 0);
    demo.svm.warp_to_slot(100);
    let slot = demo.svm.get_sysvar::<Clock>().slot;
    assert_eq!(slot, 100);
    let expiry = slot.checked_add(50).ok_or("expiry overflow")?;

    let key_dir = tempfile::tempdir()?;
    let key = key_dir.path().join("slh-test.pem");
    let public_key = read_hex::<32>(&client(script, "keygen", &key, &[])?, "public_key")?;
    assert_ne!(public_key, [0; 32]);
    let metadata = fs::symlink_metadata(&key)?;
    assert!(metadata.is_file());
    assert_eq!(metadata.permissions().mode() & 0o7777, 0o600);
    let (vault, bump) =
        Address::find_program_address(&[b"quantu-keep-v1", &DOMAIN, &public_key], &WALLET);
    let mut intent = Intent {
        vault,
        recipient,
        amount: AMOUNT,
        nonce: 0,
        expiry,
    };
    println!(
        "{}",
        json!({
            "stage": "local_context",
            "payer": payer.to_string(),
            "vault": vault.to_string(),
            "recipient": recipient.to_string(),
            "staging": staging.to_string(),
            "slot": slot,
            "expiry_slot": expiry,
        })
    );

    let vault_rent = demo.svm.minimum_balance_for_rent_exemption(STATE_BYTES);
    let vault_before = vault_rent + DEPOSIT;
    demo.initialize_vault("fund_initialize_vault", vault, &public_key, vault_before)?;
    demo.check_vault(&intent, &public_key, bump, vault_before, 0);
    assert_eq!(
        demo.balance(payer) + vault_before + demo.fees,
        STARTING_LAMPORTS
    );

    let staging_rent = demo.svm.minimum_balance_for_rent_exemption(SIGNATURE_BYTES);
    let signature = intent.sign(script, &key, &public_key)?;
    let (prefix, tail) = signature.split_at(2 * V1_CHUNK_BYTES);
    assert_eq!(tail.len(), 656);
    let close = demo.staging_close();
    demo.upload("stage_nominal", prefix, staging_rent, true)?;
    let withdrawal = intent.withdraw(staging);
    let nominal_blockhash = demo.svm.latest_blockhash();
    let payer_before_final = demo.balance(payer);
    let nominal = demo.send(
        "write_3_withdraw_close",
        &[
            write_chunk(staging, prefix.len(), tail)?,
            withdrawal.clone(),
            close.clone(),
        ],
        true,
        None,
    )?;
    assert!(
        nominal
            .logs
            .contains(&format!("Program {VERIFIER} invoke [2]"))
    );
    assert!(
        nominal
            .logs
            .contains(&format!("Program {VERIFIER} success"))
    );
    let vault_after = vault_before - AMOUNT;
    demo.check_vault(&intent, &public_key, bump, vault_after, 1);
    assert_eq!(demo.balance(recipient), AMOUNT);
    assert!(demo.svm.get_account(&staging).is_none());
    assert_eq!(
        demo.balance(payer) + 2 * FEE_PER_SIGNATURE,
        payer_before_final + staging_rent
    );
    assert_eq!(
        demo.balance(payer) + vault_after + AMOUNT + demo.fees,
        STARTING_LAMPORTS
    );
    println!(
        "{}",
        json!({
            "stage": "nominal_accepted",
            "vault_before": vault_before,
            "vault_after": vault_after,
            "vault_rent_minimum": vault_rent,
            "recipient_before": 0,
            "recipient_after": AMOUNT,
            "nonce": 1,
            "signature_path_transactions": 3,
            "chunk_bytes": [V1_CHUNK_BYTES, V1_CHUNK_BYTES, tail.len()],
            "max_wire_bytes": demo.max_wire_bytes,
            "rent_refunded": staging_rent,
        })
    );

    // Recreate the closed buffer with the original proof and a fresh blockhash.
    demo.svm.expire_blockhash();
    assert_ne!(demo.svm.latest_blockhash(), nominal_blockhash);
    assert_eq!(demo.svm.get_sysvar::<Clock>().slot, slot);
    demo.upload("stage_replay", &signature, staging_rent, true)?;
    let replay_stage = demo.svm.get_account(&staging);
    let replay = demo.send(
        "reject_replay",
        &[withdrawal],
        false,
        Some(InstructionError::InvalidAccountData),
    )?;
    assert_ne!(replay.signature, nominal.signature);
    assert!(
        replay
            .logs
            .contains(&format!("Program {WALLET} invoke [1]"))
    );
    assert!(
        !replay
            .logs
            .contains(&format!("Program {VERIFIER} invoke [2]"))
    );
    demo.check_vault(&intent, &public_key, bump, vault_after, 1);
    assert_eq!(demo.balance(recipient), AMOUNT);
    assert_eq!(demo.svm.get_account(&staging), replay_stage);

    intent.nonce = 1;
    let signature = intent.sign(script, &key, &public_key)?;
    demo.upload("stage_current_nonce", &signature, staging_rent, false)?;
    let current_stage = demo.svm.get_account(&staging);
    intent.amount += 1;
    let tamper = demo.send(
        "reject_changed_amount",
        &[intent.withdraw(staging)],
        false,
        Some(InstructionError::Custom(1)),
    )?;
    assert!(
        tamper
            .logs
            .contains(&format!("Program {VERIFIER} invoke [2]"))
    );
    assert!(
        tamper
            .logs
            .iter()
            .any(|log| log == &format!("Program {VERIFIER} failed: custom program error: 0x1"))
    );
    demo.check_vault(&intent, &public_key, bump, vault_after, 1);
    assert_eq!(demo.balance(recipient), AMOUNT);
    assert_eq!(demo.svm.get_account(&staging), current_stage);

    let payer_before = demo.balance(payer);
    demo.send("close_staging", &[close], true, None)?;
    assert!(demo.svm.get_account(&staging).is_none());
    let payer_after = demo.balance(payer);
    assert_eq!(
        payer_after + 2 * FEE_PER_SIGNATURE - payer_before,
        staging_rent
    );
    assert_eq!(
        payer_after + vault_after + AMOUNT + demo.fees,
        STARTING_LAMPORTS
    );
    println!(
        "{}",
        json!({
            "stage": "accepted",
            "vault_lamports": vault_after,
            "recipient_lamports": AMOUNT,
            "nonce": 1,
            "rent_refunded": staging_rent,
            "payer_before_refund": payer_before,
            "payer_after_refund": payer_after,
            "total_fees": demo.fees,
            "max_wire_bytes": demo.max_wire_bytes,
            "local_workflow_us": started.elapsed().as_micros(),
        })
    );
    plan::run(&mut demo, script, vault, false)?;
    plan::run(&mut demo, script, vault, true)
}
