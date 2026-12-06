use basalt_core::{self as logic, PLAN_VAULT_LEN, VAULT_LEN};

use litesvm::{LiteSVM, types::TransactionMetadata};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use solana_address::{Address, address};

use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError::{self, *};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage, v1};
use solana_signer::Signer;
use solana_system_interface::{instruction::transfer, program as system};
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::{env, error::Error, fmt::Debug, fs, path::Path, time::Instant};

mod cov;
mod exec;
mod plan;
mod receipts;
mod sol;
mod wallet;
use basalt_slh::receipt::RECEIPT_LEN;
use wallet::{Receipt, SlhKey, Wallet};

const BASALT: Address = Address::new_from_array([0x60; 32]);
const MEMO: Address = address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
const PROBE: Address = Address::new_from_array([0x70; 32]);
const DOMAIN: [u8; 32] = [0x42; 32];
const EMPTY: [u8; 32] = [0; 32];
const SLOT: u64 = 100;
const EXPIRY: u64 = 150;
const STARTING_LAMPORTS: u64 = 100_000_000_000;
const DEPOSIT: u64 = 10_000_000;
const AMOUNT: u64 = 2_000_000;
const FEE_PER_SIGNATURE: u64 = 5_000;
const MPL_CORE_SHA256: &str = "51d41542456639a01820c747e72b9d3b4ca258930a5bbb7e78db0cda133dc209";
const USAGE: &str = "Usage: basalt-demo BASALT.so [mpl_core.so [probe.so]]\n\
     Set PQS_OPENSSL to an OpenSSL with SLH-DSA support.\n\
     Set BASALT_RELEASE=1 to fail on a missing or different Core fixture and on any skipped case.";

type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[track_caller]
fn equal<T: Debug + PartialEq>(actual: T, expected: T) -> Result<()> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("{} expected {expected:?}, got {actual:?}", std::panic::Location::caller()).into())
    }
}

fn hash(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn rw(address: Address) -> AccountMeta {
    AccountMeta::new(address, false)
}

fn ro(address: Address) -> AccountMeta {
    AccountMeta::new_readonly(address, false)
}

fn ix(opcode: u8, fields: &[&[u8]], accounts: Vec<AccountMeta>) -> Instruction {
    let mut data = vec![opcode];
    for field in fields {
        data.extend_from_slice(field);
    }
    Instruction {
        program_id: BASALT,
        accounts,
        data,
    }
}

struct Tx<'a> {
    instructions: &'a [Instruction],
    signers: &'a [&'a Keypair],
    legacy: bool,
}

impl<'a> Tx<'a> {
    fn v1(instructions: &'a [Instruction]) -> Self {
        Self {
            instructions,
            signers: &[],
            legacy: false,
        }
    }

    fn legacy(instructions: &'a [Instruction]) -> Self {
        Self {
            legacy: true,
            ..Self::v1(instructions)
        }
    }

    fn cosigned(mut self, signers: &'a [&'a Keypair]) -> Self {
        self.signers = signers;
        self
    }
}

struct Demo {
    svm: LiteSVM,
    payer: Keypair,
    elf_sha256: String,
    passed: usize,
    failed: usize,
    skipped: usize,
    transactions: usize,
    max_wire_bytes: usize,
    fees: u64,
    compute_units: u64,
    history: Vec<(String, Value)>,
    measurements: Vec<Value>,
}

fn units(logs: &[String]) -> Vec<u64> {
    let prefix = format!("Program {BASALT} consumed ");
    logs.iter()
        .filter_map(|line| line.strip_prefix(&prefix)?.split(' ').next()?.parse().ok())
        .collect()
}

struct Outcome {
    metadata: TransactionMetadata,
    error: Option<TransactionError>,
    signatures: Vec<String>,
    format: &'static str,
    wire_bytes: usize,
    local_us: u128,
}

impl Demo {
    fn build(&self, tx: &Tx<'_>) -> Result<(VersionedTransaction, &'static str, usize, usize)> {
        let blockhash = self.svm.latest_blockhash();
        let payer = self.payer.pubkey();
        let (message, format, max_wire) = if tx.legacy {
            (
                VersionedMessage::Legacy(Message::new_with_blockhash(
                    tx.instructions,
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
                    tx.instructions,
                    blockhash,
                    config,
                )?),
                "v1",
                4096,
            )
        };
        let signers: Vec<_> = std::iter::once(&self.payer)
            .chain(tx.signers.iter().copied())
            .collect();
        let tx = VersionedTransaction::try_new(message, &signers)?;
        let wire_bytes = wincode::serialize(&tx)?.len();
        Ok((tx, format, wire_bytes, max_wire))
    }

    fn fits(&self, tx: &Tx<'_>) -> Result<bool> {
        let (_, _, bytes, max) = self.build(tx)?;
        Ok(bytes <= max)
    }

    fn submit(&mut self, tx: Tx<'_>) -> Result<Outcome> {
        let started = Instant::now();
        self.svm.expire_blockhash();
        let signers = 1 + tx.signers.len();
        let (tx, format, wire_bytes, max_wire) = self.build(&tx)?;
        if wire_bytes > max_wire {
            return Err(format!("{format} transaction has {wire_bytes} bytes, limit {max_wire}").into());
        }
        let wire = wincode::serialize(&tx)?;
        let tx: VersionedTransaction = wincode::deserialize(&wire)?;
        let signatures: Vec<_> = tx.signatures.iter().map(ToString::to_string).collect();
        equal(signatures.len(), signers)?;
        let (error, metadata) = match self.svm.send_transaction(tx) {
            Ok(meta) => (None, meta),
            Err(failure) => (Some(failure.err), failure.meta),
        };
        self.transactions += 1;
        self.max_wire_bytes = self.max_wire_bytes.max(wire_bytes);
        self.fees += metadata.fee;
        self.compute_units += metadata.compute_units_consumed;
        Ok(Outcome {
            metadata,
            error,
            signatures,
            format,
            wire_bytes,
            local_us: started.elapsed().as_micros(),
        })
    }

    fn record(
        &mut self,
        label: &str,
        receipt: &Outcome,
        expected: Option<TransactionError>,
        check: Result<Value>,
    ) -> Result<()> {
        let meta = &receipt.metadata;
        let verdict = check.and_then(|details| {
            equal(receipt.error.as_ref(), expected.as_ref())?;
            equal(meta.signature.to_string(), receipt.signatures[0].clone())?;
            equal(meta.fee, FEE_PER_SIGNATURE * receipt.signatures.len() as u64)?;
            Ok(details)
        });
        let units = units(&meta.logs);
        self.history.push((label.into(), json!({"wire_bytes": receipt.wire_bytes, "compute_units": meta.compute_units_consumed, "basalt_units": units, "fee_lamports": meta.fee})));
        let status = if verdict.is_ok() {
            self.passed += 1;
            "PASS"
        } else {
            self.failed += 1;
            "FAIL"
        };
        println!(
            "{}",
            json!({
                "stage": label,
                "status": status,
                "elf_sha256": self.elf_sha256,
                "format": receipt.format,
                "signatures": receipt.signatures,
                "wire_bytes": receipt.wire_bytes,
                "compute_units": meta.compute_units_consumed,
                "basalt_units": units,
                "fee_lamports": meta.fee,
                "local_us": receipt.local_us,
                "expected_error": expected.map(|error| format!("{error:?}")),
                "error": receipt.error.as_ref().map(|error| format!("{error:?}")),
                "logs": meta.logs,
                "details": verdict.as_ref().ok(),
                "failure": verdict.as_ref().err().map(ToString::to_string),
            })
        );
        verdict.map(|_| ())
    }

    fn accept(
        &mut self,
        label: &str,
        tx: Tx<'_>,
        check: impl FnOnce(&Self, &TransactionMetadata) -> Result<Value>,
    ) -> Result<()> {
        let receipt = self.submit(tx)?;
        let result = if receipt.error.is_none() {
            check(self, &receipt.metadata)
        } else {
            Ok(Value::Null)
        };
        self.record(label, &receipt, None, result)
    }

    fn send(&mut self, label: &str, instructions: &[Instruction]) -> Result<()> {
        self.accept(label, Tx::v1(instructions), |_, _| Ok(Value::Null))
    }

    fn reject(
        &mut self,
        label: &str,
        tx: Tx<'_>,
        error: InstructionError,
        tracked: &[Address],
    ) -> Result<()> {
        self.reject_at(label, tx, 0, error, tracked)
    }

    fn reject_at(
        &mut self,
        label: &str,
        tx: Tx<'_>,
        index: u8,
        error: InstructionError,
        tracked: &[Address],
    ) -> Result<()> {
        let payer = self.payer.pubkey();
        let mut addresses = tracked.to_vec();
        addresses.push(payer);
        addresses.extend(
            tx.instructions
                .iter()
                .flat_map(|ix| ix.accounts.iter().map(|meta| meta.pubkey)),
        );
        addresses.sort_unstable();
        addresses.dedup();
        let mut before: Vec<_> = addresses.iter().map(|id| self.svm.get_account(id)).collect();
        let receipt = self.submit(tx)?;
        for (id, account) in addresses.iter().zip(&mut before) {
            if *id == payer && let Some(account) = account {
                account.lamports -= receipt.metadata.fee;
            }
        }
        let unchanged = addresses
            .iter()
            .zip(before)
            .all(|(id, account)| self.svm.get_account(id) == account);
        let result = if unchanged {
            Ok(json!({"unchanged_accounts": addresses.len()}))
        } else {
            Err("account state changed despite expected rejection".into())
        };
        let verdict = self.record(
            label,
            &receipt,
            Some(TransactionError::InstructionError(index, error)),
            result,
        );
        if unchanged { Ok(()) } else { verdict }
    }

    fn reject_ix(
        &mut self,
        label: &str,
        instruction: Instruction,
        error: InstructionError,
        tracked: &[Address],
    ) -> Result<()> {
        self.reject(label, Tx::v1(&[instruction]), error, tracked)
    }

    fn stat(&self, label: &str) -> Value {
        self.history.iter().rev().find(|(l, _)| l == label).map(|(_, v)| v.clone()).unwrap_or(Value::Null)
    }

    fn balance(&self, address: Address) -> u64 {
        self.svm.get_balance(&address).unwrap_or_default()
    }

    fn rent(&self, len: usize) -> u64 {
        self.svm.minimum_balance_for_rent_exemption(len)
    }

    fn fund_vault(&mut self, stage: &str, vault: Wallet, lamports: u64) -> Result<()> {
        self.accept(
            stage,
            Tx::v1(&[transfer(&self.payer.pubkey(), &vault.address, lamports)]),
            |demo, _| {
                let account = demo.svm.get_account(&vault.address).ok_or("prefund absent")?;
                equal(account.owner, system::ID)?;
                equal(account.data.len(), 0)?;
                equal(account.lamports, lamports)?;
                Ok(json!({"prefunded_lamports": lamports}))
            },
        )
    }

    fn initialize(&mut self, stage: &str, vault: Wallet, before: u64) -> Result<()> {
        let top_up = self.rent(VAULT_LEN).saturating_sub(before);
        let payer = self.payer.pubkey();
        let payer_before = self.balance(payer);
        self.accept(
            stage,
            Tx::v1(&[vault.initialize(payer)]),
            |demo, meta| {
                vault.check(demo, before + top_up, 0, None)?;
                equal(demo.balance(payer) + meta.fee + top_up, payer_before)?;
                Ok(json!({"vault_rent_deposited_lamports": top_up}))
            },
        )
    }

    fn group(&mut self, label: &str, run: impl FnOnce(&mut Demo) -> Result<()>) {
        let failed = self.failed;
        if let Err(error) = run(self) {
            eprintln!("{label}: {error}");
            if self.failed == failed {
                self.failed += 1;
                self.report_without_tx(label, "FAIL", &error.to_string());
            }
        }
    }

    fn report_without_tx(&self, label: &str, status: &str, reason: &str) {
        println!(
            "{}",
            json!({
                "stage": label, "status": status, "elf_sha256": self.elf_sha256,
                "compute_units": 0, "wire_bytes": 0, "reason": reason,
            })
        );
    }

    fn note(&mut self, label: &str, ok: bool, reason: &str) {
        if ok { self.passed += 1 } else { self.failed += 1 }
        self.report_without_tx(label, if ok { "PASS" } else { "FAIL" }, reason);
    }

    fn skip(&mut self, label: &str, reason: &str) {
        self.skipped += 1;
        eprintln!("{label} SKIPPED: {reason}");
        self.report_without_tx(label, "SKIPPED", reason);
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let wallet_elf = match args.as_slice() {
        [wallet_elf] | [wallet_elf, _] | [wallet_elf, _, _] => Path::new(wallet_elf),
        _ => return Err(USAGE.into()),
    };
    let release = env::var_os("BASALT_RELEASE").is_some_and(|v| v == "1");
    let core = match args.get(1).map(Path::new).filter(|p| p.exists()) {
        Some(path) => Some(fs::read(path)?),
        None if release => return Err("release: Metaplex Core fixture missing".into()),
        None => None,
    };
    if let (true, Some(core)) = (release, &core) {
        equal(hex(&hash(core)).as_str(), MPL_CORE_SHA256).map_err(|e| format!("release: Metaplex Core fixture: {e}"))?;
    }
    let started = Instant::now();
    let elf = fs::read(wallet_elf)?;
    let mut demo = Demo {
        svm: LiteSVM::new()
            .with_sigverify(true)
            .with_blockhash_check(true)
            .with_log_bytes_limit(None),
        payer: Keypair::new(),
        elf_sha256: hex(&hash(&elf)),
        passed: 0,
        failed: 0,
        skipped: 0,
        transactions: 0,
        max_wire_bytes: 0,
        fees: 0,
        compute_units: 0,
        history: Vec::new(),
        measurements: Vec::new(),
    };
    demo.svm.add_program(BASALT, &elf)?;
    let probe = args.get(2).and_then(|path| fs::read(path).ok());
    if let Some(probe) = &probe {
        demo.svm.add_program(PROBE, probe)?;
    }
    equal(demo.svm.get_account(&BASALT).is_some_and(|p| p.executable), true)?;
    println!(
        "{}",
        json!({
            "stage": "load_program", "id": BASALT.to_string(), "elf_sha256": demo.elf_sha256,
        })
    );
    let payer = demo.payer.pubkey();
    demo.svm.airdrop(&payer, STARTING_LAMPORTS).map_err(|error| format!("{error:?}"))?;
    demo.svm.warp_to_slot(SLOT);
    let scratch = tempfile::tempdir_in(wallet_elf.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")))?;
    let key = SlhKey::generate(scratch.path())?;
    let other_key = SlhKey::generate(scratch.path())?;
    if let Some(core) = &core {
        demo.svm.add_program(exec::CORE, core)?;
    }
    sol::run(&mut demo, &key, &other_key);
    receipts::run(&mut demo, &key, probe.is_some());
    plan::run(&mut demo, &key);
    exec::run(&mut demo, &key, &other_key, core.is_some(), probe.is_some());
    cov::run(&mut demo, &key, probe.is_some());
    sol::measurements(&mut demo);
    if let Some(path) = env::var_os("BASALT_MEASUREMENTS") {
        use std::io::Write;
        let mut file = fs::OpenOptions::new().create(true).append(true).open(path)?;
        for row in &demo.measurements {
            writeln!(file, "{row}")?;
        }
    }
    let outcome = if demo.failed != 0 {
        Err(format!("{} failed cases", demo.failed))
    } else if release && demo.skipped != 0 {
        Err(format!("release: {} skipped cases", demo.skipped))
    } else {
        Ok(())
    };
    println!(
        "{}",
        json!({
            "stage": "suite_result", "status": if outcome.is_ok() { "PASS" } else { "FAIL" },
            "elf_sha256": demo.elf_sha256, "passed": demo.passed, "failed": demo.failed,
            "skipped": demo.skipped, "transactions": demo.transactions,
            "max_wire_bytes": demo.max_wire_bytes, "fee_lamports": demo.fees,
            "compute_units": demo.compute_units, "receipt_rent_lamports": demo.rent(basalt_slh::receipt::RECEIPT_LEN),
            "vault_rent_lamports": demo.rent(VAULT_LEN), "plan_vault_rent_lamports": demo.rent(PLAN_VAULT_LEN),
            "local_workflow_us": started.elapsed().as_micros(),
        })
    );
    if outcome.is_ok() && demo.skipped != 0 {
        eprintln!("{} cases skipped; BASALT_RELEASE=1 makes them fail", demo.skipped);
    }
    Ok(outcome?)
}
