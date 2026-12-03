use litesvm::LiteSVM;
use serde_json::{Value, json};
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::{
    env,
    error::Error,
    fs,
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
};

const PROGRAM: Address = Address::new_from_array([0x60; 32]);
const FIXTURE: Address = Address::new_from_array([0x51; 32]);
const PK_BYTES: usize = 32;
const SIG_BYTES: usize = 7_856;
const MAX_CONTEXT_BYTES: usize = 255;
const MAX_MESSAGE_BYTES: usize = 256;
const MAX_TRANSACTION_BYTES: usize = 1_232;
const DEFAULT_COMPUTE_LIMIT: u32 = 1_400_000;
const VERIFY_INDEX: u8 = 1; // The compute-budget instruction is first.

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn decode_hex(s: &str) -> Result<Vec<u8>> {
    if !s.is_ascii() || !s.len().is_multiple_of(2) {
        return Err("expected even-length ASCII hex".into());
    }
    (0..s.len())
        .step_by(2)
        .map(|i| {
            let pair = &s[i..i + 2];
            if !pair.bytes().all(|byte| byte.is_ascii_hexdigit()) {
                return Err("expected hexadecimal digits".into());
            }
            Ok(u8::from_str_radix(pair, 16)?)
        })
        .collect()
}

#[derive(Default)]
struct Counts {
    total: usize,
    passed: usize,
    units: Vec<u64>,
}

impl Counts {
    fn record(&mut self, result: &Value) {
        self.total += 1;
        if result["passed"] == true {
            self.passed += 1;
            self.units.push(result["cu"].as_u64().unwrap());
        }
    }

    fn summary(&mut self) -> Value {
        self.units.sort_unstable();
        let rank = |percent: usize| {
            let index = (self.units.len() * percent).div_ceil(100);
            index.checked_sub(1).map(|i| self.units[i])
        };
        json!({
            "count": self.total,
            "passed": self.passed,
            "failed": self.total - self.passed,
            "cu_min": self.units.first(),
            "cu_median": rank(50),
            "cu_p95": rank(95),
            "cu_max": self.units.last(),
        })
    }
}

struct Bench {
    svm: LiteSVM,
    payer: Keypair,
    compute_limit: u32,
    rent_lamports: u64,
    elf_bytes: usize,
}

impl Bench {
    fn run_case(
        &mut self,
        data: Vec<u8>,
        sig: Vec<u8>,
        expected_error: Option<InstructionError>,
    ) -> Result<Value> {
        let sig_bytes = sig.len();
        let expected_error =
            expected_error.map(|err| TransactionError::InstructionError(VERIFY_INDEX, err));
        let instructions = [
            ComputeBudgetInstruction::set_compute_unit_limit(self.compute_limit),
            Instruction::new_with_bytes(
                PROGRAM,
                &data,
                vec![AccountMeta::new_readonly(FIXTURE, false)],
            ),
        ];
        let message = Message::new_with_blockhash(
            &instructions,
            Some(&self.payer.pubkey()),
            &self.svm.latest_blockhash(),
        );
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(message), &[&self.payer])?;
        let tx_bytes = wincode::serialize(&tx)?.len();
        let mut result = json!({
            "sig_bytes": sig_bytes,
            "tx_bytes": tx_bytes,
            "signature_capacity_rent_lamports": self.rent_lamports,
            "elf_bytes": self.elf_bytes,
            "compute_limit": self.compute_limit,
            "expected_error": expected_error.as_ref().map(|err| format!("{err:?}")),
        });
        if tx_bytes > MAX_TRANSACTION_BYTES {
            result["passed"] = json!(false);
            result["status"] = json!("transport_failure");
            result["error"] = json!("transaction exceeds 1232 bytes");
            result["instruction_index"] = Value::Null;
            result["cu"] = Value::Null;
            result["logs"] = json!([]);
            return Ok(result);
        }

        self.svm.set_account(
            FIXTURE,
            Account {
                lamports: self.svm.minimum_balance_for_rent_exemption(sig_bytes),
                data: sig,
                owner: PROGRAM,
                executable: false,
                rent_epoch: 0,
            },
        )?;
        let (error, meta) = match self.svm.simulate_transaction(tx) {
            Ok(info) => (None, info.meta),
            Err(failure) => (Some(failure.err), failure.meta),
        };
        let index = match &error {
            Some(TransactionError::InstructionError(index, _)) => Some(*index),
            _ => None,
        };
        let status = match &error {
            None => "accepted",
            Some(TransactionError::InstructionError(
                _,
                InstructionError::ComputationalBudgetExceeded,
            )) => "compute_exceeded",
            Some(TransactionError::InstructionError(
                VERIFY_INDEX,
                InstructionError::ProgramFailedToComplete,
            )) if meta
                .logs
                .iter()
                .any(|log| log.contains("exceeded CUs meter at BPF instruction")) =>
            {
                "compute_exceeded"
            }
            Some(TransactionError::InstructionError(
                VERIFY_INDEX,
                InstructionError::Custom(1)
                | InstructionError::InvalidArgument
                | InstructionError::InvalidInstructionData
                | InstructionError::InvalidAccountData,
            )) => "rejected",
            Some(TransactionError::InstructionError(VERIFY_INDEX, _)) => "instruction_failure",
            Some(_) => "transport_failure",
        };

        result["passed"] = json!(error == expected_error);
        result["status"] = json!(status);
        result["error"] = json!(error.map(|err| format!("{err:?}")));
        result["instruction_index"] = json!(index);
        result["cu"] = json!(meta.compute_units_consumed);
        result["logs"] = json!(meta.logs);
        Ok(result)
    }
}

fn run() -> Result<bool> {
    let mut args = env::args_os().skip(1);
    let usage = "usage: pqs-bench ELF CORPUS.tsv [COMPUTE_LIMIT]";
    let elf_path = PathBuf::from(args.next().ok_or(usage)?);
    let corpus_path = PathBuf::from(args.next().ok_or(usage)?);
    let compute_limit = match args.next() {
        Some(limit) => limit.to_str().ok_or(usage)?.parse::<u32>()?,
        None => DEFAULT_COMPUTE_LIMIT,
    };
    if args.next().is_some() || !(1..=DEFAULT_COMPUTE_LIMIT).contains(&compute_limit) {
        return Err(usage.into());
    }
    let elf = fs::read(&elf_path).map_err(|err| format!("ELF {}: {err}", elf_path.display()))?;
    let corpus = fs::read_to_string(&corpus_path)
        .map_err(|err| format!("corpus {}: {err}", corpus_path.display()))?;

    let mut svm = LiteSVM::new().with_log_bytes_limit(None);
    svm.add_program(PROGRAM, &elf)
        .map_err(|err| format!("load ELF {}: {err}", elf_path.display()))?;
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000)
        .map_err(|err| format!("local airdrop: {}", err.err))?;
    let mut bench = Bench {
        rent_lamports: svm.minimum_balance_for_rent_exemption(SIG_BYTES),
        svm,
        payer,
        compute_limit,
        elf_bytes: elf.len(),
    };

    let mut output = io::stdout().lock();
    let mut openssl = [Counts::default(), Counts::default()];
    let mut acvp = [Counts::default(), Counts::default()];
    let mut all_invalid = Counts::default();
    let mut all_passed = true;
    let mut parser_fixture = None;
    for (offset, line) in corpus.lines().enumerate() {
        let line_number = offset + 1;
        let fields: Vec<_> = line.split('\t').collect();
        let (label, expected, pk, context, msg, sig) = match fields.as_slice() {
            &[label, expected, pk, msg, sig] => (label, expected, pk, "", msg, sig),
            &[label, expected, pk, context, msg, sig] => (label, expected, pk, context, msg, sig),
            _ => {
                return Err(
                    format!("corpus line {line_number}: expected five or six TSV fields").into(),
                );
            }
        };
        let (source, counts) = if label.starts_with("openssl-") {
            ("openssl", &mut openssl)
        } else if label.starts_with("acvp-") {
            ("acvp", &mut acvp)
        } else {
            return Err(format!("corpus line {line_number}: unknown case prefix").into());
        };
        let expected_valid = match expected {
            "valid" => true,
            "invalid" => false,
            _ => {
                return Err(format!("corpus line {line_number}: expected valid or invalid").into());
            }
        };
        let decode =
            |hex| decode_hex(hex).map_err(|err| format!("corpus line {line_number}: {err}"));
        let (pk, context, msg, sig) = (decode(pk)?, decode(context)?, decode(msg)?, decode(sig)?);
        if pk.len() != PK_BYTES || context.len() > MAX_CONTEXT_BYTES {
            return Err(
                format!("corpus line {line_number}: key or context cannot be encoded").into(),
            );
        }
        if expected_valid && (msg.len() > MAX_MESSAGE_BYTES || sig.len() != SIG_BYTES) {
            return Err(format!(
                "corpus line {line_number}: invalid ABI shape for a positive case"
            )
            .into());
        }
        let mut data = vec![5];
        data.extend_from_slice(&pk);
        data.push(context.len() as u8);
        data.extend_from_slice(&context);
        data.extend_from_slice(&msg);
        let expected_error = if expected_valid {
            None
        } else if msg.len() > MAX_MESSAGE_BYTES {
            Some(InstructionError::InvalidInstructionData)
        } else if sig.len() != SIG_BYTES {
            Some(InstructionError::InvalidAccountData)
        } else {
            Some(InstructionError::Custom(1))
        };
        let fixture_candidate =
            (expected_valid && parser_fixture.is_none()).then(|| (data.clone(), sig.clone()));
        let mut result = bench.run_case(data, sig, expected_error)?;
        result["kind"] = json!("case");
        result["line"] = json!(line_number);
        result["label"] = json!(label);
        result["source"] = json!(source);
        result["expected"] = json!(expected);
        result["context_bytes"] = json!(context.len());
        result["message_bytes"] = json!(msg.len());
        result["pk_bytes"] = json!(pk.len());
        writeln!(output, "{result}")?;

        let passed = result["passed"] == true;
        counts[usize::from(!expected_valid)].record(&result);
        if !expected_valid {
            all_invalid.record(&result);
        }
        if passed && fixture_candidate.is_some() {
            parser_fixture = fixture_candidate;
        }
        all_passed &= passed;
    }

    let parser_passed = if let Some((mut data, sig)) = parser_fixture {
        let mut wrong_opcode = data.clone();
        wrong_opcode[0] = 255;
        data.truncate(1 + PK_BYTES);
        let missing_len = data.clone();
        data.push(1);
        let mut passed = true;
        for (label, payload) in [
            ("wrong-discriminator", wrong_opcode),
            ("missing-context-length", missing_len),
            ("truncated-context", data),
        ] {
            let mut result = bench.run_case(
                payload,
                sig.clone(),
                Some(InstructionError::InvalidInstructionData),
            )?;
            result["kind"] = json!("parser_check");
            result["label"] = json!(label);
            writeln!(output, "{result}")?;
            passed &= result["passed"] == true;
        }
        passed
    } else {
        writeln!(
            output,
            "{}",
            json!({
                "kind": "parser_check",
                "label": "wrong-discriminator",
                "passed": false,
                "error": "no successful positive case for the parser fixture",
            })
        )?;
        false
    };
    all_passed &= parser_passed;

    let [openssl_valid, openssl_invalid] = &mut openssl;
    let [acvp_valid, acvp_invalid] = &mut acvp;
    let summary = json!({
        "kind": "summary",
        "passed": all_passed,
        "cases": openssl_valid.total + openssl_invalid.total + acvp_valid.total + acvp_invalid.total,
        "valid": openssl_valid.total + acvp_valid.total,
        "invalid": all_invalid.summary(),
        "openssl_valid": openssl_valid.summary(),
        "openssl_invalid": openssl_invalid.summary(),
        "acvp_valid": acvp_valid.summary(),
        "acvp_invalid": acvp_invalid.summary(),
        "parser_passed": parser_passed,
        "signature_capacity_bytes": SIG_BYTES,
        "signature_capacity_rent_lamports": bench.rent_lamports,
        "elf_bytes": bench.elf_bytes,
        "compute_limit": compute_limit,
    });
    writeln!(output, "{summary}")?;
    output.flush()?;
    Ok(all_passed)
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(err) => {
            eprintln!("pqs-bench: {err}");
            ExitCode::FAILURE
        }
    }
}
