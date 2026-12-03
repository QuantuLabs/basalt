use litesvm::{
    types::{TransactionMetadata, TransactionResult},
    LiteSVM,
};
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::{
    v1::{Message, TransactionConfig, MAX_TRANSACTION_SIZE},
    VersionedMessage,
};
use solana_signer::Signer;
use solana_system_interface::instruction::create_account_with_seed;
use solana_transaction::versioned::VersionedTransaction;
use solana_transaction_error::TransactionError;
use std::{env, fs, path::Path, process::Command};

const BASALT: Address = Address::new_from_array([0x60; 32]);
const SESSION: Address = Address::new_from_array([0x61; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const CONTEXT: &str = "Example/session/1";
const RECEIPT_LEN: usize = 93;
const HEAD_LEN: usize = 2_928;
const LAYER_LEN: usize = 704;
const SIGNATURE_LEN: usize = HEAD_LEN + 7 * LAYER_LEN;
const SLOT: u64 = 100;

fn openssl(binary: &Path, args: &[&str]) {
    let output = Command::new(binary).args(args).output().unwrap();
    assert!(
        output.status.success(),
        "openssl failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn sign(binary: &Path, dir: &Path, digest: &[u8; 32], context: &str) -> [u8; SIGNATURE_LEN] {
    let key = dir.join("key.pem");
    let message = dir.join("message");
    let signature = dir.join("signature");
    fs::write(&message, digest).unwrap();
    let mut args = vec![
        "pkeyutl",
        "-sign",
        "-rawin",
        "-inkey",
        key.to_str().unwrap(),
        "-in",
        message.to_str().unwrap(),
        "-out",
        signature.to_str().unwrap(),
    ];
    let option = format!("context-string:{context}");
    if !context.is_empty() {
        args.extend(["-pkeyopt", &option]);
    }
    openssl(binary, &args);
    fs::read(signature).unwrap().try_into().unwrap()
}

#[derive(Clone, Copy)]
struct Open {
    owner: [u8; 32],
    key: Address,
    expiry: u64,
    nonce: u64,
}

impl Open {
    fn pda(self) -> (Address, u8) {
        Address::find_program_address(&[b"session", &self.owner, self.key.as_ref()], &SESSION)
    }

    fn digest(self) -> [u8; 32] {
        let mut hash = Sha256::new();
        hash.update(CONTEXT);
        hash.update([0x42; 32]);
        hash.update(SESSION.as_ref());
        hash.update(self.pda().0.as_ref());
        hash.update(self.owner);
        hash.update(self.key.as_ref());
        hash.update(self.expiry.to_le_bytes());
        hash.update(self.nonce.to_le_bytes());
        hash.finalize().into()
    }

    fn instruction(self, payer: Address, receipt: Address) -> Instruction {
        let mut data = vec![0];
        data.extend(self.owner);
        data.extend(self.key.as_ref());
        data.extend(self.expiry.to_le_bytes());
        data.extend(self.nonce.to_le_bytes());
        Instruction {
            program_id: SESSION,
            accounts: vec![
                AccountMeta::new(self.pda().0, false),
                AccountMeta::new(payer, true),
                AccountMeta::new_readonly(receipt, false),
                AccountMeta::new_readonly(SYSTEM, false),
            ],
            data,
        }
    }
}

struct Receipt {
    sponsor: Address,
    address: Address,
    seed: &'static str,
}

impl Receipt {
    fn new(sponsor: Address, seed: &'static str) -> Self {
        assert!(seed.is_ascii() && seed.len() == 16);
        Self {
            sponsor,
            address: Address::create_with_seed(&sponsor, seed, &BASALT).unwrap(),
            seed,
        }
    }

    fn create(&self, lamports: u64) -> Instruction {
        create_account_with_seed(
            &self.sponsor,
            &self.address,
            &self.sponsor,
            self.seed,
            lamports,
            RECEIPT_LEN as u64,
            &BASALT,
        )
    }

    fn instruction(&self, opcode: u8, fields: &[&[u8]]) -> Instruction {
        let mut data = vec![opcode];
        data.extend(self.seed.as_bytes());
        for field in fields {
            data.extend_from_slice(field);
        }
        let sponsor = if opcode == 7 {
            AccountMeta::new(self.sponsor, true)
        } else {
            AccountMeta::new_readonly(self.sponsor, true)
        };
        Instruction {
            program_id: BASALT,
            accounts: vec![sponsor, AccountMeta::new(self.address, false)],
            data,
        }
    }

    fn verification(
        &self,
        request: Open,
        context: &str,
        signature: &[u8; SIGNATURE_LEN],
    ) -> [Instruction; 3] {
        let (head, layers) = signature.split_at(HEAD_LEN);
        let (first, last) = layers.split_at(5 * LAYER_LEN);
        [
            self.instruction(
                5,
                &[
                    &request.owner,
                    head,
                    &[u8::try_from(context.len()).unwrap()],
                    context.as_bytes(),
                    &request.digest(),
                ],
            ),
            self.instruction(6, &[first]),
            self.instruction(6, &[last]),
        ]
    }

    fn check(&self, svm: &LiteSVM, stage: u8, request: Open, context: &str) {
        let account = svm.get_account(&self.address).unwrap();
        assert_eq!(account.owner, BASALT);
        assert_eq!(account.data.len(), RECEIPT_LEN);
        assert_eq!(account.data[0], stage);
        assert_eq!(account.data[1..33], request.owner);
        let mut hash = Sha256::new();
        hash.update([0, u8::try_from(context.len()).unwrap()]);
        hash.update(context);
        hash.update(request.digest());
        let binding: [u8; 32] = hash.finalize().into();
        assert_eq!(account.data[33..65], binding);
        if stage == 8 {
            assert_eq!(account.data[65..81], request.owner[16..32]);
        }
    }
}

fn send(
    svm: &mut LiteSVM,
    payer: &Keypair,
    instructions: &[Instruction],
    label: &str,
) -> TransactionResult {
    svm.expire_blockhash();
    let config = TransactionConfig::empty()
        .with_compute_unit_limit(1_400_000)
        .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
    let message = Message::try_compile_with_config(
        &payer.pubkey(),
        instructions,
        svm.latest_blockhash(),
        config,
    )
    .unwrap();
    let tx = VersionedTransaction::try_new(VersionedMessage::V1(message), &[payer]).unwrap();
    assert_eq!(tx.signatures.len(), 1);
    let wire = wincode::serialize(&tx).unwrap();
    assert!(
        wire.len() <= MAX_TRANSACTION_SIZE,
        "{label}: {} wire bytes",
        wire.len()
    );
    let decoded: VersionedTransaction = wincode::deserialize(&wire).unwrap();
    assert_eq!(decoded, tx);
    let result = svm.send_transaction(decoded);
    if let Ok(meta) = &result {
        println!(
            "{label}: wire_bytes={} total_cu={} fee={} signer={} signature={}",
            wire.len(),
            meta.compute_units_consumed,
            meta.fee,
            payer.pubkey(),
            meta.signature,
        );
    }
    result
}

fn session_cu(meta: &TransactionMetadata) -> u64 {
    let prefix = format!("Program {SESSION} consumed ");
    meta.logs
        .iter()
        .find_map(|line| line.strip_prefix(&prefix))
        .and_then(|line| line.split_whitespace().next())
        .and_then(|units| units.parse().ok())
        .expect("missing session program compute log")
}

fn refused(
    svm: &mut LiteSVM,
    payer: &Keypair,
    ix: Instruction,
    error: InstructionError,
    label: &str,
) {
    let session = ix.accounts[0].pubkey;
    let before = svm.get_account(&session);
    let failure = send(svm, payer, &[ix], label).unwrap_err();
    assert_eq!(
        failure.err,
        TransactionError::InstructionError(0, error),
        "{label}: {:?}",
        failure.meta.logs,
    );
    assert_eq!(
        svm.get_account(&session),
        before,
        "{label}: session changed"
    );
    println!("{label}: refused ({:?})", failure.err);
}

fn act(session: Address, key: Address, signer: bool) -> Instruction {
    Instruction {
        program_id: SESSION,
        accounts: vec![
            AccountMeta::new(session, false),
            AccountMeta::new_readonly(key, signer),
        ],
        data: vec![1],
    }
}

#[test]
fn session_authorization_and_refusals() {
    let out =
        env::var_os("SBF_OUT_DIR").expect("SBF_OUT_DIR must contain basalt.so and session.so");
    let out = Path::new(&out);
    let binary = env::var_os("PQS_OPENSSL").expect("PQS_OPENSSL must name a SLH-capable OpenSSL");
    let binary = Path::new(&binary);
    let scratch = tempfile::Builder::new()
        .prefix("session-test-")
        .tempdir_in(out)
        .unwrap();
    let key_path = scratch.path().join("key.pem");
    let public_path = scratch.path().join("public.der");
    openssl(
        binary,
        &[
            "genpkey",
            "-algorithm",
            "SLH-DSA-SHA2-128s",
            "-out",
            key_path.to_str().unwrap(),
        ],
    );
    openssl(
        binary,
        &[
            "pkey",
            "-in",
            key_path.to_str().unwrap(),
            "-pubout",
            "-outform",
            "DER",
            "-out",
            public_path.to_str().unwrap(),
        ],
    );
    let der = fs::read(public_path).unwrap();
    assert_eq!(der.len(), 50);
    assert_eq!(&der[15..18], &[3, 33, 0]);
    let owner = der[18..].try_into().unwrap();

    let payer = Keypair::new();
    let session_key = Keypair::new();
    let other_key = Keypair::new();
    let sponsor = payer.pubkey();
    let mut svm = LiteSVM::new().with_log_bytes_limit(None);
    svm.add_program_from_file(BASALT, out.join("basalt.so"))
        .unwrap();
    svm.add_program_from_file(SESSION, out.join("session.so"))
        .unwrap();
    for key in [&payer, &session_key, &other_key] {
        svm.airdrop(&key.pubkey(), 1_000_000_000).unwrap();
    }
    svm.warp_to_slot(SLOT);
    let request = Open {
        owner,
        key: session_key.pubkey(),
        expiry: SLOT,
        nonce: 0,
    };
    let (session, bump) = request.pda();
    let signature = sign(binary, scratch.path(), &request.digest(), CONTEXT);
    let receipt = Receipt::new(sponsor, "session-test-001");
    let [begin, first, last] = receipt.verification(request, CONTEXT, &signature);
    let receipt_rent = svm.minimum_balance_for_rent_exemption(RECEIPT_LEN);
    let session_rent = svm.minimum_balance_for_rent_exemption(89);

    let before = svm.get_balance(&sponsor).unwrap();
    let tx1 = send(
        &mut svm,
        &payer,
        &[receipt.create(receipt_rent), begin],
        "tx1 create + begin",
    )
    .unwrap();
    let after_tx1 = svm.get_balance(&sponsor).unwrap();
    assert_eq!(before - after_tx1, receipt_rent + tx1.fee);
    assert_eq!(svm.get_balance(&receipt.address), Some(receipt_rent));
    receipt.check(&svm, 1, request, CONTEXT);

    let tx2 = send(&mut svm, &payer, &[first], "tx2 advance (5 layers)").unwrap();
    let after_tx2 = svm.get_balance(&sponsor).unwrap();
    assert_eq!(after_tx1 - after_tx2, tx2.fee);
    assert_eq!(svm.get_balance(&receipt.address), Some(receipt_rent));
    receipt.check(&svm, 6, request, CONTEXT);

    let tx3 = send(
        &mut svm,
        &payer,
        &[
            last,
            request.instruction(sponsor, receipt.address),
            receipt.instruction(7, &[]),
        ],
        "tx3 advance (2 layers) + open + close",
    )
    .unwrap();
    let after_tx3 = svm.get_balance(&sponsor).unwrap();
    assert_eq!(after_tx2 + receipt_rent - after_tx3, tx3.fee + session_rent);
    assert!(svm.get_account(&receipt.address).is_none());
    let state = svm.get_account(&session).unwrap();
    let mut expected = owner.to_vec();
    expected.extend(request.key.as_ref());
    expected.extend(request.expiry.to_le_bytes());
    expected.extend(1u64.to_le_bytes());
    expected.extend(0u64.to_le_bytes());
    expected.push(bump);
    assert_eq!(state.owner, SESSION);
    assert_eq!(state.data, expected);
    assert_eq!(state.lamports, session_rent);
    println!(
        "open: instruction_cu={} receipt_rent_held={} receipt_rent_returned={} rent_rate={} session_rent={} total_fees={}",
        session_cu(&tx3), receipt_rent, receipt_rent, receipt_rent / (128 + RECEIPT_LEN as u64),
        session_rent, tx1.fee + tx2.fee + tx3.fee,
    );

    let before_act = svm.get_balance(&request.key).unwrap();
    let action = act(session, request.key, true);
    let meta = send(&mut svm, &session_key, &[action.clone()], "act").unwrap();
    assert_eq!(
        before_act - svm.get_balance(&request.key).unwrap(),
        meta.fee
    );
    expected[80..88].copy_from_slice(&1u64.to_le_bytes());
    assert_eq!(svm.get_account(&session).unwrap().data, expected);
    println!("act: instruction_cu={}", session_cu(&meta));
    refused(
        &mut svm,
        &other_key,
        act(session, other_key.pubkey(), true),
        InstructionError::MissingRequiredSignature,
        "other act signer",
    );
    refused(
        &mut svm,
        &payer,
        act(session, request.key, false),
        InstructionError::MissingRequiredSignature,
        "unsigned session key",
    );

    // A verified receipt at a different address still carries the consumed nonce.
    let receipt = Receipt::new(sponsor, "session-test-002");
    let [begin, first, last] = receipt.verification(request, CONTEXT, &signature);
    send(
        &mut svm,
        &payer,
        &[receipt.create(receipt_rent), begin],
        "create replay fixture",
    )
    .unwrap();
    send(
        &mut svm,
        &payer,
        &[first],
        "replay fixture advance (5 layers)",
    )
    .unwrap();
    send(
        &mut svm,
        &payer,
        &[last],
        "replay fixture advance (2 layers)",
    )
    .unwrap();
    receipt.check(&svm, 8, request, CONTEXT);
    refused(
        &mut svm,
        &payer,
        request.instruction(sponsor, receipt.address),
        InstructionError::InvalidAccountData,
        "replayed open nonce",
    );
    let other_session = Open {
        key: other_key.pubkey(),
        ..request
    };
    refused(
        &mut svm,
        &payer,
        other_session.instruction(sponsor, receipt.address),
        InstructionError::Custom(1),
        "different session key and PDA",
    );

    // Use the unconsumed nonce to exercise the receipt checks on the live session.
    let renewal = Open {
        expiry: SLOT + 1,
        nonce: 1,
        ..request
    };
    let renewal_ix = renewal.instruction(sponsor, receipt.address);
    for context in ["Basalt/wallet/2", "", CONTEXT] {
        let signature = sign(binary, scratch.path(), &renewal.digest(), context);
        let [begin, first, last] = receipt.verification(renewal, context, &signature);
        send(&mut svm, &payer, &[begin], "renewal fixture begin").unwrap();
        if context == CONTEXT {
            receipt.check(&svm, 1, renewal, CONTEXT);
            refused(
                &mut svm,
                &payer,
                renewal_ix.clone(),
                InstructionError::Custom(1),
                "unfinished receipt",
            );
        }
        send(
            &mut svm,
            &payer,
            &[first],
            "renewal fixture advance (5 layers)",
        )
        .unwrap();
        send(
            &mut svm,
            &payer,
            &[last],
            "renewal fixture advance (2 layers)",
        )
        .unwrap();
        receipt.check(&svm, 8, renewal, context);
        if context != CONTEXT {
            let label = if context.is_empty() {
                "empty context"
            } else {
                "wallet context"
            };
            refused(
                &mut svm,
                &payer,
                renewal_ix.clone(),
                InstructionError::Custom(1),
                label,
            );
        }
    }
    let different_expiry = Open {
        expiry: renewal.expiry + 1,
        ..renewal
    };
    refused(
        &mut svm,
        &payer,
        different_expiry.instruction(sponsor, receipt.address),
        InstructionError::Custom(1),
        "different expiry",
    );

    let other_receipt = Address::new_from_array([0x62; 32]);
    let mut foreign = svm.get_account(&receipt.address).unwrap();
    foreign.owner = SESSION;
    svm.set_account(other_receipt, foreign).unwrap();
    refused(
        &mut svm,
        &payer,
        renewal.instruction(sponsor, other_receipt),
        InstructionError::Custom(1),
        "identical receipt bytes with another owner",
    );

    svm.warp_to_slot(renewal.expiry + 1);
    refused(
        &mut svm,
        &payer,
        renewal_ix,
        InstructionError::InvalidArgument,
        "expired open",
    );
    refused(
        &mut svm,
        &session_key,
        action,
        InstructionError::InvalidArgument,
        "expired act",
    );
}
