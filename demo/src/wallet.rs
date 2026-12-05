use super::*;

use solana_system_interface::instruction::create_account_with_seed;
use std::{os::unix::fs::PermissionsExt, process::Command};
use tempfile::NamedTempFile;

pub const HEAD: usize = basalt_slh::HEAD_LEN;
pub const LAYER: usize = basalt_slh::LAYER_LEN;
const SLH_PUBLIC_KEY_DER_PREFIX: &[u8] = b"\x30\x30\x30\x0b\x06\x09\x60\x86\x48\x01\x65\x03\x04\x03\x14\x03\x21\x00";

pub(super) struct SlhKey {
    private: NamedTempFile,
    pub public: [u8; 32],
}

fn openssl(args: &[&std::ffi::OsStr]) -> Result<Vec<u8>> {
    let binary = env::var_os("PQS_OPENSSL").unwrap_or_else(|| "openssl".into());
    let output = Command::new(binary).args(args).output()?;
    if !output.status.success() {
        return Err(format!(
            "OpenSSL {:?} failed ({}): {}",
            args[0], output.status, String::from_utf8_lossy(&output.stderr)
        ).into());
    }
    Ok(output.stdout)
}

impl SlhKey {
    pub fn generate(scratch: &Path) -> Result<Self> {
        let private = NamedTempFile::new_in(scratch)?;
        let path = private.path().as_os_str();
        openssl(&[
            "genpkey".as_ref(), "-algorithm".as_ref(), "SLH-DSA-SHA2-128s".as_ref(),
            "-out".as_ref(), path,
        ])?;
        equal(fs::metadata(private.path())?.permissions().mode() & 0o777, 0o600)?;
        let public = openssl(&[
            "pkey".as_ref(), "-in".as_ref(), path, "-pubout".as_ref(),
            "-outform".as_ref(), "DER".as_ref(),
        ])?;
        let public = public
            .strip_prefix(SLH_PUBLIC_KEY_DER_PREFIX)
            .ok_or("unexpected SLH-DSA public key DER")?
            .try_into()?;
        Ok(Self { private, public })
    }

    pub fn sign(&self, context: &[u8], message: &[u8]) -> Result<Vec<u8>> {
        let context_len = u8::try_from(context.len())?;
        let input = NamedTempFile::new_in(self.private.path().parent().ok_or("missing scratch dir")?)?;
        let mut args: Vec<&std::ffi::OsStr> = vec![
            "pkeyutl".as_ref(), "-sign".as_ref(), "-rawin".as_ref(),
            "-inkey".as_ref(), self.private.path().as_os_str(),
            "-in".as_ref(), input.path().as_os_str(),
        ];
        let context_opt = format!("context-string:{}", std::str::from_utf8(context)?);
        if message.is_empty() {
            // pkeyutl requires a nonempty file. Feed the FIPS 205 pure-mode encoding.
            fs::write(input.path(), [&[0, context_len][..], context].concat())?;
            args.extend(["-pkeyopt", "message-encoding:0"].map(std::ffi::OsStr::new));
        } else {
            fs::write(input.path(), message)?;
            if context_len != 0 {
                args.extend(["-pkeyopt", &context_opt].map(std::ffi::OsStr::new));
            }
        }
        let signature = openssl(&args)?;
        equal(signature.len(), basalt_slh::HEAD_LEN + 7 * basalt_slh::LAYER_LEN)?;
        Ok(signature)
    }

    pub fn proof<'a>(&self, receipt: &'a Receipt, context: &[u8], message: &[u8]) -> Result<Proof<'a>> {
        Ok(Proof {
            receipt, key: self.public, context: context.to_vec(), message: message.to_vec(),
            signature: self.sign(context, message)?,
        })
    }

    pub fn wallet<'a>(&self, receipt: &'a Receipt, digest: &[u8; 32]) -> Result<Proof<'a>> {
        self.proof(receipt, &logic::WALLET_CONTEXT, digest)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Wallet {
    pub address: Address,
    pub domain: [u8; 32],
    pub key: [u8; 32],
    bump: u8,
}

impl Wallet {
    pub fn new(domain: [u8; 32], key: [u8; 32]) -> Self {
        let (address, bump) = Address::find_program_address(&[b"quantu-keep-v1", &domain, &key], &BASALT);
        Self { address, domain, key, bump }
    }

    pub fn scope(&self) -> logic::Scope<'_> {
        logic::Scope {
            domain: &self.domain, program: BASALT.as_array(),
            vault: self.address.as_array(), key: &self.key,
        }
    }

    pub fn initialize(&self, payer: Address) -> Instruction {
        ix(0, &[&self.domain, &self.key], vec![
            AccountMeta::new(payer, true), rw(self.address), ro(system::ID),
        ])
    }

    pub fn check(&self, demo: &Demo, lamports: u64, nonce: u64, plan: Option<([u8; 32], u64)>) -> Result<()> {
        let account = demo.svm.get_account(&self.address).ok_or("vault account missing")?;
        equal((account.owner, account.executable, account.lamports), (BASALT, false, lamports))?;
        let (head, expiry) = plan.unwrap_or((EMPTY, 0));
        equal(logic::decode(&account.data), Some(logic::Record {
            domain: self.domain,
            key: self.key,
            bump: self.bump,
            nonce,
            extended: plan.is_some(),
            head,
            expiry,
        }))
    }

    pub fn nonce(&self, demo: &Demo) -> Result<u64> {
        let account = demo.svm.get_account(&self.address).ok_or("vault account missing")?;
        Ok(logic::decode(&account.data).ok_or("vault account malformed")?.nonce)
    }

    /// The three-account form when the recipient is the sponsor, else the four-account form.
    pub fn withdraw(&self, receipt: Address, sponsor: Address, recipient: Address, amount: u64, nonce: u64, expiry: u64) -> Instruction {
        let mut accounts = vec![rw(self.address), AccountMeta::new(recipient, recipient == sponsor), ro(receipt)];
        if recipient != sponsor {
            accounts.push(AccountMeta::new_readonly(sponsor, true));
        }
        ix(1, &[&amount.to_le_bytes(), &nonce.to_le_bytes(), &expiry.to_le_bytes()], accounts)
    }

    pub fn authorize(&self, receipt: Address, sponsor: Address, nonce: u64, expiry: u64, head: &[u8; 32]) -> Instruction {
        ix(2, &[&nonce.to_le_bytes(), &expiry.to_le_bytes(), head], vec![rw(self.address), ro(receipt), AccountMeta::new_readonly(sponsor, true)])
    }

    pub fn plan_digest(&self, sponsor: Address, nonce: u64, expiry: u64, head: &[u8; 32]) -> [u8; 32] {
        hash(&logic::plan_message(&self.scope(), sponsor.as_array(), nonce, expiry, head))
    }

    pub fn claim(&self, recipient: Address, amount: u64, nonce: u64, next: &[u8; 32]) -> Instruction {
        ix(3, &[&amount.to_le_bytes(), &nonce.to_le_bytes(), next], vec![rw(self.address), rw(recipient)])
    }

    /// Link hash of one plan payment.
    pub fn link(&self, recipient: Address, amount: u64, nonce: u64, expiry: u64, next: &[u8; 32]) -> [u8; 32] {
        hash(&logic::pay_message(&self.scope(), recipient.as_array(), amount, nonce, expiry, next))
    }

    /// `extra` follow vault, receipt, target, sponsor; `metas` index that list.
    pub fn execute(&self, receipt: Address, sponsor: Address, target: Address, nonce: u64, expiry: u64, metas: &[u8], data: &[u8], extra: Vec<AccountMeta>) -> Instruction {
        let writable = metas.iter().any(|m| m & 0x3f == 3 && m & 0x40 != 0);
        let sponsor = if writable { AccountMeta::new(sponsor, true) } else { AccountMeta::new_readonly(sponsor, true) };
        let mut accounts = vec![rw(self.address), ro(receipt), ro(target), sponsor];
        accounts.extend(extra);
        ix(4, &[&nonce.to_le_bytes(), &expiry.to_le_bytes(), &[metas.len() as u8], metas, data], accounts)
    }

    pub fn execute_digest(&self, ix: &Instruction) -> [u8; 32] {
        execute_digest(&self.scope(), ix)
    }

    pub fn withdrawal_digest(&self, sponsor: Address, recipient: Address, amount: u64, nonce: u64, expiry: u64) -> [u8; 32] {
        hash(&logic::withdraw_message(&self.scope(), sponsor.as_array(), recipient.as_array(), amount, nonce, expiry))
    }
}

/// Digest of an execute instruction under `scope`.
pub(super) fn execute_digest(scope: &logic::Scope<'_>, ix: &Instruction) -> [u8; 32] {
    let d = &ix.data[1..];
    let nonce = u64::from_le_bytes(d[..8].try_into().unwrap());
    let expiry = u64::from_le_bytes(d[8..16].try_into().unwrap());
    let n = d[16] as usize;
    let (metas, data) = d[17..].split_at(n);
    let mut bytes = logic::execute_header(scope, ix.accounts[3].pubkey.as_array(), nonce, expiry, ix.accounts[2].pubkey.as_array(), n as u8).to_vec();
    for &m in metas {
        bytes.extend_from_slice(ix.accounts[(m & 0x3f) as usize].pubkey.as_ref());
        bytes.push((m >> 6 & 1) | (m >> 7) << 1);
    }
    bytes.extend_from_slice(data);
    hash(&bytes)
}

#[derive(Clone)]
pub(super) struct Receipt {
    pub address: Address,
    pub sponsor: Address,
    pub seed: String,
}

impl Receipt {
    pub fn new(sponsor: Address, seed: &str) -> Self {
        assert_eq!((seed.len(), seed.is_ascii()), (16, true));
        let address = Address::create_with_seed(&sponsor, seed, &BASALT).expect("receipt address");
        Self { address, sponsor, seed: seed.into() }
    }

    pub fn create(&self, demo: &Demo) -> Instruction {
        create_account_with_seed(
            &self.sponsor, &self.address, &self.sponsor, &self.seed,
            demo.rent(RECEIPT_LEN), RECEIPT_LEN as u64, &BASALT,
        )
    }

    fn accounts(&self, sponsor_writable: bool) -> Vec<AccountMeta> {
        let sponsor = if sponsor_writable { AccountMeta::new(self.sponsor, true) } else { AccountMeta::new_readonly(self.sponsor, true) };
        vec![sponsor, rw(self.address)]
    }

    pub fn begin(&self, key: &[u8; 32], context: &[u8], message: &[u8], signature: &[u8]) -> Instruction {
        ix(5, &[self.seed.as_bytes(), key, &signature[..HEAD], &[context.len() as u8], context, message], self.accounts(false))
    }

    /// Layers `from..to` of the signature in one instruction.
    pub fn advance(&self, signature: &[u8], from: usize, to: usize) -> Instruction {
        ix(6, &[self.seed.as_bytes(), &signature[HEAD + LAYER * from..HEAD + LAYER * to]], self.accounts(false))
    }

    pub fn close(&self) -> Instruction {
        ix(7, &[self.seed.as_bytes()], self.accounts(true))
    }

    pub fn data(&self, demo: &Demo) -> Option<Vec<u8>> {
        demo.svm.get_account(&self.address).filter(|a| a.owner == BASALT).map(|a| a.data)
    }

    pub fn stage(&self, demo: &Demo) -> Option<u8> {
        self.data(demo).and_then(|d| d.first().copied())
    }
}

/// A signature over (context, message) with the receipt that will carry it.
pub(super) struct Proof<'a> {
    pub receipt: &'a Receipt,
    pub key: [u8; 32],
    pub context: Vec<u8>,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
}

impl Proof<'_> {
    pub fn begin(&self) -> Instruction {
        self.receipt.begin(&self.key, &self.context, &self.message, &self.signature)
    }

    pub fn advance(&self, from: usize, to: usize) -> Instruction {
        self.receipt.advance(&self.signature, from, to)
    }

    /// Instruction list for layers `from..to`, one layer per instruction when `single`.
    pub fn advances(&self, from: usize, to: usize, single: bool) -> Vec<Instruction> {
        if single { (from..to).map(|i| self.advance(i, i + 1)).collect() } else { vec![self.advance(from, to)] }
    }

    pub fn binding(&self) -> [u8; 32] {
        basalt_slh::receipt::binding(&self.context, &self.message).expect("binding")
    }

    /// tx1 = `pre` + create (if absent) + begin; tx2 = layers 0..split. Returns the tx3 advance.
    pub fn stage(&self, demo: &mut Demo, label: &str, pre: Vec<Instruction>, split: usize, single: bool) -> Result<Vec<Instruction>> {
        let mut first = pre;
        if demo.svm.get_account(&self.receipt.address).is_none() {
            first.push(self.receipt.create(demo));
        }
        first.push(self.begin());
        demo.send(&format!("{label}_tx1_begin"), &first)?;
        demo.send(&format!("{label}_tx2_advance"), &self.advances(0, split, single))?;
        Ok(self.advances(split, 7, single))
    }

    /// Leave the receipt at stage 8 (three transactions).
    pub fn verify(&self, demo: &mut Demo, label: &str) -> Result<()> {
        let rest = self.stage(demo, label, vec![], 5, false)?;
        let binding = self.binding();
        let key = self.key;
        let receipt = self.receipt.clone();
        demo.accept(&format!("{label}_tx3_advance"), Tx::v1(&rest), move |demo, _| {
            let data = receipt.data(demo).ok_or("receipt missing")?;
            equal((data[0], &data[1..33], &data[33..65]), (8, &key[..], &binding[..]))?;
            Ok(Value::Null)
        })
    }
}
