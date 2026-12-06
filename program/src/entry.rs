use basalt_core::{
    self as logic, Payment, Refusal, Scope, Vault, MAX_CPI_ACCOUNTS, PLAN_VAULT_LEN, VAULT_LEN,
};
use basalt_slh::{receipt::Fault, HEAD_LEN};
use pinocchio::error::ProgramError;

pub(crate) type ResultOf<T> = Result<T, ProgramError>;
pub(crate) type Done = ResultOf<()>;
const MAX_FURTHER_ACCOUNTS: usize = 60;
pub(crate) const MAX_ACCOUNTS: usize = 4 + MAX_FURTHER_ACCOUNTS;
const SEED: &[u8] = b"quantu-keep-v1";
const INVALID_SIGNATURE: u32 = 1;

const HASH_PARTS: usize = 2 + 2 * MAX_CPI_ACCOUNTS;

trait HashParts<'p> {
    fn put(&mut self, index: usize, bytes: &'p [u8]);
}

impl<'p> HashParts<'p> for [&'p [u8]; HASH_PARTS] {
    fn put(&mut self, index: usize, bytes: &'p [u8]) {
        self[index] = bytes;
    }
}

pub(crate) trait Runtime<'a> {
    type Account: 'a;
    type Call;
    type Rent;

    fn program_id(&self) -> &[u8; 32];
    fn address<'v>(&self, account: &'v Self::Account) -> &'v [u8; 32];
    fn writable(&self, account: &Self::Account) -> bool;
    fn executable(&self, account: &Self::Account) -> bool;
    fn owned(&self, account: &Self::Account) -> bool;
    fn data_len(&self, account: &Self::Account) -> usize;
    fn lamports(&self, account: &Self::Account) -> u64;
    fn set_lamports(&mut self, account: &Self::Account, value: u64);
    type ReadGuard;
    type WriteGuard;
    fn borrow(&mut self, account: &'a Self::Account) -> ResultOf<Self::ReadGuard>;
    fn bytes(guard: &Self::ReadGuard) -> &[u8];
    fn release(&mut self, guard: Self::ReadGuard);
    fn borrow_mut(&mut self, account: &'a Self::Account) -> ResultOf<Self::WriteGuard>;
    fn bytes_mut(guard: &mut Self::WriteGuard) -> &mut [u8];
    fn release_mut(&mut self, guard: Self::WriteGuard);
    fn clock(&self) -> ResultOf<u64>;
    fn rent(&self) -> ResultOf<Self::Rent>;
    fn per_byte(&self, rent: &Self::Rent) -> u64;
    fn minimum(&self, rent: &Self::Rent, length: usize) -> ResultOf<u64>;
    fn derive(&self, seeds: &[&[u8]]) -> Option<[u8; 32]>;
    fn hash(&self, parts: &[&[u8]]) -> [u8; 32];
    fn binding(&self, context: &[u8], message: &[u8]) -> Option<[u8; 32]>;
    fn proves(data: &[u8], key: &[u8; 32], binding: &[u8; 32]) -> bool;
    fn call_accounts(target: &'a Self::Account) -> Self::Call;
    fn put_meta(
        call: &mut Self::Call,
        index: usize,
        account: &'a Self::Account,
        writable: bool,
        signer: bool,
    );
    fn invoke(
        &mut self,
        target: &Self::Account,
        call: &Self::Call,
        count: usize,
        data: &[u8],
        seeds: &[&[u8]; 4],
    ) -> Done;

    fn signer(&self, account: &Self::Account) -> bool;
    fn system_id(&self) -> &[u8; 32];
    fn system_owned(&self, account: &Self::Account) -> bool;
    fn find(&self, seeds: &[&[u8]]) -> Option<([u8; 32], u8)>;
    fn resize(&mut self, account: &Self::Account, length: usize) -> Done;
    fn transfer(&mut self, payer: &Self::Account, vault: &Self::Account, lamports: u64) -> Done;
    fn allocate(&mut self, vault: &Self::Account, space: u64, seeds: &[&[u8]; 4]) -> Done;
    fn assign(&mut self, vault: &Self::Account, seeds: &[&[u8]; 4]) -> Done;
    fn close_account(&mut self, account: &Self::Account) -> Done;
    fn receipt_start(
        data: &mut [u8],
        key: &[u8; 32],
        context: &[u8],
        message: &[u8],
        head: &[u8],
    ) -> Done;
    fn receipt_step(data: &mut [u8], layers: &[u8]) -> Done;
}

#[inline(always)]
pub(super) fn account_count(count: usize) -> Done {
    if count == 0 || count > MAX_ACCOUNTS {
        Err(ProgramError::InvalidArgument)
    } else {
        Ok(())
    }
}

pub(super) fn read_accounts(count: usize, next: &mut impl FnMut(usize) -> ResultOf<bool>) -> Done {
    let mut i = 0;
    while i < count {
        if !next(i)? {
            return Err(ProgramError::InvalidArgument);
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn dispatch<'a, H: Runtime<'a>>(
    h: &mut H,
    accounts: &'a [H::Account],
    data: &[u8],
) -> Done {
    if data.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let fields = &data[1..];
    match (data[0], accounts.len()) {
        (0, 3) => initialize(h, &accounts[0], &accounts[1], &accounts[2], fields),
        (1, 4) => withdraw(
            h,
            &accounts[0],
            &accounts[1],
            &accounts[2],
            &accounts[3],
            fields,
        ),
        (1, 3) => withdraw(
            h,
            &accounts[0],
            &accounts[1],
            &accounts[2],
            &accounts[1],
            fields,
        ),
        (2, 3) => authorize(h, &accounts[0], &accounts[1], &accounts[2], fields),
        (3, 2) => claim(h, &accounts[0], &accounts[1], fields),
        (4, 4..) => execute(
            h,
            &accounts[0],
            &accounts[1],
            &accounts[2],
            &accounts[3],
            accounts,
            fields,
        ),
        (5, 2) => begin(h, &accounts[0], &accounts[1], fields),
        (6, 2) => advance(h, &accounts[0], &accounts[1], fields),
        (7, 2) => close(h, &accounts[0], &accounts[1], fields),
        (0..=7, _) => Err(ProgramError::InvalidArgument),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn refuse(refusal: Refusal) -> ProgramError {
    match refusal {
        Refusal::Amount | Refusal::Expired | Refusal::Plan | Refusal::Meta => {
            ProgramError::InvalidArgument
        }
        Refusal::Nonce => ProgramError::InvalidAccountData,
        Refusal::NonceExhausted | Refusal::Overflow => ProgramError::ArithmeticOverflow,
        Refusal::Funds => ProgramError::InsufficientFunds,
        Refusal::Signature => ProgramError::Custom(INVALID_SIGNATURE),
    }
}

struct Loaded {
    vault: Vault,
    domain: [u8; 32],
    key: [u8; 32],
    bump: [u8; 1],
}

impl Loaded {
    fn scope<'s, 'a, H: Runtime<'a>>(&'s self, h: &'s H, vault: &'s H::Account) -> Scope<'s> {
        Scope {
            domain: &self.domain,
            program: h.program_id(),
            vault: h.address(vault),
            key: &self.key,
        }
    }
}

/// Accept only a vault this program initialized, then decode it.
fn load<'a, H: Runtime<'a>>(h: &mut H, account: &'a H::Account) -> Result<Loaded, ProgramError> {
    if !h.owned(account) {
        return Err(ProgramError::InvalidAccountData);
    }
    let guard = h.borrow(account)?;
    let record = logic::decode(H::bytes(&guard));
    h.release(guard);
    let record = record.ok_or(ProgramError::InvalidAccountData)?;
    // Initialization stores the canonical bump. Only the nonce and plan can change.
    let bump = [record.bump];
    let derived = h
        .derive(&[SEED, &record.domain, &record.key, &bump])
        .ok_or(ProgramError::InvalidSeeds)?;
    if h.address(account) != &derived {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(Loaded {
        vault: Vault {
            lamports: h.lamports(account),
            nonce: record.nonce,
            extended: record.extended,
            head: record.head,
            expiry: record.expiry,
        },
        domain: record.domain,
        key: record.key,
        bump,
    })
}

fn store<'a, H: Runtime<'a>>(h: &mut H, account: &'a H::Account, vault: &Vault) -> Done {
    let mut guard = h.borrow_mut(account)?;
    let written = logic::encode(H::bytes_mut(&mut guard), vault);
    h.release_mut(guard);
    if written {
        Ok(())
    } else {
        Err(ProgramError::InvalidAccountData)
    }
}

/// Whether the receipt proves the enrolled key's wallet signature over the SHA-256 of `parts`.
fn signed<'a, H: Runtime<'a>>(
    h: &mut H,
    receipt: &'a H::Account,
    key: &[u8; 32],
    parts: &[&[u8]],
) -> Result<bool, ProgramError> {
    if !h.owned(receipt) {
        return Ok(false);
    }
    let binding = h
        .binding(&logic::WALLET_CONTEXT, &h.hash(parts))
        .ok_or(ProgramError::InvalidArgument)?;
    let guard = h.borrow(receipt)?;
    let valid = H::proves(H::bytes(&guard), key, &binding);
    h.release(guard);
    Ok(valid)
}

fn payee<'a, H: Runtime<'a>>(h: &H, vault: &H::Account, recipient: &H::Account) -> Done {
    if !h.writable(vault) || !h.writable(recipient) || h.executable(recipient) {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}

fn sponsor_signs<'a, H: Runtime<'a>>(h: &H, sponsor: &H::Account) -> Done {
    if !h.signer(sponsor) {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

fn rent_floor<'a, H: Runtime<'a>>(h: &H, length: usize) -> u64 {
    h.rent()
        .ok()
        .filter(|rent| (128 + length as u64).checked_mul(h.per_byte(rent)).is_some())
        .and_then(|rent| h.minimum(&rent, length).ok())
        .unwrap_or(0)
}

fn word(bytes: &[u8]) -> ResultOf<u64> {
    Ok(u64::from_le_bytes(*array::<8>(bytes)?))
}

fn withdraw<'a, H: Runtime<'a>>(
    h: &mut H,
    vault: &'a H::Account,
    recipient: &H::Account,
    receipt: &'a H::Account,
    sponsor: &H::Account,
    fields: &[u8],
) -> Done {
    if fields.len() != 24 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let amount = word(&fields[..8])?;
    let nonce = word(&fields[8..16])?;
    let expiry = word(&fields[16..])?;
    payee(h, vault, recipient)?;
    sponsor_signs(h, sponsor)?;
    let loaded = load(h, vault)?;
    let message = logic::withdraw_message(
        &loaded.scope(h, vault),
        h.address(sponsor),
        h.address(recipient),
        amount,
        nonce,
        expiry,
    );
    let payment = Payment {
        amount,
        nonce,
        recipient_lamports: h.lamports(recipient),
        rent_floor: rent_floor(h, h.data_len(vault)),
    };
    let signed = signed(h, receipt, &loaded.key, &[&message])?;
    let paid =
        logic::withdraw(&loaded.vault, &payment, expiry, h.clock()?, signed).map_err(refuse)?;
    store(h, vault, &paid.vault)?;
    h.set_lamports(vault, paid.vault.lamports);
    h.set_lamports(recipient, paid.recipient_lamports);
    Ok(())
}

fn execute<'a, H: Runtime<'a>>(
    h: &mut H,
    vault: &'a H::Account,
    receipt: &'a H::Account,
    target: &'a H::Account,
    sponsor: &H::Account,
    accounts: &'a [H::Account],
    fields: &[u8],
) -> Done {
    const MALFORMED: ProgramError = ProgramError::InvalidInstructionData;
    if fields.len() < 17 {
        return Err(MALFORMED);
    }
    let nonce = word(&fields[..8])?;
    let expiry = word(&fields[8..16])?;
    let count = fields[16];
    let rest = &fields[17..];
    if usize::from(count) > MAX_CPI_ACCOUNTS || usize::from(count) > rest.len() {
        return Err(MALFORMED);
    }
    let (metas, data) = rest.split_at(usize::from(count));
    if !logic::uniform(metas) {
        return Err(ProgramError::InvalidArgument);
    }
    if !h.writable(vault) {
        return Err(ProgramError::InvalidArgument);
    }
    if h.address(target) == h.program_id() {
        return Err(ProgramError::IncorrectProgramId);
    }
    sponsor_signs(h, sponsor)?;

    let loaded = load(h, vault)?;
    let header = logic::execute_header(
        &loaded.scope(h, vault),
        h.address(sponsor),
        nonce,
        expiry,
        h.address(target),
        count,
    );
    let signed = execute_signed(h, receipt, &loaded.key, &header, accounts, metas, data)?;
    let next = logic::execute(&loaded.vault, nonce, expiry, h.clock()?, signed).map_err(refuse)?;
    store(h, vault, &next)?;

    let before = h.lamports(vault);
    call(
        h,
        target,
        accounts,
        metas,
        data,
        &[SEED, &loaded.domain, &loaded.key, &loaded.bump],
    )?;
    logic::held(before, h.lamports(vault)).map_err(refuse)
}

fn read_flags(flags: &mut [u8; MAX_CPI_ACCOUNTS], metas: &[u8], count: usize) -> Done {
    let mut i = 0;
    while i < metas.len() && i < MAX_CPI_ACCOUNTS {
        flags[i] = logic::meta_flags(&logic::meta(metas[i], count).map_err(refuse)?);
        i += 1;
    }
    Ok(())
}

fn fill_parts<'a, 'v, H: Runtime<'a>>(
    h: &H,
    parts: &mut impl HashParts<'v>,
    accounts: &'v [H::Account],
    flags: &'v [u8; MAX_CPI_ACCOUNTS],
    metas: &[u8],
) -> ResultOf<usize> {
    let mut i = 0;
    let mut used = 1;
    while i < metas.len() && i < MAX_CPI_ACCOUNTS {
        let meta = logic::meta(metas[i], accounts.len()).map_err(refuse)?;
        let account = accounts
            .get(meta.index)
            .ok_or(ProgramError::InvalidArgument)?;
        parts.put(used, h.address(account));
        parts.put(used + 1, &flags[i..i + 1]);
        used += 2;
        i += 1;
    }
    Ok(used)
}

/// Hash the header, each signed account's address and flags, then the call data.
#[inline(never)]
fn execute_signed<'a, H: Runtime<'a>>(
    h: &mut H,
    receipt: &'a H::Account,
    key: &[u8; 32],
    header: &[u8],
    accounts: &'a [H::Account],
    metas: &[u8],
    data: &[u8],
) -> Result<bool, ProgramError> {
    let mut flags = [0; MAX_CPI_ACCOUNTS];
    let mut parts: [&[u8]; HASH_PARTS] = [&[]; HASH_PARTS];
    read_flags(&mut flags, metas, accounts.len())?;
    parts[0] = header;
    let used = fill_parts(h, &mut parts, accounts, &flags, metas)?;
    parts[used] = data;
    signed(
        h,
        receipt,
        key,
        parts.get(..used + 1).ok_or(ProgramError::InvalidArgument)?,
    )
}

fn fill_call<'a, H: Runtime<'a>>(
    call: &mut H::Call,
    accounts: &'a [H::Account],
    metas: &[u8],
) -> Done {
    let mut i = 0;
    while i < metas.len() && i < MAX_CPI_ACCOUNTS {
        let meta = logic::meta(metas[i], accounts.len()).map_err(refuse)?;
        let account = accounts
            .get(meta.index)
            .ok_or(ProgramError::InvalidArgument)?;
        H::put_meta(call, i, account, meta.writable, meta.signer);
        i += 1;
    }
    Ok(())
}

/// Invoke the signed call with exactly the signed accounts, flags and data.
#[inline(never)]
fn call<'a, H: Runtime<'a>>(
    h: &mut H,
    target: &'a H::Account,
    accounts: &'a [H::Account],
    metas: &[u8],
    data: &[u8],
    seeds: &[&[u8]; 4],
) -> Done {
    let mut call = H::call_accounts(target);
    fill_call::<H>(&mut call, accounts, metas)?;
    h.invoke(target, &call, metas.len(), data, seeds)
}

fn array<const N: usize>(bytes: &[u8]) -> ResultOf<&[u8; N]> {
    bytes
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)
}

fn initialize<'a, H: Runtime<'a>>(
    h: &mut H,
    payer: &'a H::Account,
    vault: &'a H::Account,
    system: &'a H::Account,
    fields: &[u8],
) -> Done {
    if fields.len() != 64 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (domain, key) = fields.split_at(32);
    let domain = array::<32>(domain)?;
    let key = array::<32>(key)?;
    if !h.signer(payer) {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !h.writable(payer) || !h.writable(vault) {
        return Err(ProgramError::InvalidArgument);
    }
    if h.address(system) != h.system_id() {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !h.system_owned(vault) || h.data_len(vault) != 0 {
        return Err(ProgramError::InvalidAccountData);
    }
    if *domain == [0; 32] || *key == [0; 32] {
        return Err(ProgramError::InvalidArgument);
    }
    let (address, bump) = h
        .find(&[SEED, domain, key])
        .ok_or(ProgramError::InvalidSeeds)?;
    if h.address(vault) != &address {
        return Err(ProgramError::InvalidSeeds);
    }

    let bump = [bump];
    let seeds: [&[u8]; 4] = [SEED, domain, key, &bump];
    let rent = rent_floor(h, VAULT_LEN).max(1);
    let top_up = rent.saturating_sub(h.lamports(vault));
    if top_up > 0 {
        h.transfer(payer, vault, top_up)?;
    }
    h.allocate(vault, VAULT_LEN as u64, &seeds)?;
    h.assign(vault, &seeds)?;

    if !h.owned(vault) || h.data_len(vault) != VAULT_LEN || h.lamports(vault) < rent {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut guard = h.borrow_mut(vault)?;
    let state = H::bytes_mut(&mut guard);
    state[..8].copy_from_slice(&logic::MAGIC);
    state[8..40].copy_from_slice(domain);
    state[40..72].copy_from_slice(key);
    state[72..80].fill(0);
    state[80] = bump[0];
    h.release_mut(guard);
    Ok(())
}

fn plan_fields(fields: &[u8]) -> Result<(u64, u64, &[u8; 32]), ProgramError> {
    if fields.len() != 48 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (first, rest) = fields.split_at(8);
    let (second, head) = rest.split_at(8);
    Ok((word(first)?, word(second)?, array::<32>(head)?))
}

fn authorize<'a, H: Runtime<'a>>(
    h: &mut H,
    vault: &'a H::Account,
    receipt: &'a H::Account,
    sponsor: &H::Account,
    fields: &[u8],
) -> Done {
    let (nonce, expiry, head) = plan_fields(fields)?;
    if !h.writable(vault) {
        return Err(ProgramError::InvalidArgument);
    }
    sponsor_signs(h, sponsor)?;
    let loaded = load(h, vault)?;
    let message = logic::plan_message(
        &loaded.scope(h, vault),
        h.address(sponsor),
        nonce,
        expiry,
        head,
    );
    let signed = signed(h, receipt, &loaded.key, &[&message])?;
    let next = logic::authorize(
        &loaded.vault,
        nonce,
        expiry,
        head,
        h.clock()?,
        rent_floor(h, PLAN_VAULT_LEN),
        signed,
    )
    .map_err(refuse)?;
    if next.extended && h.data_len(vault) == VAULT_LEN {
        h.resize(vault, PLAN_VAULT_LEN)?;
    }
    store(h, vault, &next)
}

fn claim<'a, H: Runtime<'a>>(
    h: &mut H,
    vault: &'a H::Account,
    recipient: &'a H::Account,
    fields: &[u8],
) -> Done {
    let (amount, nonce, next) = plan_fields(fields)?;
    payee(h, vault, recipient)?;
    let loaded = load(h, vault)?;
    let message = logic::pay_message(
        &loaded.scope(h, vault),
        h.address(recipient),
        amount,
        nonce,
        loaded.vault.expiry,
        next,
    );
    let payment = Payment {
        amount,
        nonce,
        recipient_lamports: h.lamports(recipient),
        rent_floor: rent_floor(h, h.data_len(vault)),
    };
    let paid = logic::claim(
        &loaded.vault,
        &payment,
        next,
        h.clock()?,
        &h.hash(&[&message]),
    )
    .map_err(refuse)?;
    store(h, vault, &paid.vault)?;
    h.set_lamports(vault, paid.vault.lamports);
    h.set_lamports(recipient, paid.recipient_lamports);
    Ok(())
}

pub(super) fn fault(fault: Fault) -> ProgramError {
    match fault {
        Fault::State => ProgramError::InvalidAccountData,
        Fault::Input => ProgramError::InvalidInstructionData,
        Fault::Signature => ProgramError::Custom(INVALID_SIGNATURE),
    }
}

/// Accept a writable account of this program at the address derived from this signing sponsor and seed.
fn sponsored<'a, H: Runtime<'a>>(
    h: &mut H,
    sponsor: &'a H::Account,
    receipt: &'a H::Account,
    seed: &[u8],
) -> Done {
    if !h.signer(sponsor) {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !h.writable(receipt) {
        return Err(ProgramError::InvalidArgument);
    }
    if !h.owned(receipt) {
        return Err(ProgramError::InvalidAccountData);
    }
    let derived = h.hash(&[h.address(sponsor), seed, h.program_id()]);
    if h.address(receipt) != &derived {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(())
}

fn begin<'a, H: Runtime<'a>>(
    h: &mut H,
    sponsor: &'a H::Account,
    receipt: &'a H::Account,
    fields: &[u8],
) -> Done {
    const MALFORMED: ProgramError = ProgramError::InvalidInstructionData;
    if fields.len() < 48 + HEAD_LEN + 1 {
        return Err(MALFORMED);
    }
    let (seed, rest) = fields.split_at(16);
    let seed = array::<16>(seed)?;
    let (key, rest) = rest.split_at(32);
    let key = array::<32>(key)?;
    let (head, rest) = rest.split_at(HEAD_LEN);
    let context_len = usize::from(rest[0]);
    let rest = &rest[1..];
    if context_len > rest.len() {
        return Err(MALFORMED);
    }
    let (context, message) = rest.split_at(context_len);
    sponsored(h, sponsor, receipt, seed)?;
    let mut guard = h.borrow_mut(receipt)?;
    let result = H::receipt_start(H::bytes_mut(&mut guard), key, context, message, head);
    h.release_mut(guard);
    result
}

fn advance<'a, H: Runtime<'a>>(
    h: &mut H,
    sponsor: &'a H::Account,
    receipt: &'a H::Account,
    fields: &[u8],
) -> Done {
    if fields.len() < 16 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (seed, layers) = fields.split_at(16);
    let seed = array::<16>(seed)?;
    sponsored(h, sponsor, receipt, seed)?;
    let mut guard = h.borrow_mut(receipt)?;
    let result = H::receipt_step(H::bytes_mut(&mut guard), layers);
    h.release_mut(guard);
    result
}

fn close<'a, H: Runtime<'a>>(
    h: &mut H,
    sponsor: &'a H::Account,
    receipt: &'a H::Account,
    fields: &[u8],
) -> Done {
    if fields.len() > 32 {
        return Err(ProgramError::InvalidInstructionData);
    }
    sponsored(h, sponsor, receipt, fields)?;
    if !h.writable(sponsor) {
        return Err(ProgramError::InvalidArgument);
    }
    let guard = h.borrow(receipt)?;
    let data = H::bytes(&guard);
    let record = matches!(data.len(), 81 | 121) && data[..8] == logic::MAGIC;
    h.release(guard);
    if record {
        return Err(ProgramError::InvalidAccountData);
    }
    h.set_lamports(
        sponsor,
        logic::refund(h.lamports(sponsor), h.lamports(receipt)).map_err(refuse)?,
    );
    h.close_account(receipt)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Host(ResultOf<u64>, ResultOf<u64>);

    impl<'a> Runtime<'a> for Host {
        type Account = ();
        type Call = ();
        type Rent = u64;
        type ReadGuard = ();
        type WriteGuard = ();
        fn rent(&self) -> ResultOf<u64> {
            self.0.clone()
        }
        fn per_byte(&self, rent: &u64) -> u64 {
            *rent
        }
        fn minimum(&self, _: &u64, _: usize) -> ResultOf<u64> {
            self.1.clone()
        }
        fn program_id(&self) -> &[u8; 32] {
            unimplemented!()
        }
        fn address<'v>(&self, _: &'v ()) -> &'v [u8; 32] {
            unimplemented!()
        }
        fn writable(&self, _: &()) -> bool {
            unimplemented!()
        }
        fn executable(&self, _: &()) -> bool {
            unimplemented!()
        }
        fn owned(&self, _: &()) -> bool {
            unimplemented!()
        }
        fn data_len(&self, _: &()) -> usize {
            unimplemented!()
        }
        fn lamports(&self, _: &()) -> u64 {
            unimplemented!()
        }
        fn set_lamports(&mut self, _: &(), _: u64) {
            unimplemented!()
        }
        fn borrow(&mut self, _: &'a ()) -> ResultOf<()> {
            unimplemented!()
        }
        fn bytes(_: &()) -> &[u8] {
            unimplemented!()
        }
        fn release(&mut self, _: ()) {
            unimplemented!()
        }
        fn borrow_mut(&mut self, _: &'a ()) -> ResultOf<()> {
            unimplemented!()
        }
        fn bytes_mut(_: &mut ()) -> &mut [u8] {
            unimplemented!()
        }
        fn release_mut(&mut self, _: ()) {
            unimplemented!()
        }
        fn clock(&self) -> ResultOf<u64> {
            unimplemented!()
        }
        fn derive(&self, _: &[&[u8]]) -> Option<[u8; 32]> {
            unimplemented!()
        }
        fn hash(&self, _: &[&[u8]]) -> [u8; 32] {
            unimplemented!()
        }
        fn binding(&self, _: &[u8], _: &[u8]) -> Option<[u8; 32]> {
            unimplemented!()
        }
        fn proves(_: &[u8], _: &[u8; 32], _: &[u8; 32]) -> bool {
            unimplemented!()
        }
        fn call_accounts(_: &'a ()) {}
        fn put_meta(_: &mut (), _: usize, _: &'a (), _: bool, _: bool) {}
        fn invoke(&mut self, _: &(), _: &(), _: usize, _: &[u8], _: &[&[u8]; 4]) -> Done {
            unimplemented!()
        }
        fn signer(&self, _: &()) -> bool {
            unimplemented!()
        }
        fn system_id(&self) -> &[u8; 32] {
            unimplemented!()
        }
        fn system_owned(&self, _: &()) -> bool {
            unimplemented!()
        }
        fn find(&self, _: &[&[u8]]) -> Option<([u8; 32], u8)> {
            unimplemented!()
        }
        fn resize(&mut self, _: &(), _: usize) -> Done {
            unimplemented!()
        }
        fn transfer(&mut self, _: &(), _: &(), _: u64) -> Done {
            unimplemented!()
        }
        fn allocate(&mut self, _: &(), _: u64, _: &[&[u8]; 4]) -> Done {
            unimplemented!()
        }
        fn assign(&mut self, _: &(), _: &[&[u8]; 4]) -> Done {
            unimplemented!()
        }
        fn close_account(&mut self, _: &()) -> Done {
            unimplemented!()
        }
        fn receipt_start(_: &mut [u8], _: &[u8; 32], _: &[u8], _: &[u8], _: &[u8]) -> Done {
            unimplemented!()
        }
        fn receipt_step(_: &mut [u8], _: &[u8]) -> Done {
            unimplemented!()
        }
    }

    #[test]
    fn rent_floor_is_zero_when_the_minimum_cannot_be_read() {
        let failed = || Err(ProgramError::UnsupportedSysvar);
        assert_eq!(rent_floor(&Host(failed(), Ok(7)), VAULT_LEN), 0);
        assert_eq!(
            rent_floor(&Host(Ok(1), Err(ProgramError::InvalidArgument)), VAULT_LEN),
            0
        );
        assert_eq!(
            rent_floor(&Host(Ok(1), Ok(1_461_600)), VAULT_LEN),
            1_461_600
        );
        for length in [VAULT_LEN, PLAN_VAULT_LEN] {
            let largest = u64::MAX / (128 + length as u64);
            assert_eq!(rent_floor(&Host(Ok(largest), Ok(7)), length), 7);
            assert_eq!(rent_floor(&Host(Ok(largest + 1), Ok(7)), length), 0);
        }
    }
}
