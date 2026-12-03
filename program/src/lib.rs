#![cfg_attr(target_os = "solana", no_std)]

use basalt_core::{
    self as logic, Payment, Refusal, Scope, Vault, MAX_CPI_ACCOUNTS, PLAN_VAULT_LEN,
    SIGNATURE_LEN, VAULT_LEN,
};
use core::mem::MaybeUninit;
use pinocchio::{
    cpi::{invoke_signed_with_bounds, Seed, Signer},
    entrypoint::{InstructionContext, MaybeAccount},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{Allocate, Assign, Transfer};
use solana_sha256_hasher::hashv;

const SEED: &[u8] = b"quantu-keep-v1";
const MAGIC: &[u8; 8] = b"QKEEPV01";
const NONCE: core::ops::Range<usize> = 72..80;
const MAX_ACCOUNTS: usize = 3 + MAX_CPI_ACCOUNTS;
const INVALID_SIGNATURE: u32 = 1;

#[cfg(target_os = "solana")]
pinocchio::lazy_program_entrypoint!(process_instruction);
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

fn process_instruction(mut context: InstructionContext) -> ProgramResult {
    let count = context.remaining() as usize;
    if count == 0 || count > MAX_ACCOUNTS {
        return Err(ProgramError::InvalidArgument);
    }
    let mut slots = [const { MaybeUninit::<AccountView>::uninit() }; MAX_ACCOUNTS];
    for slot in &mut slots[..count] {
        let MaybeAccount::Account(account) = context.next_account()? else {
            return Err(ProgramError::InvalidArgument);
        };
        slot.write(account);
    }
    // SAFETY: the loop above initialized the first `count` slots.
    let accounts =
        unsafe { core::slice::from_raw_parts(slots.as_ptr().cast::<AccountView>(), count) };
    let program_id = context.program_id()?;
    let (opcode, fields) = context
        .instruction_data()?
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;

    match (*opcode, accounts) {
        (0, [payer, vault, system]) => initialize(program_id, payer, vault, system, fields),
        (1, [vault, recipient, signature]) => {
            withdraw(program_id, vault, recipient, signature, fields)
        }
        (2, [vault, signature]) => authorize(program_id, vault, signature, fields),
        (3, [vault, recipient]) => claim(program_id, vault, recipient, fields),
        (4, [vault, signature, target, ..]) => {
            execute(program_id, vault, signature, target, accounts, fields)
        }
        (5, [signature]) => verify(signature, fields),
        (6, [sponsor, buffer]) => write(program_id, sponsor, buffer, fields),
        (7, [sponsor, buffer]) => close(program_id, sponsor, buffer, fields),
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
        Refusal::Range => ProgramError::InvalidInstructionData,
    }
}

fn initialize(
    program_id: &Address,
    payer: &AccountView,
    vault: &AccountView,
    system: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let ([domain, key], []) = fields.as_chunks::<32>() else {
        return Err(ProgramError::InvalidInstructionData);
    };
    if !payer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !payer.is_writable() || !vault.is_writable() || system.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if system.address() != &pinocchio_system::ID || !system.executable() {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !vault.owned_by(&pinocchio_system::ID) || vault.data_len() != 0 || vault.executable() {
        return Err(ProgramError::InvalidAccountData);
    }
    if *domain == [0; 32] || *key == [0; 32] {
        return Err(ProgramError::InvalidArgument);
    }
    let (address, bump) = Address::try_find_program_address(&[SEED, domain, key], program_id)
        .ok_or(ProgramError::InvalidSeeds)?;
    if vault.address() != &address {
        return Err(ProgramError::InvalidSeeds);
    }

    let bump = [bump];
    let seeds = [
        Seed::from(SEED),
        Seed::from(domain),
        Seed::from(key),
        Seed::from(&bump),
    ];
    let signers = [Signer::from(&seeds)];
    let rent = Rent::get()?.try_minimum_balance(VAULT_LEN)?;
    let top_up = rent.saturating_sub(vault.lamports());
    if top_up > 0 {
        Transfer {
            from: payer,
            to: vault,
            lamports: top_up,
        }
        .invoke()?;
    }
    Allocate {
        account: vault,
        space: VAULT_LEN as u64,
    }
    .invoke_signed(&signers)?;
    Assign {
        account: vault,
        owner: program_id,
    }
    .invoke_signed(&signers)?;

    if !vault.owned_by(program_id) || vault.data_len() != VAULT_LEN || vault.lamports() < rent {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut state = vault.try_borrow_mut()?;
    state[..8].copy_from_slice(MAGIC);
    state[8..40].copy_from_slice(domain);
    state[40..72].copy_from_slice(key);
    state[NONCE].fill(0);
    state[80] = bump[0];
    Ok(())
}

struct Loaded {
    vault: Vault,
    domain: [u8; 32],
    key: [u8; 32],
    bump: [u8; 1],
}

impl Loaded {
    fn scope<'a>(&'a self, program_id: &'a Address, vault: &'a AccountView) -> Scope<'a> {
        Scope {
            domain: &self.domain,
            program: program_id.as_array(),
            vault: vault.address().as_array(),
            key: &self.key,
        }
    }
}

/// Accept only a vault this program initialized, then decode it.
fn load(program_id: &Address, account: &AccountView) -> Result<Loaded, ProgramError> {
    const INVALID: ProgramError = ProgramError::InvalidAccountData;
    let state = account.try_borrow()?;
    if !account.owned_by(program_id)
        || !matches!(state.len(), VAULT_LEN | PLAN_VAULT_LEN)
        || account.executable()
    {
        return Err(INVALID);
    }
    let (magic, rest) = state.split_first_chunk::<8>().ok_or(INVALID)?;
    let (domain, rest) = rest.split_first_chunk::<32>().ok_or(INVALID)?;
    let (key, rest) = rest.split_first_chunk::<32>().ok_or(INVALID)?;
    let (nonce, rest) = rest.split_first_chunk::<8>().ok_or(INVALID)?;
    let (bump, plan) = rest.split_first_chunk::<1>().ok_or(INVALID)?;
    if magic != MAGIC {
        return Err(INVALID);
    }
    if *domain == [0; 32] || *key == [0; 32] {
        return Err(ProgramError::InvalidArgument);
    }
    // Initialization stores the canonical bump. Only the nonce and plan can change.
    let derived = Address::create_program_address(&[SEED, domain, key, bump], program_id)
        .map_err(|_| ProgramError::InvalidSeeds)?;
    if account.address() != &derived {
        return Err(ProgramError::InvalidSeeds);
    }
    let (extended, head, expiry) = match plan.split_first_chunk::<32>() {
        None => (false, [0; 32], 0),
        Some((head, expiry)) => {
            let expiry: &[u8; 8] = expiry.try_into().map_err(|_| INVALID)?;
            (true, *head, u64::from_le_bytes(*expiry))
        }
    };
    Ok(Loaded {
        vault: Vault {
            lamports: account.lamports(),
            nonce: u64::from_le_bytes(*nonce),
            extended,
            head,
            expiry,
        },
        domain: *domain,
        key: *key,
        bump: *bump,
    })
}

fn store(account: &AccountView, vault: &Vault) -> ProgramResult {
    let mut state = account.try_borrow_mut()?;
    state
        .get_mut(NONCE)
        .ok_or(ProgramError::InvalidAccountData)?
        .copy_from_slice(&vault.nonce.to_le_bytes());
    if let Some((head, expiry)) = state
        .get_mut(VAULT_LEN..PLAN_VAULT_LEN)
        .and_then(|plan| plan.split_first_chunk_mut::<32>())
    {
        *head = vault.head;
        expiry.copy_from_slice(&vault.expiry.to_le_bytes());
    }
    Ok(())
}

/// Whether the buffer holds the enrolled key's signature over the SHA-256 of `parts`.
fn signed(signature: &AccountView, key: &[u8; 32], parts: &[&[u8]]) -> Result<bool, ProgramError> {
    check(signature, key, hashv(parts).as_ref())
}

fn check(signature: &AccountView, key: &[u8; 32], message: &[u8]) -> Result<bool, ProgramError> {
    if signature.executable() {
        return Err(ProgramError::InvalidAccountData);
    }
    let bytes = signature.try_borrow()?;
    let bytes: &[u8; SIGNATURE_LEN] = (&*bytes)
        .try_into()
        .map_err(|_| ProgramError::InvalidAccountData)?;
    Ok(pqs_svm::verify(key, message, bytes))
}

fn payee(vault: &AccountView, recipient: &AccountView) -> ProgramResult {
    if !vault.is_writable() || !recipient.is_writable() || recipient.executable() {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}

fn withdraw(
    program_id: &Address,
    vault: &AccountView,
    recipient: &AccountView,
    signature: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let ([amount, nonce, expiry], []) = fields.as_chunks::<8>() else {
        return Err(ProgramError::InvalidInstructionData);
    };
    let (amount, nonce, expiry) = (
        u64::from_le_bytes(*amount),
        u64::from_le_bytes(*nonce),
        u64::from_le_bytes(*expiry),
    );
    payee(vault, recipient)?;
    let loaded = load(program_id, vault)?;
    let message = logic::withdraw_message(
        &loaded.scope(program_id, vault),
        recipient.address().as_array(),
        amount,
        nonce,
        expiry,
    );
    let payment = Payment {
        amount,
        nonce,
        recipient_lamports: recipient.lamports(),
        rent_floor: Rent::get()?.try_minimum_balance(vault.data_len())?,
    };
    let signed = signed(signature, &loaded.key, &[&message])?;
    let paid = logic::withdraw(&loaded.vault, &payment, expiry, Clock::get()?.slot, signed)
        .map_err(refuse)?;
    store(vault, &paid.vault)?;
    vault.set_lamports(paid.vault.lamports);
    recipient.set_lamports(paid.recipient_lamports);
    Ok(())
}

fn plan_fields(fields: &[u8]) -> Result<(u64, u64, &[u8; 32]), ProgramError> {
    let (first, rest) = fields
        .split_first_chunk::<8>()
        .ok_or(ProgramError::InvalidInstructionData)?;
    let (second, head) = rest
        .split_first_chunk::<8>()
        .ok_or(ProgramError::InvalidInstructionData)?;
    let head = head
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    Ok((u64::from_le_bytes(*first), u64::from_le_bytes(*second), head))
}

fn authorize(
    program_id: &Address,
    vault: &AccountView,
    signature: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let (nonce, expiry, head) = plan_fields(fields)?;
    if !vault.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    let loaded = load(program_id, vault)?;
    let message = logic::plan_message(&loaded.scope(program_id, vault), nonce, expiry, head);
    let signed = signed(signature, &loaded.key, &[&message])?;
    let next = logic::authorize(
        &loaded.vault,
        nonce,
        expiry,
        head,
        Clock::get()?.slot,
        Rent::get()?.try_minimum_balance(PLAN_VAULT_LEN)?,
        signed,
    )
    .map_err(refuse)?;
    if next.extended && vault.data_len() == VAULT_LEN {
        vault.resize(PLAN_VAULT_LEN)?;
    }
    store(vault, &next)
}

fn claim(
    program_id: &Address,
    vault: &AccountView,
    recipient: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let (amount, nonce, next) = plan_fields(fields)?;
    payee(vault, recipient)?;
    let loaded = load(program_id, vault)?;
    let message = logic::pay_message(
        &loaded.scope(program_id, vault),
        recipient.address().as_array(),
        amount,
        nonce,
        loaded.vault.expiry,
        next,
    );
    let payment = Payment {
        amount,
        nonce,
        recipient_lamports: recipient.lamports(),
        rent_floor: Rent::get()?.try_minimum_balance(vault.data_len())?,
    };
    let paid = logic::claim(
        &loaded.vault,
        &payment,
        next,
        Clock::get()?.slot,
        hashv(&[&message]).as_bytes(),
    )
    .map_err(refuse)?;
    store(vault, &paid.vault)?;
    vault.set_lamports(paid.vault.lamports);
    recipient.set_lamports(paid.recipient_lamports);
    Ok(())
}

fn execute(
    program_id: &Address,
    vault: &AccountView,
    signature: &AccountView,
    target: &AccountView,
    accounts: &[AccountView],
    fields: &[u8],
) -> ProgramResult {
    const MALFORMED: ProgramError = ProgramError::InvalidInstructionData;
    let (nonce, rest) = fields.split_first_chunk::<8>().ok_or(MALFORMED)?;
    let (expiry, rest) = rest.split_first_chunk::<8>().ok_or(MALFORMED)?;
    let (count, rest) = rest.split_first().ok_or(MALFORMED)?;
    let (nonce, expiry) = (u64::from_le_bytes(*nonce), u64::from_le_bytes(*expiry));
    if usize::from(*count) > MAX_CPI_ACCOUNTS {
        return Err(MALFORMED);
    }
    let (metas, data) = rest.split_at_checked(usize::from(*count)).ok_or(MALFORMED)?;
    if !vault.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if !target.executable() || target.address() == program_id {
        return Err(ProgramError::IncorrectProgramId);
    }

    let loaded = load(program_id, vault)?;
    let header = logic::execute_header(
        &loaded.scope(program_id, vault),
        nonce,
        expiry,
        target.address().as_array(),
        *count,
    );
    let signed = execute_signed(signature, &loaded.key, &header, accounts, metas, data)?;
    let next = logic::execute(&loaded.vault, nonce, expiry, Clock::get()?.slot, signed)
        .map_err(refuse)?;
    store(vault, &next)?;

    let before = vault.lamports();
    let seeds = [
        Seed::from(SEED),
        Seed::from(&loaded.domain),
        Seed::from(&loaded.key),
        Seed::from(&loaded.bump),
    ];
    call(target, accounts, metas, data, &Signer::from(&seeds))?;
    logic::held(before, vault.lamports()).map_err(refuse)
}

/// Hash the header, each signed account's address and flags, then the call data.
#[inline(never)]
fn execute_signed(
    signature: &AccountView,
    key: &[u8; 32],
    header: &[u8],
    accounts: &[AccountView],
    metas: &[u8],
    data: &[u8],
) -> Result<bool, ProgramError> {
    let mut flags = [0; MAX_CPI_ACCOUNTS];
    let mut parts: [&[u8]; 2 + 2 * MAX_CPI_ACCOUNTS] = [&[]; 2 + 2 * MAX_CPI_ACCOUNTS];
    for (flag, byte) in flags.iter_mut().zip(metas) {
        *flag = logic::meta_flags(&logic::meta(*byte, accounts.len()).map_err(refuse)?);
    }
    let (first, rest) = parts.split_first_mut().ok_or(ProgramError::InvalidArgument)?;
    *first = header;
    let mut used = 1;
    for ((pair, byte), flag) in rest.chunks_exact_mut(2).zip(metas).zip(flags.chunks_exact(1)) {
        let meta = logic::meta(*byte, accounts.len()).map_err(refuse)?;
        let account = accounts.get(meta.index).ok_or(ProgramError::InvalidArgument)?;
        pair[0] = account.address().as_ref();
        pair[1] = flag;
        used += 2;
    }
    *parts.get_mut(used).ok_or(ProgramError::InvalidArgument)? = data;
    signed(signature, key, parts.get(..=used).ok_or(ProgramError::InvalidArgument)?)
}

/// Invoke the signed call with exactly the signed accounts, flags and data.
#[inline(never)]
fn call(
    target: &AccountView,
    accounts: &[AccountView],
    metas: &[u8],
    data: &[u8],
    signer: &Signer,
) -> ProgramResult {
    let mut views = [target; MAX_CPI_ACCOUNTS];
    let mut signed: [InstructionAccount; MAX_CPI_ACCOUNTS] =
        core::array::from_fn(|_| InstructionAccount::readonly(target.address()));
    for ((view, entry), byte) in views.iter_mut().zip(signed.iter_mut()).zip(metas) {
        let meta = logic::meta(*byte, accounts.len()).map_err(refuse)?;
        let account = accounts.get(meta.index).ok_or(ProgramError::InvalidArgument)?;
        *view = account;
        *entry = InstructionAccount::new(account.address(), meta.writable, meta.signer);
    }
    let count = metas.len();
    invoke_signed_with_bounds::<MAX_CPI_ACCOUNTS>(
        &InstructionView {
            program_id: target.address(),
            accounts: signed.get(..count).ok_or(ProgramError::InvalidArgument)?,
            data,
        },
        views.get(..count).ok_or(ProgramError::InvalidArgument)?,
        core::slice::from_ref(signer),
    )
}

fn verify(signature: &AccountView, fields: &[u8]) -> ProgramResult {
    let (key, message) = fields
        .split_first_chunk::<32>()
        .ok_or(ProgramError::InvalidInstructionData)?;
    if message.len() > pqs_svm::MAX_MESSAGE_BYTES {
        return Err(ProgramError::InvalidInstructionData);
    }
    if check(signature, key, message)? {
        Ok(())
    } else {
        Err(ProgramError::Custom(INVALID_SIGNATURE))
    }
}

/// Accept only the signature buffer derived from this signing sponsor and seed.
fn sponsored(
    program_id: &Address,
    sponsor: &AccountView,
    buffer: &AccountView,
    seed: &[u8; 16],
) -> ProgramResult {
    if !sponsor.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !buffer.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if !buffer.owned_by(program_id) || buffer.data_len() != SIGNATURE_LEN || buffer.executable() {
        return Err(ProgramError::InvalidAccountData);
    }
    let derived = hashv(&[sponsor.address().as_ref(), seed, program_id.as_ref()]);
    if buffer.address().as_array() != derived.as_bytes() {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(())
}

fn write(
    program_id: &Address,
    sponsor: &AccountView,
    buffer: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    const MALFORMED: ProgramError = ProgramError::InvalidInstructionData;
    let (seed, rest) = fields.split_first_chunk::<16>().ok_or(MALFORMED)?;
    let (offset, bytes) = rest.split_first_chunk::<2>().ok_or(MALFORMED)?;
    sponsored(program_id, sponsor, buffer, seed)?;
    let (start, end) =
        logic::write_range(u16::from_le_bytes(*offset), bytes.len()).map_err(refuse)?;
    buffer
        .try_borrow_mut()?
        .get_mut(start..end)
        .ok_or(MALFORMED)?
        .copy_from_slice(bytes);
    Ok(())
}

fn close(
    program_id: &Address,
    sponsor: &AccountView,
    buffer: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let seed = fields
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    sponsored(program_id, sponsor, buffer, seed)?;
    if !sponsor.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    sponsor.set_lamports(logic::refund(sponsor.lamports(), buffer.lamports()).map_err(refuse)?);
    buffer.close()
}
