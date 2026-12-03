#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::{
    cpi::{invoke, Seed, Signer},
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
const STATE_LEN: usize = 81;
const PLAN_HEAD_END: usize = STATE_LEN + 32;
const PLAN_STATE_LEN: usize = PLAN_HEAD_END + 8;
const SIG_LEN: usize = 7_856;
#[cfg(not(feature = "devnet"))]
const PQS_ID: Address = Address::new_from_array([0x50; 32]);
// Devnet verifier: FsuSikrPfP8LvTmGJTGQaakZJq8DB9iRTPFqS2jyqitp.
#[cfg(feature = "devnet")]
const PQS_ID: Address = Address::new_from_array([
    0xdd, 0x0d, 0xf4, 0x96, 0x3b, 0x9f, 0x41, 0xb0, 0x25, 0x60, 0xad, 0xc2, 0x42, 0x80, 0xea, 0xfd,
    0x22, 0x78, 0x56, 0xa2, 0xe4, 0x4f, 0xf8, 0xd4, 0x6f, 0x71, 0xae, 0x2b, 0x66, 0x34, 0xa6, 0x81,
]);

#[cfg(target_os = "solana")]
pinocchio::lazy_program_entrypoint!(process_instruction);
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

fn process_instruction(mut context: InstructionContext) -> ProgramResult {
    match context.remaining() {
        3 => {
            let first = next_account(&mut context)?;
            let second = next_account(&mut context)?;
            let third = next_account(&mut context)?;
            let program_id = context.program_id()?;
            match context.instruction_data()? {
                [0, fields @ ..] => {
                    let ([domain, key], []) = fields.as_chunks::<32>() else {
                        return Err(ProgramError::InvalidInstructionData);
                    };
                    initialize(program_id, &first, &second, &third, domain, key)
                }
                [2, fields @ ..] => authorize(program_id, &first, &second, &third, fields),
                _ => Err(ProgramError::InvalidInstructionData),
            }
        }
        2 => {
            let vault = next_account(&mut context)?;
            let recipient = next_account(&mut context)?;
            let [3, fields @ ..] = context.instruction_data()? else {
                return Err(ProgramError::InvalidInstructionData);
            };
            claim(context.program_id()?, &vault, &recipient, fields)
        }
        4 => {
            let vault = next_account(&mut context)?;
            let recipient = next_account(&mut context)?;
            let signature = next_account(&mut context)?;
            let pqs = next_account(&mut context)?;
            let [1, fields @ ..] = context.instruction_data()? else {
                return Err(ProgramError::InvalidInstructionData);
            };
            withdraw(
                context.program_id()?,
                &vault,
                &recipient,
                &signature,
                &pqs,
                fields,
            )
        }
        _ => Err(ProgramError::InvalidArgument),
    }
}

fn next_account(context: &mut InstructionContext) -> Result<AccountView, ProgramError> {
    match context.next_account()? {
        MaybeAccount::Account(account) => Ok(account),
        MaybeAccount::Duplicated(_) => Err(ProgramError::InvalidArgument),
    }
}

fn vault_bump(
    program_id: &Address,
    vault: &AccountView,
    domain: &[u8; 32],
    key: &[u8; 32],
) -> Result<u8, ProgramError> {
    if *domain == [0; 32] || *key == [0; 32] {
        return Err(ProgramError::InvalidArgument);
    }
    let (address, bump) = Address::try_find_program_address(&[SEED, domain, key], program_id)
        .ok_or(ProgramError::InvalidSeeds)?;
    if vault.address() != &address {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(bump)
}

fn initialize(
    program_id: &Address,
    payer: &AccountView,
    vault: &AccountView,
    system: &AccountView,
    domain: &[u8; 32],
    key: &[u8; 32],
) -> ProgramResult {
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

    let bump = [vault_bump(program_id, vault, domain, key)?];
    let seeds = [
        Seed::from(SEED),
        Seed::from(domain),
        Seed::from(key),
        Seed::from(&bump),
    ];
    let signers = [Signer::from(&seeds)];
    let rent = Rent::get()?.try_minimum_balance(STATE_LEN)?;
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
        space: STATE_LEN as u64,
    }
    .invoke_signed(&signers)?;
    Assign {
        account: vault,
        owner: program_id,
    }
    .invoke_signed(&signers)?;

    if !vault.owned_by(program_id) || vault.data_len() != STATE_LEN || vault.lamports() < rent {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut state = vault.try_borrow_mut()?;
    state[..8].copy_from_slice(MAGIC);
    state[8..40].copy_from_slice(domain);
    state[40..72].copy_from_slice(key);
    state[72..80].fill(0);
    state[80] = bump[0];
    Ok(())
}

fn withdraw(
    program_id: &Address,
    vault: &AccountView,
    recipient: &AccountView,
    signature: &AccountView,
    pqs: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let ([amount, nonce, expiry], []) = fields.as_chunks::<8>() else {
        return Err(ProgramError::InvalidInstructionData);
    };
    let amount = u64::from_le_bytes(*amount);
    let expiry = u64::from_le_bytes(*expiry);
    if amount == 0 || Clock::get()?.slot > expiry {
        return Err(ProgramError::InvalidArgument);
    }
    if !vault.is_writable() || !recipient.is_writable() || recipient.executable() {
        return Err(ProgramError::InvalidArgument);
    }
    check_verifier(signature, pqs)?;

    let (key, digest) = {
        let state = vault.try_borrow()?;
        let (domain, key) = vault_identity(program_id, vault, &state, nonce)?;
        let digest = hashv(&[
            b"QuantuKeep/withdraw/1",
            domain,
            program_id.as_ref(),
            vault.address().as_ref(),
            key,
            recipient.address().as_ref(),
            PQS_ID.as_ref(),
            fields,
        ]);
        (*key, digest)
    };

    let next_nonce = advance_nonce(nonce)?;
    let (vault_balance, recipient_balance) = payment_balances(vault, recipient, amount)?;
    verify(signature, &key, digest.as_ref())?;

    store_plan(&mut vault.try_borrow_mut()?, &next_nonce, &[0; 32], &[0; 8]);
    vault.set_lamports(vault_balance);
    recipient.set_lamports(recipient_balance);
    Ok(())
}

fn authorize(
    program_id: &Address,
    vault: &AccountView,
    signature: &AccountView,
    pqs: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let (nonce, expiry, head) = plan_fields(fields)?;
    let expiry_slot = u64::from_le_bytes(*expiry);
    if !vault.is_writable() || expiry_slot == 0 || Clock::get()?.slot > expiry_slot {
        return Err(ProgramError::InvalidArgument);
    }
    check_verifier(signature, pqs)?;

    let (key, digest) = {
        let state = vault.try_borrow()?;
        let (domain, key) = vault_identity(program_id, vault, &state, nonce)?;
        let digest = hashv(&[
            b"PQS-Wallet/plan/1",
            domain,
            program_id.as_ref(),
            vault.address().as_ref(),
            key,
            PQS_ID.as_ref(),
            fields,
        ]);
        (*key, digest)
    };

    let next_nonce = advance_nonce(nonce)?;
    verify(signature, &key, digest.as_ref())?;
    if *head != [0; 32] && vault.data_len() == STATE_LEN {
        if vault.lamports() < Rent::get()?.try_minimum_balance(PLAN_STATE_LEN)? {
            return Err(ProgramError::InsufficientFunds);
        }
        vault.resize(PLAN_STATE_LEN)?;
    }
    store_plan(&mut vault.try_borrow_mut()?, &next_nonce, head, expiry);
    Ok(())
}

fn claim(
    program_id: &Address,
    vault: &AccountView,
    recipient: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let (amount, nonce, next_head) = plan_fields(fields)?;
    let lamports = u64::from_le_bytes(*amount);
    if lamports == 0 || !vault.is_writable() || !recipient.is_writable() || recipient.executable() {
        return Err(ProgramError::InvalidArgument);
    }

    let expiry = {
        let state = vault.try_borrow()?;
        if state.len() != PLAN_STATE_LEN {
            return Err(ProgramError::InvalidAccountData);
        }
        let (domain, key) = vault_identity(program_id, vault, &state, nonce)?;
        let head = &state[STATE_LEN..PLAN_HEAD_END];
        let expiry: [u8; 8] = state[PLAN_HEAD_END..PLAN_STATE_LEN]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let expiry_slot = u64::from_le_bytes(expiry);
        if head == [0; 32] || expiry_slot == 0 || Clock::get()?.slot > expiry_slot {
            return Err(ProgramError::InvalidArgument);
        }
        let digest = hashv(&[
            b"PQS-Wallet/pay/1",
            domain,
            program_id.as_ref(),
            vault.address().as_ref(),
            key,
            PQS_ID.as_ref(),
            recipient.address().as_ref(),
            amount,
            nonce,
            &expiry,
            next_head,
        ]);
        if head != digest.as_ref() {
            return Err(ProgramError::InvalidArgument);
        }
        expiry
    };

    let next_nonce = advance_nonce(nonce)?;
    let (vault_balance, recipient_balance) = payment_balances(vault, recipient, lamports)?;
    store_plan(
        &mut vault.try_borrow_mut()?,
        &next_nonce,
        next_head,
        &expiry,
    );
    vault.set_lamports(vault_balance);
    recipient.set_lamports(recipient_balance);
    Ok(())
}

fn plan_fields(fields: &[u8]) -> Result<(&[u8; 8], &[u8; 8], &[u8; 32]), ProgramError> {
    let (first, rest) = fields
        .split_first_chunk::<8>()
        .ok_or(ProgramError::InvalidInstructionData)?;
    let (second, head) = rest
        .split_first_chunk::<8>()
        .ok_or(ProgramError::InvalidInstructionData)?;
    let head = head
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    Ok((first, second, head))
}

fn vault_identity<'a>(
    program_id: &Address,
    vault: &AccountView,
    state: &'a [u8],
    nonce: &[u8; 8],
) -> Result<(&'a [u8; 32], &'a [u8; 32]), ProgramError> {
    if !vault.owned_by(program_id)
        || !matches!(state.len(), STATE_LEN | PLAN_STATE_LEN)
        || vault.executable()
        || &state[..8] != MAGIC
        || &state[72..80] != nonce
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let domain: &[u8; 32] = state[8..40]
        .try_into()
        .map_err(|_| ProgramError::InvalidAccountData)?;
    let key: &[u8; 32] = state[40..72]
        .try_into()
        .map_err(|_| ProgramError::InvalidAccountData)?;
    if *domain == [0; 32] || *key == [0; 32] {
        return Err(ProgramError::InvalidArgument);
    }
    // Initialization stores the canonical bump. Only the nonce and plan can change.
    let derived = Address::create_program_address(&[SEED, domain, key, &state[80..81]], program_id)
        .map_err(|_| ProgramError::InvalidSeeds)?;
    if vault.address() != &derived {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok((domain, key))
}

fn advance_nonce(nonce: &[u8; 8]) -> Result<[u8; 8], ProgramError> {
    Ok(u64::from_le_bytes(*nonce)
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?
        .to_le_bytes())
}

fn payment_balances(
    vault: &AccountView,
    recipient: &AccountView,
    amount: u64,
) -> Result<(u64, u64), ProgramError> {
    let vault_balance = vault
        .lamports()
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    if vault_balance < Rent::get()?.try_minimum_balance(vault.data_len())? {
        return Err(ProgramError::InsufficientFunds);
    }
    let recipient_balance = recipient
        .lamports()
        .checked_add(amount)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    Ok((vault_balance, recipient_balance))
}

fn store_plan(state: &mut [u8], nonce: &[u8; 8], head: &[u8; 32], expiry: &[u8; 8]) {
    state[72..80].copy_from_slice(nonce);
    if state.len() == PLAN_STATE_LEN {
        state[STATE_LEN..PLAN_HEAD_END].copy_from_slice(head);
        state[PLAN_HEAD_END..PLAN_STATE_LEN].copy_from_slice(if *head == [0; 32] {
            &[0; 8]
        } else {
            expiry
        });
    }
}

fn check_verifier(signature: &AccountView, pqs: &AccountView) -> ProgramResult {
    if pqs.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if pqs.address() != &PQS_ID || !pqs.executable() {
        return Err(ProgramError::IncorrectProgramId);
    }
    if signature.data_len() != SIG_LEN || signature.executable() {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(())
}

fn verify(signature: &AccountView, key: &[u8; 32], digest: &[u8]) -> ProgramResult {
    let mut verify_data = [0; 65];
    verify_data[1..33].copy_from_slice(key);
    verify_data[33..].copy_from_slice(digest);
    // Only the proof bytes enter the verifier, with read-only privileges.
    invoke(
        &InstructionView {
            program_id: &PQS_ID,
            accounts: &[InstructionAccount::readonly(signature.address())],
            data: &verify_data,
        },
        &[signature],
    )
}
