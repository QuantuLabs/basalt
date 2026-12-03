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
const SIG_LEN: usize = 7_856;
const PQS_ID: Address = Address::new_from_array([0x50; 32]);

#[cfg(target_os = "solana")]
pinocchio::lazy_program_entrypoint!(process_instruction);
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

fn process_instruction(mut context: InstructionContext) -> ProgramResult {
    match context.remaining() {
        3 => {
            let payer = next_account(&mut context)?;
            let vault = next_account(&mut context)?;
            let system = next_account(&mut context)?;
            let [0, fields @ ..] = context.instruction_data()? else {
                return Err(ProgramError::InvalidInstructionData);
            };
            let ([domain, key], []) = fields.as_chunks::<32>() else {
                return Err(ProgramError::InvalidInstructionData);
            };
            initialize(context.program_id()?, &payer, &vault, &system, domain, key)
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
    let nonce = u64::from_le_bytes(*nonce);
    let expiry = u64::from_le_bytes(*expiry);
    if amount == 0 || Clock::get()?.slot > expiry {
        return Err(ProgramError::InvalidArgument);
    }
    if !vault.is_writable()
        || !recipient.is_writable()
        || recipient.executable()
        || pqs.is_writable()
    {
        return Err(ProgramError::InvalidArgument);
    }
    if pqs.address() != &PQS_ID || !pqs.executable() {
        return Err(ProgramError::IncorrectProgramId);
    }
    if signature.data_len() != SIG_LEN || signature.executable() {
        return Err(ProgramError::InvalidAccountData);
    }
    if !vault.owned_by(program_id) || vault.data_len() != STATE_LEN || vault.executable() {
        return Err(ProgramError::InvalidAccountData);
    }

    let mut verify_data = [0; 65];
    {
        let state = vault.try_borrow()?;
        let domain: &[u8; 32] = state[8..40]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?;
        let key: &[u8; 32] = state[40..72]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?;
        if &state[..8] != MAGIC || state[72..80] != nonce.to_le_bytes() {
            return Err(ProgramError::InvalidAccountData);
        }
        if vault_bump(program_id, vault, domain, key)? != state[80] {
            return Err(ProgramError::InvalidSeeds);
        }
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
        verify_data[1..33].copy_from_slice(key);
        verify_data[33..].copy_from_slice(digest.as_ref());
    }

    let next_nonce = nonce
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    let vault_balance = vault
        .lamports()
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    if vault_balance < Rent::get()?.try_minimum_balance(STATE_LEN)? {
        return Err(ProgramError::InsufficientFunds);
    }
    let recipient_balance = recipient
        .lamports()
        .checked_add(amount)
        .ok_or(ProgramError::ArithmeticOverflow)?;

    // Only the proof bytes enter the verifier, with read-only privileges.
    invoke(
        &InstructionView {
            program_id: &PQS_ID,
            accounts: &[InstructionAccount::readonly(signature.address())],
            data: &verify_data,
        },
        &[signature],
    )?;

    vault.try_borrow_mut()?[72..80].copy_from_slice(&next_nonce.to_le_bytes());
    vault.set_lamports(vault_balance);
    recipient.set_lamports(recipient_balance);
    Ok(())
}
