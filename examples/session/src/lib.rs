#![cfg(target_os = "solana")]
#![no_std]

use core::ops::Range;
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use solana_sha256_hasher::hashv;

const BASALT_ID: Address = Address::new_from_array([0x60; 32]);
const CLUSTER_DOMAIN: [u8; 32] = [0x42; 32];
const CONTEXT: &[u8] = b"Example/session/1";
const SEED: &[u8] = b"session";
const MALFORMED: ProgramError = ProgramError::InvalidInstructionData;

// Owner key, session key, expiry, next nonce, action count, canonical bump.
const EXPIRY: Range<usize> = 64..72;
const NONCE: Range<usize> = 72..80;
const ACTIONS: Range<usize> = 80..88;
const BUMP: usize = 88;
const STATE_LEN: usize = BUMP + 1;

// Deserialize one extra account so the match rejects excess accounts.
pinocchio::program_entrypoint!(process_instruction, 5);
pinocchio::no_allocator!();
pinocchio::nostd_panic_handler!();

fn process_instruction(
    program_id: &Address,
    accounts: &[AccountView],
    data: &[u8],
) -> ProgramResult {
    let (opcode, fields) = data.split_first().ok_or(MALFORMED)?;
    match (*opcode, accounts) {
        (0, [session, payer, receipt, system]) => {
            open(program_id, session, payer, receipt, system, fields)
        }
        (1, [session, key]) => {
            if !fields.is_empty() {
                return Err(MALFORMED);
            }
            act(program_id, session, key)
        }
        (0..=1, _) => Err(ProgramError::InvalidArgument),
        _ => Err(MALFORMED),
    }
}

fn open(
    program_id: &Address,
    session: &AccountView,
    payer: &AccountView,
    receipt: &AccountView,
    system: &AccountView,
    fields: &[u8],
) -> ProgramResult {
    let (owner, rest) = fields.split_first_chunk::<32>().ok_or(MALFORMED)?;
    let (key, rest) = rest.split_first_chunk::<32>().ok_or(MALFORMED)?;
    let ([expiry, nonce], []) = rest.as_chunks::<8>() else {
        return Err(MALFORMED);
    };
    if !payer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !session.is_writable() || !payer.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if system.address() != &pinocchio_system::ID || !system.executable() {
        return Err(ProgramError::IncorrectProgramId);
    }
    if session.executable() {
        return Err(ProgramError::InvalidAccountData);
    }
    check_expiry(u64::from_le_bytes(*expiry))?;

    let (address, bump) = Address::try_find_program_address(&[SEED, owner, key], program_id)
        .ok_or(ProgramError::InvalidSeeds)?;
    if session.address() != &address {
        return Err(ProgramError::InvalidSeeds);
    }
    let create = session.owned_by(&pinocchio_system::ID) && session.data_len() == 0;
    let expected_nonce = if create {
        0
    } else {
        if !session.owned_by(program_id) || session.data_len() != STATE_LEN {
            return Err(ProgramError::InvalidAccountData);
        }
        let state = session.try_borrow()?;
        if state[..64] != fields[..64] || state[BUMP] != bump {
            return Err(ProgramError::InvalidAccountData);
        }
        read_u64(&state[NONCE])?
    };
    if u64::from_le_bytes(*nonce) != expected_nonce {
        return Err(ProgramError::InvalidAccountData);
    }
    let next_nonce = expected_nonce
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?;

    let message = hashv(&[
        CONTEXT,
        &CLUSTER_DOMAIN,
        program_id.as_ref(),
        session.address().as_ref(),
        fields,
    ]);
    check_receipt(receipt, owner, message.as_bytes())?;

    if create {
        let bump = [bump];
        let seeds = [
            Seed::from(SEED),
            Seed::from(owner),
            Seed::from(key),
            Seed::from(&bump),
        ];
        pinocchio_system::create_account_with_minimum_balance_signed(
            session,
            STATE_LEN,
            program_id,
            payer,
            None,
            &[Signer::from(&seeds)],
        )?;
    }
    if !session.owned_by(program_id) || session.data_len() != STATE_LEN {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut state = session.try_borrow_mut()?;
    state[..EXPIRY.end].copy_from_slice(&fields[..EXPIRY.end]);
    state[NONCE].copy_from_slice(&next_nonce.to_le_bytes());
    state[BUMP] = bump;
    Ok(())
}

fn check_receipt(receipt: &AccountView, owner: &[u8; 32], message: &[u8; 32]) -> ProgramResult {
    if !receipt.owned_by(&BASALT_ID) || receipt.data_len() != 93 {
        return Err(ProgramError::Custom(1));
    }
    let state = receipt.try_borrow()?;
    let binding = hashv(&[&[0, CONTEXT.len() as u8], CONTEXT, message]);
    if state[0] != 8 || &state[1..33] != owner || &state[33..65] != binding.as_ref() {
        return Err(ProgramError::Custom(1));
    }
    Ok(())
}

fn act(program_id: &Address, session: &AccountView, key: &AccountView) -> ProgramResult {
    if !session.owned_by(program_id) || session.executable() || session.data_len() != STATE_LEN {
        return Err(ProgramError::InvalidAccountData);
    }
    if !session.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    let mut state = session.try_borrow_mut()?;
    if !key.is_signer() || key.address().as_ref() != &state[32..64] {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let address = Address::create_program_address(
        &[SEED, &state[..32], &state[32..64], &state[BUMP..]],
        program_id,
    )
    .map_err(|_| ProgramError::InvalidSeeds)?;
    if session.address() != &address {
        return Err(ProgramError::InvalidSeeds);
    }
    check_expiry(read_u64(&state[EXPIRY])?)?;
    let actions = read_u64(&state[ACTIONS])?
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    state[ACTIONS].copy_from_slice(&actions.to_le_bytes());
    Ok(())
}

fn check_expiry(expiry: u64) -> ProgramResult {
    if Clock::get()?.slot > expiry {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}

fn read_u64(bytes: &[u8]) -> Result<u64, ProgramError> {
    bytes
        .try_into()
        .map(u64::from_le_bytes)
        .map_err(|_| ProgramError::InvalidAccountData)
}
