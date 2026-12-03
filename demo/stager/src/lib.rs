//! Test-only local benchmark writer. The staging keypair controls this byte buffer.
//! This fixture defines no application authorization or public staging protocol.
#![cfg_attr(target_os = "solana", no_std)]
#![cfg(target_os = "solana")]

use pinocchio::{
    cpi::invoke,
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    no_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address, ProgramResult,
};

// Also used by the independent host runner.
mod protocol;
use protocol::*;

// Retain a third account so the exact account-count checks reject extras.
program_entrypoint!(process_instruction, 3);
no_allocator!();
nostd_panic_handler!();

fn process_instruction(
    program: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    let Some((opcode, input)) = data.split_first() else {
        return Err(ProgramError::InvalidInstructionData);
    };
    let mut buffer = accounts
        .first()
        .ok_or(ProgramError::NotEnoughAccountKeys)?
        .clone();
    if !buffer.owned_by(program) || buffer.executable() || buffer.data_len() != SIGNATURE_BYTES {
        return Err(ProgramError::InvalidAccountData);
    }

    match (*opcode, accounts, input) {
        (WRITE, [_], [lo, hi, bytes @ ..])
            if !bytes.is_empty() && bytes.len() <= V1_CHUNK_BYTES =>
        {
            require_writer(&buffer)?;
            let offset = usize::from(u16::from_le_bytes([*lo, *hi]));
            let end = offset
                .checked_add(bytes.len())
                .ok_or(ProgramError::InvalidInstructionData)?;
            buffer
                .try_borrow_mut()?
                .get_mut(offset..end)
                .ok_or(ProgramError::InvalidInstructionData)?
                .copy_from_slice(bytes);
            Ok(())
        }
        (VERIFY, [_, verifier], [0, pk_and_message @ ..])
            if (32..=288).contains(&pk_and_message.len()) =>
        {
            if verifier.address() != &VERIFIER || !verifier.executable() {
                return Err(ProgramError::InvalidArgument);
            }
            invoke(
                &InstructionView {
                    program_id: &VERIFIER,
                    accounts: &[InstructionAccount::readonly(buffer.address())],
                    data: input,
                },
                &[&buffer],
            )
        }
        (CLOSE, [_, recipient], []) => {
            require_writer(&buffer)?;
            require_writer(recipient)?;
            if recipient.address() == buffer.address() || recipient.executable() {
                return Err(ProgramError::InvalidArgument);
            }
            let mut recipient = recipient.clone();
            let refund = recipient
                .lamports()
                .checked_add(buffer.lamports())
                .ok_or(ProgramError::ArithmeticOverflow)?;
            recipient.set_lamports(refund);
            buffer.close()?;
            Ok(())
        }
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn require_writer(account: &AccountView) -> ProgramResult {
    if !account.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !account.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}
