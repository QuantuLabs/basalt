//! Test callee: opcode 0 accepts any accounts; opcode 1 accepts an action only with a
//! Basalt receipt verified for this program's context and SHA-256(program id ∥ action);
//! opcode 2 accepts only when SHA-256 of every account (address, then writable | signer << 1) equals its data;
//! opcode 3 calls the first account's program with the other accounts, their flags, and the rest of its data.
#![no_std]

use pinocchio::{
    cpi::invoke_with_bounds,
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    AccountView, Address, ProgramResult,
};
use solana_sha256_hasher::hashv;

const BASALT: Address = Address::new_from_array([0x60; 32]);
pub const CONTEXT: &[u8] = b"Example/session/1";

#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(process);
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

#[inline(never)]
fn process(program_id: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((0, _)) => Ok(()),
        Some((1, rest)) => {
            let [receipt, ..] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            let (key, action) = rest
                .split_first_chunk::<32>()
                .ok_or(ProgramError::InvalidInstructionData)?;
            let message = hashv(&[program_id.as_ref(), action]);
            let binding = hashv(&[&[0, CONTEXT.len() as u8], CONTEXT, message.as_ref()]);
            let state = receipt.try_borrow()?;
            if !receipt.owned_by(&BASALT)
                || state.len() != 93
                || state[0] != 8
                || state[1..33] != key[..]
                || state[33..65] != binding.as_ref()[..]
            {
                return Err(ProgramError::Custom(7));
            }
            Ok(())
        }
        Some((2, rest)) => {
            const FLAGS: [[u8; 1]; 4] = [[0], [1], [2], [3]];
            let expected: &[u8; 32] = rest.try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
            let mut parts: [&[u8]; 2 * 64] = [&[]; 2 * 64];
            if accounts.len() > 64 {
                return Err(ProgramError::Custom(8));
            }
            for (pair, account) in parts.chunks_exact_mut(2).zip(accounts) {
                pair[0] = account.address().as_ref();
                pair[1] = &FLAGS[usize::from(account.is_writable()) | usize::from(account.is_signer()) << 1];
            }
            if hashv(&parts[..2 * accounts.len()]).as_ref() != expected {
                return Err(ProgramError::Custom(8));
            }
            Ok(())
        }
        Some((3, rest)) => {
            let [program, inner @ ..] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            if inner.len() > 16 {
                return Err(ProgramError::Custom(9));
            }
            let metas: [InstructionAccount; 16] = core::array::from_fn(|i| {
                inner.get(i).map_or(InstructionAccount::readonly(program.address()), |a| {
                    InstructionAccount::new(a.address(), a.is_writable(), a.is_signer())
                })
            });
            let views: [&AccountView; 16] = core::array::from_fn(|i| inner.get(i).unwrap_or(program));
            invoke_with_bounds::<16>(
                &InstructionView {
                    program_id: program.address(),
                    accounts: &metas[..inner.len()],
                    data: rest,
                },
                &views[..inner.len()],
            )
        }
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
