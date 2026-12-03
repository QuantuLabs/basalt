#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
mod program {
    use pinocchio::{
        entrypoint::{InstructionContext, MaybeAccount},
        error::ProgramError,
        lazy_program_entrypoint, no_allocator, nostd_panic_handler, ProgramResult,
    };

    const PK_BYTES: usize = 32;
    const SIG_BYTES: usize = 7_856;
    const MAX_MESSAGE: usize = 256;
    const VERIFY: u8 = 0;
    const INVALID_SIGNATURE: u32 = 1;

    lazy_program_entrypoint!(verify);
    no_allocator!();
    nostd_panic_handler!();

    extern "C" {
        fn qsign_verify_sbf(pk: *const u8, message: *const u8, len: usize, sig: *const u8) -> i32;
    }

    fn verify(mut context: InstructionContext) -> ProgramResult {
        if context.remaining() != 1 {
            return Err(ProgramError::InvalidArgument);
        }
        let MaybeAccount::Account(account) = context.next_account()? else {
            return Err(ProgramError::InvalidAccountData);
        };
        if account.is_writable() || account.executable() || account.data_len() != SIG_BYTES {
            return Err(ProgramError::InvalidAccountData);
        }
        let [VERIFY, pk_and_message @ ..] = context.instruction_data()? else {
            return Err(ProgramError::InvalidInstructionData);
        };
        let Some((pk, message)) = pk_and_message.split_at_checked(PK_BYTES) else {
            return Err(ProgramError::InvalidInstructionData);
        };
        if message.len() > MAX_MESSAGE {
            return Err(ProgramError::InvalidInstructionData);
        }
        let signature = account.try_borrow()?;
        // The slices stay alive for the call. C receives checked lengths and writes no input.
        let valid = unsafe {
            qsign_verify_sbf(
                pk.as_ptr(),
                message.as_ptr(),
                message.len(),
                signature.as_ptr(),
            )
        };
        if valid == 1 {
            Ok(())
        } else {
            Err(ProgramError::Custom(INVALID_SIGNATURE))
        }
    }
}
