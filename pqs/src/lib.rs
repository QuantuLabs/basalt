#![cfg_attr(target_os = "solana", no_std)]

pub const PUBLIC_KEY_BYTES: usize = 32;
pub const SIGNATURE_BYTES: usize = 7_856;
pub const MAX_CONTEXT_BYTES: usize = 255;
pub const MAX_MESSAGE_BYTES: usize = 256;

#[cfg(target_os = "solana")]
extern "C" {
    fn qsign_verify_sbf(
        pk: *const u8,
        context: *const u8,
        context_len: usize,
        message: *const u8,
        message_len: usize,
        sig: *const u8,
    ) -> i32;
}

/// Pure FIPS 205 SLH-DSA-SHA2-128s verification of `message` under `context`.
#[cfg(target_os = "solana")]
pub fn verify(
    pk: &[u8; PUBLIC_KEY_BYTES],
    context: &[u8],
    message: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
) -> bool {
    // The references stay alive for the call. C receives checked lengths and writes no input.
    context.len() <= MAX_CONTEXT_BYTES
        && message.len() <= MAX_MESSAGE_BYTES
        && unsafe {
            qsign_verify_sbf(
                pk.as_ptr(),
                context.as_ptr(),
                context.len(),
                message.as_ptr(),
                message.len(),
                signature.as_ptr(),
            )
        } == 1
}
