#![cfg_attr(target_os = "solana", no_std)]

pub const PUBLIC_KEY_BYTES: usize = 32;
pub const SIGNATURE_BYTES: usize = 7_856;
pub const MAX_MESSAGE_BYTES: usize = 256;

#[cfg(target_os = "solana")]
extern "C" {
    fn qsign_verify_sbf(pk: *const u8, message: *const u8, len: usize, sig: *const u8) -> i32;
}

/// Pure FIPS 205 SLH-DSA-SHA2-128s verification with an empty context.
#[cfg(target_os = "solana")]
pub fn verify(
    pk: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
    signature: &[u8; SIGNATURE_BYTES],
) -> bool {
    // The references stay alive for the call. C receives checked lengths and writes no input.
    message.len() <= MAX_MESSAGE_BYTES
        && unsafe {
            qsign_verify_sbf(pk.as_ptr(), message.as_ptr(), message.len(), signature.as_ptr())
        } == 1
}
