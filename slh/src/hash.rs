#[cfg(target_os = "solana")]
#[inline(always)]
pub(super) fn sha256(input: &[u8]) -> [u8; 32] {
    solana_sha256_hasher::hashv(&[input]).to_bytes()
}

#[cfg(not(target_os = "solana"))]
#[inline]
pub(super) fn sha256(input: &[u8]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    Sha256::digest(input).into()
}
