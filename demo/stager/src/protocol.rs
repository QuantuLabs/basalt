use super::Address;
pub const SIGNATURE_BYTES: usize = 7_856;
pub const V1_CHUNK_BYTES: usize = 3_600;
pub const WRITE: u8 = 0;
pub const VERIFY: u8 = 1;
pub const CLOSE: u8 = 2;
pub const VERIFIER: Address = Address::new_from_array([0x50; 32]);
