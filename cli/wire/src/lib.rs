//! Signed messages, instructions and transactions of the Basalt client, without any input or output.

mod amount;
mod instruction;
mod message;
mod transaction;

pub use amount::*;
pub use instruction::*;
pub use message::*;
pub use transaction::*;

use basalt_base::Pubkey;

/// Slots a request stays valid when no expiry is chosen.
pub const EXPIRY_SLOTS: u64 = 150;
/// Largest transaction the network accepts, in bytes.
pub const V1_LIMIT: usize = 4096;
/// Size of the temporary receipt account.
pub const RECEIPT_LEN: u64 = 93;
/// Signature bytes carried by step 1.
pub const HEAD_LEN: usize = 2928;
/// Signature bytes of one layer.
pub const LAYER_LEN: usize = 704;
/// Largest compute-unit limit of a transaction.
pub const MAX_CU: u32 = 1_400_000;
/// Compute-unit limits of steps 2 and 3 when the three steps are sent together.
pub const BURST_LIMITS: (u32, u32) = (450_000, 700_000);
/// Loaded account data limit written in every transaction.
pub const LOADED_DATA_LIMIT: u32 = 64 * 1024 * 1024;
/// Size of an SLH-DSA-SHA2-128s signature.
pub const SIGNATURE_BYTES: usize = 7856;
/// Seed prefix of the wallet address.
pub const VAULT_SEED: &[u8] = b"quantu-keep-v1";
/// Signing context of wallet requests.
pub const WALLET_CONTEXT: &str = "Basalt/wallet/2";
/// The system program.
pub const SYSTEM: Pubkey = Pubkey([0; 32]);
