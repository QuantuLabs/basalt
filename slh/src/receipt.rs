//! The record a verification leaves between the transactions that carry one signature.

use crate::{advance, begin, complete, hash::sha256, seed, Progress, LAYERS};

/// Stage, key, binding, node, tree index, leaf index.
pub const RECEIPT_LEN: usize = 93;
/// The stage of a receipt whose signature was verified to the public root.
pub const VERIFIED: u8 = LAYERS + 1;

pub enum Fault {
    /// The account is not a receipt that can take this step.
    State,
    /// The instruction bytes are not a whole part of a signature.
    Input,
    /// The signature does not lead to the public root.
    Signature,
}

/// SHA-256 of the FIPS 205 message `0 ∥ len(context) ∥ context ∥ message`.
pub fn binding(context: &[u8], message: &[u8]) -> Option<[u8; 32]> {
    if context.len() > 255 || message.len() > 256 {
        return None;
    }
    let mut input = [0; 2 + 255 + 256];
    input[1] = context.len() as u8;
    let start = 2 + context.len();
    let end = start + message.len();
    input[2..start].copy_from_slice(context);
    input[start..end].copy_from_slice(message);
    Some(sha256(&input[..end]))
}

fn write(state: &mut [u8], key: &[u8; 32], binding: &[u8; 32], progress: &Progress) {
    state[0] = progress.layers + 1;
    state[1..33].copy_from_slice(key);
    state[33..65].copy_from_slice(binding);
    state[65..81].copy_from_slice(&progress.node);
    state[81..89].copy_from_slice(&progress.tree.to_le_bytes());
    state[89..93].copy_from_slice(&progress.leaf.to_le_bytes());
}

fn array<const N: usize>(bytes: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(bytes);
    out
}

/// Opcode 5: start a receipt for one key, context and message from the head of a signature.
pub fn start(
    state: &mut [u8],
    key: &[u8; 32],
    context: &[u8],
    message: &[u8],
    head: &[u8],
) -> Result<(), Fault> {
    if state.len() != RECEIPT_LEN {
        return Err(Fault::State);
    }
    let binding = binding(context, message).ok_or(Fault::Input)?;
    let progress = begin(key, context, message, head).ok_or(Fault::Input)?;
    write(state, key, &binding, &progress);
    Ok(())
}

/// Opcode 6: climb whole layers. The last one must reach the public root.
pub fn step(state: &mut [u8], layers: &[u8]) -> Result<(), Fault> {
    if state.len() != RECEIPT_LEN || state[0] == 0 || state[0] >= VERIFIED {
        return Err(Fault::State);
    }
    let key: [u8; 32] = array(&state[1..33]);
    let binding: [u8; 32] = array(&state[33..65]);
    let progress = Progress {
        node: array(&state[65..81]),
        tree: u64::from_le_bytes(array(&state[81..89])),
        leaf: u32::from_le_bytes(array(&state[89..93])),
        layers: state[0] - 1,
    };
    let progress = advance(&seed(&key), &progress, layers).ok_or(Fault::Input)?;
    if progress.layers == LAYERS && !complete(&key, &progress) {
        return Err(Fault::Signature);
    }
    write(state, &key, &binding, &progress);
    Ok(())
}

/// Whether the account bytes are a verified receipt for this key and binding.
pub fn proves(state: &[u8], key: &[u8; 32], binding: &[u8; 32]) -> bool {
    state.len() == RECEIPT_LEN
        && state[0] == VERIFIED
        && state[1..33] == key[..]
        && state[33..65] == binding[..]
}
