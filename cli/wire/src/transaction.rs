use crate::{LOADED_DATA_LIMIT, MAX_CU, V1_LIMIT};
use basalt_base::{Error, Instruction, Pubkey};
use base64::Engine;
use std::collections::BTreeMap;

/// Lamports of priority fee for a compute-unit limit at a price in micro-lamports, rounded up.
pub fn priority(limit: u32, microlamports: u64) -> u128 {
    (limit as u128 * microlamports as u128).div_ceil(1_000_000)
}

/// Base64 text of bytes, as sent to the RPC.
pub fn encode(data: &[u8]) -> String {
    base64::engine::general_purpose::STANDARD.encode(data)
}

/// A compiled version 1 message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    pub bytes: Vec<u8>,
    pub num_required_signatures: u8,
}

/// Compile a version 1 message paid and signed by `payer` alone; a limit of `None` and a priority of 0 are left out.
pub fn compile(
    payer: &Pubkey,
    instructions: &[Instruction],
    blockhash: &[u8; 32],
    limit: Option<u32>,
    priority: u64,
) -> Result<Message, Error> {
    let message = message(payer, instructions, blockhash, limit, priority);
    if message.num_required_signatures != 1 {
        return Err(Error::Refused(
            "This send requires more than the fee key. Check the recipient and asset.".to_string(),
        ));
    }
    if message.bytes.len() + 64 > V1_LIMIT {
        return Err(Error::Refused(
            "This request is too large to send.".to_string(),
        ));
    }
    Ok(message)
}

/// An unsigned transaction with every signer, the largest compute-unit limit and a zero blockhash, for a simulation.
pub fn unsigned(payer: &Pubkey, instructions: &[Instruction]) -> Vec<u8> {
    let message = message(payer, instructions, &[0; 32], Some(MAX_CU), 0);
    let mut out = message.bytes;
    out.resize(out.len() + 64 * message.num_required_signatures as usize, 0);
    out
}

fn message(
    payer: &Pubkey,
    instructions: &[Instruction],
    blockhash: &[u8; 32],
    limit: Option<u32>,
    priority: u64,
) -> Message {
    let mut flags: BTreeMap<Pubkey, (bool, bool)> = BTreeMap::new();
    for ix in instructions {
        flags.entry(ix.program_id).or_default();
        for meta in &ix.accounts {
            let entry = flags.entry(meta.pubkey).or_default();
            entry.0 |= meta.is_signer;
            entry.1 |= meta.is_writable;
        }
    }
    flags.remove(payer);
    let group = |signer: bool, writable: bool| {
        flags
            .iter()
            .filter(move |(_, f)| **f == (signer, writable))
            .map(|(key, _)| *key)
    };
    let mut keys = vec![*payer];
    keys.extend(group(true, true));
    let readonly_signed: Vec<Pubkey> = group(true, false).collect();
    keys.extend(&readonly_signed);
    let signers = keys.len();
    keys.extend(group(false, true));
    let readonly: Vec<Pubkey> = group(false, false).collect();
    keys.extend(&readonly);
    let index = |key: &Pubkey| keys.iter().position(|k| k == key).unwrap() as u8;
    let mut mask = 1u32 << 3;
    let mut values = Vec::new();
    if priority != 0 {
        mask |= 3;
        values.extend_from_slice(&priority.to_le_bytes());
    }
    if let Some(limit) = limit {
        mask |= 1 << 2;
        values.extend_from_slice(&limit.to_le_bytes());
    }
    values.extend_from_slice(&LOADED_DATA_LIMIT.to_le_bytes());
    let mut out = vec![
        0x81,
        signers as u8,
        readonly_signed.len() as u8,
        readonly.len() as u8,
    ];
    out.extend_from_slice(&mask.to_le_bytes());
    out.extend_from_slice(blockhash);
    out.push(instructions.len() as u8);
    out.push(keys.len() as u8);
    for key in &keys {
        out.extend_from_slice(&key.0);
    }
    out.extend_from_slice(&values);
    for ix in instructions {
        out.push(index(&ix.program_id));
        out.push(ix.accounts.len() as u8);
        out.extend_from_slice(&(ix.data.len() as u16).to_le_bytes());
    }
    for ix in instructions {
        out.extend(ix.accounts.iter().map(|meta| index(&meta.pubkey)));
        out.extend_from_slice(&ix.data);
    }
    Message {
        bytes: out,
        num_required_signatures: signers as u8,
    }
}

/// Wire bytes of a signed transaction: the message followed by its signatures.
pub fn transaction(message: &Message, signatures: &[[u8; 64]]) -> Vec<u8> {
    let mut out = message.bytes.clone();
    for signature in signatures {
        out.extend_from_slice(signature);
    }
    out
}
