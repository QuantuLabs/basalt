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
    let message = message(payer, instructions, blockhash, limit, priority)?;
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
///
/// Panics when a count does not fit one byte; `try_unsigned` returns an error instead.
pub fn unsigned(payer: &Pubkey, instructions: &[Instruction]) -> Vec<u8> {
    try_unsigned(payer, instructions).expect("every count fits one byte")
}

/// `unsigned`, refusing a count that does not fit one byte.
pub fn try_unsigned(payer: &Pubkey, instructions: &[Instruction]) -> Result<Vec<u8>, Error> {
    let message = message(payer, instructions, &[0; 32], Some(MAX_CU), 0)?;
    let mut out = message.bytes;
    out.resize(out.len() + 64 * message.num_required_signatures as usize, 0);
    Ok(out)
}

fn byte(count: usize) -> Result<u8, Error> {
    u8::try_from(count).map_err(|_| Error::Invalid(format!("{count} does not fit one byte")))
}

fn message(
    payer: &Pubkey,
    instructions: &[Instruction],
    blockhash: &[u8; 32],
    limit: Option<u32>,
    priority: u64,
) -> Result<Message, Error> {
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
    byte(keys.len())?;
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
        byte(signers)?,
        byte(readonly_signed.len())?,
        byte(readonly.len())?,
    ];
    out.extend_from_slice(&mask.to_le_bytes());
    out.extend_from_slice(blockhash);
    out.push(byte(instructions.len())?);
    out.push(byte(keys.len())?);
    for key in &keys {
        out.extend_from_slice(&key.0);
    }
    out.extend_from_slice(&values);
    for ix in instructions {
        out.push(index(&ix.program_id));
        out.push(byte(ix.accounts.len())?);
        let size = u16::try_from(ix.data.len())
            .map_err(|_| Error::Invalid("instruction data too long".into()))?;
        out.extend_from_slice(&size.to_le_bytes());
    }
    for ix in instructions {
        out.extend(ix.accounts.iter().map(|meta| index(&meta.pubkey)));
        out.extend_from_slice(&ix.data);
    }
    Ok(Message {
        bytes: out,
        num_required_signatures: byte(signers)?,
    })
}

/// Wire bytes of a signed transaction: the message followed by its signatures.
///
/// Panics when the signature count differs from the required signer count; `signed_transaction` returns an error instead.
pub fn transaction(message: &Message, signatures: &[[u8; 64]]) -> Vec<u8> {
    signed_transaction(message, signatures).expect("one signature per required signer")
}

/// `transaction`, refusing a signature count different from the required signer count.
pub fn signed_transaction(message: &Message, signatures: &[[u8; 64]]) -> Result<Vec<u8>, Error> {
    if signatures.len() != message.num_required_signatures as usize {
        return Err(Error::Invalid(format!(
            "expected {} signatures, got {}",
            message.num_required_signatures,
            signatures.len()
        )));
    }
    let mut out = message.bytes.clone();
    for signature in signatures {
        out.extend_from_slice(signature);
    }
    Ok(out)
}
