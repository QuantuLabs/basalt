//! The pieces of the Python send pipeline that `basalt-flow` leaves to the client.

pub use basalt_flow::*;

use basalt_base::{Error, Instruction, Pubkey};
use basalt_net::{Build, Rpc, MAX_CU};
use basalt_wire::{compile, transaction, LOADED_DATA_LIMIT};
use ed25519_dalek::SigningKey;
use std::collections::BTreeMap;

/// Simulates the token or asset call at top level before anything is signed.
pub fn dry_run(rpc: &Rpc, payer: &Pubkey, instructions: &[Instruction]) -> Result<(), Error> {
    Ok(basalt_net::dry_run(rpc, &unsigned(payer, instructions))?)
}

/// An unsigned version 1 transaction with every signer, compute limit `MAX_CU` and a zero blockhash.
pub fn unsigned(payer: &Pubkey, instructions: &[Instruction]) -> Vec<u8> {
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
    let group = |flag: (bool, bool)| {
        flags
            .iter()
            .filter(move |(_, f)| **f == flag)
            .map(|(key, _)| *key)
    };
    let mut keys = vec![*payer];
    keys.extend(group((true, true)));
    let readonly_signed = group((true, false)).count();
    keys.extend(group((true, false)));
    let signers = keys.len();
    let readonly = group((false, false)).count();
    keys.extend(group((false, true)));
    keys.extend(group((false, false)));
    let index = |key: &Pubkey| keys.iter().position(|k| k == key).unwrap() as u8;
    let mut out = vec![0x81, signers as u8, readonly_signed as u8, readonly as u8];
    out.extend_from_slice(&(1u32 << 3 | 1 << 2).to_le_bytes());
    out.extend_from_slice(&[0; 32]);
    out.push(instructions.len() as u8);
    out.push(keys.len() as u8);
    for key in &keys {
        out.extend_from_slice(&key.0);
    }
    out.extend_from_slice(&(MAX_CU as u32).to_le_bytes());
    out.extend_from_slice(&LOADED_DATA_LIMIT.to_le_bytes());
    for ix in instructions {
        out.push(index(&ix.program_id));
        out.push(ix.accounts.len() as u8);
        out.extend_from_slice(&(ix.data.len() as u16).to_le_bytes());
    }
    for ix in instructions {
        out.extend(ix.accounts.iter().map(|meta| index(&meta.pubkey)));
        out.extend_from_slice(&ix.data);
    }
    out.extend(std::iter::repeat_n(0u8, 64 * signers));
    out
}

/// Sends one transaction signed by the fee key alone.
pub fn submit(
    rpc: &Rpc,
    label: &str,
    instructions: &[Instruction],
    payer: &SigningKey,
    price: u64,
) -> Result<String, Error> {
    let sponsor = Pubkey(payer.verifying_key().to_bytes());
    let build: &mut Build = &mut |hash: &[u8; 32], limit: u64, fee: u64, sign: bool| {
        let message = compile(&sponsor, instructions, hash, Some(limit as u32), fee)?;
        let signature = if sign {
            basalt_keys::fee_signature(payer, &message.bytes)
        } else {
            [0; 64]
        };
        Ok((
            transaction(&message, &[signature]),
            bs58::encode(signature).into_string(),
        ))
    };
    Ok(basalt_net::submit(rpc, label, build, price)?)
}
