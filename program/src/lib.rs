#![cfg_attr(target_os = "solana", no_std)]

mod entry;

#[cfg(target_os = "solana")]
mod adapter;
