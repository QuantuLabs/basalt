//! Decisions and arithmetic of every Basalt instruction, free of accounts and syscalls.
//! The program reads accounts, hashes the messages built here, runs the signature
//! check, and applies the values these functions return.
#![no_std]

pub const VAULT_LEN: usize = 81;
pub const PLAN_VAULT_LEN: usize = 121;
pub const MAX_CPI_ACCOUNTS: usize = 61;

pub const MAGIC: [u8; 8] = *b"QKEEPV01";
/// FIPS 205 context string of every wallet signature. Other uses of a key carry another context.
pub const WALLET_CONTEXT: [u8; 15] = *b"Basalt/wallet/2";

pub const WITHDRAW_TAG: [u8; 17] = *b"Basalt/withdraw/3";
pub const PLAN_TAG: [u8; 13] = *b"Basalt/plan/3";
pub const PAY_TAG: [u8; 12] = *b"Basalt/pay/2";
pub const EXECUTE_TAG: [u8; 16] = *b"Basalt/execute/3";

pub const WITHDRAW_MESSAGE_LEN: usize = 17 + 128 + 32 + 32 + 24;
pub const PLAN_MESSAGE_LEN: usize = 13 + 128 + 32 + 16 + 32;
pub const PAY_MESSAGE_LEN: usize = 12 + 128 + 32 + 24 + 32;
pub const EXECUTE_HEADER_LEN: usize = 16 + 128 + 32 + 16 + 32 + 1;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    Amount,
    Expired,
    Nonce,
    NonceExhausted,
    Funds,
    Overflow,
    Signature,
    Plan,
    Meta,
}

/// Decoded vault account. A base vault always carries a zero head and expiry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Vault {
    pub lamports: u64,
    pub nonce: u64,
    pub extended: bool,
    pub head: [u8; 32],
    pub expiry: u64,
}

/// The four identities every signed message starts with.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub domain: &'a [u8; 32],
    pub program: &'a [u8; 32],
    pub vault: &'a [u8; 32],
    pub key: &'a [u8; 32],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Payment {
    pub amount: u64,
    pub nonce: u64,
    pub recipient_lamports: u64,
    pub rent_floor: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Paid {
    pub vault: Vault,
    pub recipient_lamports: u64,
}

fn next_nonce(vault: &Vault, nonce: u64) -> Result<u64, Refusal> {
    if nonce != vault.nonce {
        return Err(Refusal::Nonce);
    }
    match nonce.checked_add(1) {
        Some(next) => Ok(next),
        None => Err(Refusal::NonceExhausted),
    }
}

fn live(slot: u64, expiry: u64) -> Result<(), Refusal> {
    if expiry == 0 || slot > expiry {
        return Err(Refusal::Expired);
    }
    Ok(())
}

fn settle(vault: &Vault, payment: &Payment) -> Result<(u64, u64, u64), Refusal> {
    if payment.amount == 0 {
        return Err(Refusal::Amount);
    }
    let nonce = next_nonce(vault, payment.nonce)?;
    let kept = match vault.lamports.checked_sub(payment.amount) {
        Some(kept) => kept,
        None => return Err(Refusal::Funds),
    };
    if kept == 0 || kept < payment.rent_floor {
        return Err(Refusal::Funds);
    }
    let credited = match payment.recipient_lamports.checked_add(payment.amount) {
        Some(credited) => credited,
        None => return Err(Refusal::Overflow),
    };
    Ok((kept, credited, nonce))
}

/// Opcode 1. `signed` is the verifier's answer for `withdraw_message` under the enrolled key.
pub fn withdraw(
    vault: &Vault,
    payment: &Payment,
    expiry: u64,
    slot: u64,
    signed: bool,
) -> Result<Paid, Refusal> {
    live(slot, expiry)?;
    let (lamports, recipient_lamports, nonce) = settle(vault, payment)?;
    if !signed {
        return Err(Refusal::Signature);
    }
    Ok(Paid {
        vault: Vault {
            lamports,
            nonce,
            extended: vault.extended,
            head: [0; 32],
            expiry: 0,
        },
        recipient_lamports,
    })
}

/// Opcode 2. `plan_rent_floor` is the rent minimum of a 121-byte vault.
pub fn authorize(
    vault: &Vault,
    nonce: u64,
    expiry: u64,
    head: &[u8; 32],
    slot: u64,
    plan_rent_floor: u64,
    signed: bool,
) -> Result<Vault, Refusal> {
    live(slot, expiry)?;
    let nonce = next_nonce(vault, nonce)?;
    if !signed {
        return Err(Refusal::Signature);
    }
    let active = *head != [0; 32];
    if active && !vault.extended && vault.lamports < plan_rent_floor {
        return Err(Refusal::Funds);
    }
    let extended = vault.extended || active;
    Ok(Vault {
        lamports: vault.lamports,
        nonce,
        extended,
        head: if extended { *head } else { [0; 32] },
        expiry: if active { expiry } else { 0 },
    })
}

/// Opcode 3. `link` is the hash of `pay_message` for this payment, the stored expiry and `next`.
pub fn claim(
    vault: &Vault,
    payment: &Payment,
    next: &[u8; 32],
    slot: u64,
    link: &[u8; 32],
) -> Result<Paid, Refusal> {
    if !vault.extended || vault.head == [0; 32] {
        return Err(Refusal::Plan);
    }
    live(slot, vault.expiry)?;
    if vault.head != *link {
        return Err(Refusal::Plan);
    }
    let (lamports, recipient_lamports, nonce) = settle(vault, payment)?;
    Ok(Paid {
        vault: Vault {
            lamports,
            nonce,
            extended: true,
            head: *next,
            expiry: if *next == [0; 32] { 0 } else { vault.expiry },
        },
        recipient_lamports,
    })
}

/// Opcode 4, before the signed call. `signed` answers for the execute message.
pub fn execute(
    vault: &Vault,
    nonce: u64,
    expiry: u64,
    slot: u64,
    signed: bool,
) -> Result<Vault, Refusal> {
    live(slot, expiry)?;
    let nonce = next_nonce(vault, nonce)?;
    if !signed {
        return Err(Refusal::Signature);
    }
    Ok(Vault {
        lamports: vault.lamports,
        nonce,
        extended: vault.extended,
        head: [0; 32],
        expiry: 0,
    })
}

/// Opcode 4, after the signed call: the callee may credit the vault, never debit it.
pub fn held(before: u64, after: u64) -> Result<(), Refusal> {
    if after < before {
        return Err(Refusal::Funds);
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Meta {
    pub index: usize,
    pub writable: bool,
    pub signer: bool,
}

/// One signed account reference of opcode 4: bits 0-5 index, bit 6 writable, bit 7 signer.
pub fn meta(byte: u8, accounts: usize) -> Result<Meta, Refusal> {
    let index = (byte & 0x3f) as usize;
    if index >= accounts {
        return Err(Refusal::Meta);
    }
    Ok(Meta {
        index,
        writable: byte & 0x40 != 0,
        signer: byte & 0x80 != 0,
    })
}

/// The flag byte hashed after each address of the execute message.
pub fn meta_flags(meta: &Meta) -> u8 {
    (meta.writable as u8) | ((meta.signer as u8) << 1)
}

fn uniform_suffix(metas: &[u8], i: usize) -> bool {
    let mut j = i + 1;
    while j < metas.len() {
        if metas[i] & 0x3f == metas[j] & 0x3f && metas[i] != metas[j] {
            return false;
        }
        j += 1;
    }
    true
}

/// Opcode 4: every reference to one account carries the same flags.
pub fn uniform(metas: &[u8]) -> bool {
    let mut i = 0;
    while i < metas.len() {
        if !uniform_suffix(metas, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Opcode 7: the sponsor's balance after taking back the receipt's lamports.
pub fn refund(sponsor_lamports: u64, receipt_lamports: u64) -> Result<u64, Refusal> {
    match sponsor_lamports.checked_add(receipt_lamports) {
        Some(total) => Ok(total),
        None => Err(Refusal::Overflow),
    }
}

/// Vault account bytes: magic, domain, key, nonce, bump, then head and expiry once extended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Record {
    pub domain: [u8; 32],
    pub key: [u8; 32],
    pub nonce: u64,
    pub bump: u8,
    pub extended: bool,
    pub head: [u8; 32],
    pub expiry: u64,
}

fn array(bytes: &[u8], at: usize) -> [u8; 32] {
    let mut out = [0; 32];
    out.copy_from_slice(&bytes[at..at + 32]);
    out
}

fn word(bytes: &[u8], at: usize) -> u64 {
    let mut out = [0; 8];
    out.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(out)
}

pub fn decode(state: &[u8]) -> Option<Record> {
    let extended = state.len() == PLAN_VAULT_LEN;
    if !extended && state.len() != VAULT_LEN {
        return None;
    }
    if state[..8] != MAGIC[..] {
        return None;
    }
    Some(Record {
        domain: array(state, 8),
        key: array(state, 40),
        nonce: word(state, 72),
        bump: state[80],
        extended,
        head: if extended {
            array(state, VAULT_LEN)
        } else {
            [0; 32]
        },
        expiry: if extended {
            word(state, VAULT_LEN + 32)
        } else {
            0
        },
    })
}

/// Write the fields an instruction may change. Magic, domain, key and bump stay as they are.
pub fn encode(state: &mut [u8], vault: &Vault) -> bool {
    let extended = state.len() == PLAN_VAULT_LEN;
    if vault.extended != extended || (!extended && state.len() != VAULT_LEN) {
        return false;
    }
    put(state, 72, &vault.nonce.to_le_bytes());
    if extended {
        put(state, VAULT_LEN, &vault.head);
        put(state, VAULT_LEN + 32, &vault.expiry.to_le_bytes());
    }
    true
}

fn put(out: &mut [u8], at: usize, bytes: &[u8]) -> usize {
    let end = at + bytes.len();
    out[at..end].copy_from_slice(bytes);
    end
}

fn put_scope(out: &mut [u8], at: usize, scope: &Scope) -> usize {
    let at = put(out, at, scope.domain);
    let at = put(out, at, scope.program);
    let at = put(out, at, scope.vault);
    put(out, at, scope.key)
}

pub fn withdraw_message(
    scope: &Scope,
    receipt: &[u8; 32],
    recipient: &[u8; 32],
    amount: u64,
    nonce: u64,
    expiry: u64,
) -> [u8; WITHDRAW_MESSAGE_LEN] {
    let mut out = [0; WITHDRAW_MESSAGE_LEN];
    let at = put(&mut out, 0, &WITHDRAW_TAG);
    let at = put_scope(&mut out, at, scope);
    let at = put(&mut out, at, receipt);
    let at = put(&mut out, at, recipient);
    let at = put(&mut out, at, &amount.to_le_bytes());
    let at = put(&mut out, at, &nonce.to_le_bytes());
    put(&mut out, at, &expiry.to_le_bytes());
    out
}

pub fn plan_message(
    scope: &Scope,
    receipt: &[u8; 32],
    nonce: u64,
    expiry: u64,
    head: &[u8; 32],
) -> [u8; PLAN_MESSAGE_LEN] {
    let mut out = [0; PLAN_MESSAGE_LEN];
    let at = put(&mut out, 0, &PLAN_TAG);
    let at = put_scope(&mut out, at, scope);
    let at = put(&mut out, at, receipt);
    let at = put(&mut out, at, &nonce.to_le_bytes());
    let at = put(&mut out, at, &expiry.to_le_bytes());
    put(&mut out, at, head);
    out
}

pub fn pay_message(
    scope: &Scope,
    recipient: &[u8; 32],
    amount: u64,
    nonce: u64,
    expiry: u64,
    next: &[u8; 32],
) -> [u8; PAY_MESSAGE_LEN] {
    let mut out = [0; PAY_MESSAGE_LEN];
    let at = put(&mut out, 0, &PAY_TAG);
    let at = put_scope(&mut out, at, scope);
    let at = put(&mut out, at, recipient);
    let at = put(&mut out, at, &amount.to_le_bytes());
    let at = put(&mut out, at, &nonce.to_le_bytes());
    let at = put(&mut out, at, &expiry.to_le_bytes());
    put(&mut out, at, next);
    out
}

/// Fixed-length start of the execute message. The program appends, for each signed
/// account, its 32-byte address and `meta_flags`, then the call data.
pub fn execute_header(
    scope: &Scope,
    receipt: &[u8; 32],
    nonce: u64,
    expiry: u64,
    target: &[u8; 32],
    count: u8,
) -> [u8; EXECUTE_HEADER_LEN] {
    let mut out = [0; EXECUTE_HEADER_LEN];
    let at = put(&mut out, 0, &EXECUTE_TAG);
    let at = put_scope(&mut out, at, scope);
    let at = put(&mut out, at, receipt);
    let at = put(&mut out, at, &nonce.to_le_bytes());
    let at = put(&mut out, at, &expiry.to_le_bytes());
    let at = put(&mut out, at, target);
    out[at] = count;
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: Vault = Vault {
        lamports: 1_000,
        nonce: 5,
        extended: false,
        head: [0; 32],
        expiry: 0,
    };
    const PAY: Payment = Payment {
        amount: 300,
        nonce: 5,
        recipient_lamports: 40,
        rent_floor: 700,
    };

    #[test]
    fn withdraw_moves_exact_amount_and_clears_plan() {
        let planned = Vault {
            extended: true,
            head: [9; 32],
            expiry: 90,
            ..BASE
        };
        let paid = withdraw(&planned, &PAY, 90, 90, true).unwrap();
        assert_eq!(paid.recipient_lamports, 340);
        assert_eq!(
            paid.vault,
            Vault {
                lamports: 700,
                nonce: 6,
                extended: true,
                head: [0; 32],
                expiry: 0
            }
        );
    }

    #[test]
    fn withdraw_refusals() {
        assert_eq!(withdraw(&BASE, &PAY, 89, 90, true), Err(Refusal::Expired));
        assert_eq!(withdraw(&BASE, &PAY, 0, 0, true), Err(Refusal::Expired));
        assert_eq!(
            withdraw(&BASE, &PAY, 90, 90, false),
            Err(Refusal::Signature)
        );
        assert_eq!(
            withdraw(&BASE, &Payment { amount: 0, ..PAY }, 90, 90, true),
            Err(Refusal::Amount)
        );
        assert_eq!(
            withdraw(&BASE, &Payment { nonce: 4, ..PAY }, 90, 90, true),
            Err(Refusal::Nonce)
        );
        assert_eq!(
            withdraw(&BASE, &Payment { amount: 301, ..PAY }, 90, 90, true),
            Err(Refusal::Funds)
        );
        assert_eq!(
            withdraw(
                &BASE,
                &Payment {
                    amount: 1_001,
                    ..PAY
                },
                90,
                90,
                true
            ),
            Err(Refusal::Funds)
        );
        let full = Payment {
            recipient_lamports: u64::MAX,
            ..PAY
        };
        assert_eq!(withdraw(&BASE, &full, 90, 90, true), Err(Refusal::Overflow));
        let last = Vault {
            nonce: u64::MAX,
            ..BASE
        };
        assert_eq!(
            withdraw(
                &last,
                &Payment {
                    nonce: u64::MAX,
                    ..PAY
                },
                90,
                90,
                true
            ),
            Err(Refusal::NonceExhausted)
        );
    }

    #[test]
    fn plan_lifecycle() {
        let head = [7; 32];
        assert_eq!(
            authorize(&BASE, 5, 90, &head, 10, 1_001, true),
            Err(Refusal::Funds)
        );
        let planned = authorize(&BASE, 5, 90, &head, 10, 900, true).unwrap();
        assert_eq!(
            planned,
            Vault {
                lamports: 1_000,
                nonce: 6,
                extended: true,
                head,
                expiry: 90
            }
        );
        let pay = Payment { nonce: 6, ..PAY };
        assert_eq!(
            claim(&planned, &pay, &[0; 32], 10, &[8; 32]),
            Err(Refusal::Plan)
        );
        assert_eq!(
            claim(&planned, &pay, &[0; 32], 91, &head),
            Err(Refusal::Expired)
        );
        let paid = claim(&planned, &pay, &[0; 32], 90, &head).unwrap();
        assert_eq!(
            paid.vault,
            Vault {
                lamports: 700,
                nonce: 7,
                extended: true,
                head: [0; 32],
                expiry: 0
            }
        );
        assert_eq!(
            claim(
                &paid.vault,
                &Payment { nonce: 7, ..PAY },
                &[0; 32],
                10,
                &[0; 32]
            ),
            Err(Refusal::Plan)
        );
        assert_eq!(
            claim(&BASE, &PAY, &[0; 32], 10, &[0; 32]),
            Err(Refusal::Plan)
        );
        let cancelled = authorize(&planned, 6, 90, &[0; 32], 10, 900, true).unwrap();
        assert_eq!(
            cancelled,
            Vault {
                nonce: 7,
                head: [0; 32],
                expiry: 0,
                ..planned
            }
        );
        let untouched = authorize(&BASE, 5, 90, &[0; 32], 10, u64::MAX, true).unwrap();
        assert_eq!(untouched, Vault { nonce: 6, ..BASE });
    }

    #[test]
    fn execute_advances_and_clears() {
        let planned = Vault {
            extended: true,
            head: [9; 32],
            expiry: 90,
            ..BASE
        };
        let after = execute(&planned, 5, 90, 90, true).unwrap();
        assert_eq!(
            after,
            Vault {
                nonce: 6,
                head: [0; 32],
                expiry: 0,
                ..planned
            }
        );
        assert_eq!(execute(&planned, 5, 90, 90, false), Err(Refusal::Signature));
        assert_eq!(execute(&planned, 5, 0, 0, true), Err(Refusal::Expired));
        assert_eq!(execute(&planned, 6, 90, 90, true), Err(Refusal::Nonce));
        assert_eq!(held(10, 9), Err(Refusal::Funds));
        assert_eq!(held(10, 10), Ok(()));
    }

    #[test]
    fn meta_bits() {
        assert_eq!(
            meta(0xc3, 4),
            Ok(Meta {
                index: 3,
                writable: true,
                signer: true
            })
        );
        assert_eq!(meta(0x04, 4), Err(Refusal::Meta));
        assert_eq!(
            meta_flags(&Meta {
                index: 0,
                writable: false,
                signer: true
            }),
            2
        );
        assert_eq!(refund(u64::MAX, 1), Err(Refusal::Overflow));
        assert_eq!(refund(5, 7), Ok(12));
    }

    #[test]
    fn repeated_accounts_keep_one_flag_set() {
        assert!(uniform(&[]));
        assert!(uniform(&[0x80, 0x43, 0x43, 0x04]));
        assert!(!uniform(&[0x43, 0x04, 0x03]));
        assert!(!uniform(&[0x80, 0x00]));
    }

    #[test]
    fn uniform_matches_nested_loop() {
        fn original(metas: &[u8]) -> bool {
            let mut i = 0;
            while i < metas.len() {
                let mut j = i + 1;
                while j < metas.len() {
                    if metas[i] & 0x3f == metas[j] & 0x3f && metas[i] != metas[j] {
                        return false;
                    }
                    j += 1;
                }
                i += 1;
            }
            true
        }
        for a in 0..=u8::MAX {
            for b in 0..=u8::MAX {
                for metas in [[a, b, a], [a, a ^ 1, b]] {
                    assert_eq!(uniform(&metas), original(&metas));
                }
            }
        }
    }

    #[test]
    fn vault_bytes_round_trip() {
        let mut state = [0u8; PLAN_VAULT_LEN];
        state[..8].copy_from_slice(&MAGIC);
        state[8..40].fill(1);
        state[40..72].fill(2);
        state[80] = 254;
        let vault = Vault {
            lamports: 9,
            nonce: 7,
            extended: true,
            head: [3; 32],
            expiry: 11,
        };
        assert!(encode(&mut state, &vault));
        let record = decode(&state).unwrap();
        assert_eq!(
            record,
            Record {
                domain: [1; 32],
                key: [2; 32],
                nonce: 7,
                bump: 254,
                extended: true,
                head: [3; 32],
                expiry: 11
            }
        );
        assert!(!encode(&mut state[..VAULT_LEN], &vault));
        let base = Vault {
            extended: false,
            head: [0; 32],
            expiry: 0,
            ..vault
        };
        assert!(encode(&mut state[..VAULT_LEN], &Vault { nonce: 8, ..base }));
        let record = decode(&state[..VAULT_LEN]).unwrap();
        assert_eq!(
            (record.nonce, record.extended, record.head, record.expiry),
            (8, false, [0; 32], 0)
        );
        assert_eq!(decode(&state[..80]), None);
        assert_eq!(decode(&[0; 93]), None);
        state[0] ^= 1;
        assert_eq!(decode(&state), None);
    }

    #[test]
    fn messages_are_field_concatenations() {
        let scope = Scope {
            domain: &[1; 32],
            program: &[2; 32],
            vault: &[3; 32],
            key: &[4; 32],
        };
        let message = withdraw_message(&scope, &[11; 32], &[5; 32], 6, 7, 8);
        assert_eq!(&message[..17], b"Basalt/withdraw/3");
        assert_eq!(&message[17..49], &[1; 32]);
        assert_eq!(&message[113..145], &[4; 32]);
        assert_eq!(&message[145..177], &[11; 32]);
        assert_eq!(&message[177..209], &[5; 32]);
        assert_eq!(&message[209..217], &6u64.to_le_bytes());
        assert_eq!(&message[225..], &8u64.to_le_bytes());
        let plan = plan_message(&scope, &[11; 32], 7, 8, &[9; 32]);
        assert_eq!(&plan[..13], b"Basalt/plan/3");
        assert_eq!(&plan[141..173], &[11; 32]);
        assert_eq!(&plan[173..181], &7u64.to_le_bytes());
        assert_eq!(&plan[189..], &[9; 32]);
        let pay = pay_message(&scope, &[5; 32], 6, 7, 8, &[9; 32]);
        assert_eq!(&pay[..12], b"Basalt/pay/2");
        assert_eq!(&pay[196..], &[9; 32]);
        let header = execute_header(&scope, &[11; 32], 7, 8, &[10; 32], 3);
        assert_eq!(&header[..16], b"Basalt/execute/3");
        assert_eq!(&header[144..176], &[11; 32]);
        assert_eq!(&header[192..224], &[10; 32]);
        assert_eq!(header[224], 3);
    }
}
