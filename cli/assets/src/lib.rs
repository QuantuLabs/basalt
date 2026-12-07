//! Validated SPL token and Metaplex Core transfer instructions.

use basalt_base::{AccountMeta, Error, Instruction, Pubkey, Reader};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

/// SPL Token program.
pub const TOKEN: Pubkey = Pubkey(bs("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"));
/// SPL Token-2022 program.
pub const TOKEN_2022: Pubkey = Pubkey(bs("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"));
/// Associated token account program.
pub const ASSOCIATED_TOKEN: Pubkey = Pubkey(bs("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"));
/// Metaplex Core program.
pub const MPL_CORE: Pubkey = Pubkey(bs("CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d"));
/// System program.
pub const SYSTEM: Pubkey = Pubkey([0; 32]);

const UNREAD: &str = "This token's accounts cannot be read by basalt. Choose another token.";

const NOT_HELD: &str =
    "No token account holds this token at that address. Check the mint with basalt assets.";

const fn bs(text: &str) -> [u8; 32] {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let text = text.as_bytes();
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < text.len() {
        let mut digit = 0;
        while ALPHABET[digit] != text[i] {
            digit += 1;
        }
        let mut carry = digit as u32;
        let mut j = 32;
        while j > 0 {
            j -= 1;
            carry += out[j] as u32 * 58;
            out[j] = carry as u8;
            carry >>= 8;
        }
        i += 1;
    }
    out
}

fn refused(text: impl Into<String>) -> Error {
    Error::Refused(text.into())
}

fn meta(pubkey: Pubkey, is_signer: bool, is_writable: bool) -> AccountMeta {
    AccountMeta {
        pubkey,
        is_signer,
        is_writable,
    }
}

fn u32_at(raw: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(raw[at..at + 4].try_into().unwrap())
}

fn u64_at(raw: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(raw[at..at + 8].try_into().unwrap())
}

fn any(bytes: &[u8]) -> bool {
    bytes.iter().any(|&b| b != 0)
}

/// Token-2022 extensions by type, as stored after the base layout.
pub type Extensions = BTreeMap<u16, Vec<u8>>;

/// Associated token account of an owner for a mint.
pub fn associated_address(
    owner: &Pubkey,
    mint: &Pubkey,
    token_program: &Pubkey,
) -> Result<Pubkey, Error> {
    if *token_program != TOKEN && *token_program != TOKEN_2022 {
        return Err(refused(
            "This token uses a token program basalt does not support.",
        ));
    }
    Pubkey::find_program_address(&[&owner.0, &token_program.0, &mint.0], &ASSOCIATED_TOKEN)
        .map(|(address, _)| address)
        .ok_or_else(|| refused("This token has no associated account address."))
}

/// Idempotent creation of the owner's associated token account, paid by the sponsor.
pub fn create_ata(
    sponsor: &Pubkey,
    owner: &Pubkey,
    mint: &Pubkey,
    token_program: &Pubkey,
) -> Result<Instruction, Error> {
    Ok(Instruction {
        program_id: ASSOCIATED_TOKEN,
        data: vec![1],
        accounts: vec![
            meta(*sponsor, true, true),
            meta(associated_address(owner, mint, token_program)?, false, true),
            meta(*owner, false, false),
            meta(*mint, false, false),
            meta(SYSTEM, false, false),
            meta(*token_program, false, false),
        ],
    })
}

fn extension_spec(kind: u16) -> Option<(u8, Option<usize>)> {
    Some(match kind {
        1 => (1, Some(108)),
        2 => (2, Some(8)),
        3 => (1, Some(32)),
        4 => (1, Some(65)),
        5 => (2, Some(295)),
        6 => (1, Some(1)),
        7 => (2, Some(0)),
        8 => (2, Some(1)),
        9 => (1, Some(0)),
        10 => (1, Some(52)),
        11 => (2, Some(1)),
        12 => (1, Some(32)),
        13 => (2, Some(0)),
        14 => (1, Some(64)),
        15 => (2, Some(1)),
        16 => (1, Some(129)),
        17 => (2, Some(64)),
        18 => (1, Some(64)),
        19 => (1, None),
        20 => (1, Some(64)),
        21 => (1, Some(80)),
        22 => (1, Some(64)),
        23 => (1, Some(72)),
        24 => (1, Some(132)),
        _ => return None,
    })
}

fn layout(
    raw: &[u8],
    program: &Pubkey,
    base: usize,
    account_type: u8,
) -> Result<Extensions, Error> {
    if raw.len() < base {
        return Err(refused(UNREAD));
    }
    if *program == TOKEN {
        if raw.len() != base {
            return Err(refused(UNREAD));
        }
        return Ok(Extensions::new());
    }
    if raw.len() == base {
        return Ok(Extensions::new());
    }
    if raw.len() == 355 || raw.len() < 166 || any(&raw[base..165]) || raw[165] != account_type {
        return Err(refused(UNREAD));
    }
    let mut pos = 166;
    let mut extensions = Extensions::new();
    while pos < raw.len() {
        if !any(&raw[pos..]) {
            break;
        }
        if raw.len() - pos < 4 {
            return Err(refused(UNREAD));
        }
        let kind = u16::from_le_bytes([raw[pos], raw[pos + 1]]);
        let size = u16::from_le_bytes([raw[pos + 2], raw[pos + 3]]) as usize;
        pos += 4;
        if kind == 0 || extensions.contains_key(&kind) || pos + size > raw.len() {
            return Err(refused(UNREAD));
        }
        let spec = match extension_spec(kind) {
            Some(spec) if spec.0 == account_type => spec,
            _ => return Err(refused(UNREAD)),
        };
        if spec.1.is_some_and(|fixed| size != fixed) || (kind == 19 && size < 80) {
            return Err(refused(UNREAD));
        }
        if kind == 14 && any(&raw[pos + 32..pos + size]) {
            return Err(refused(
                "This token needs an extra approval to transfer. Choose another token.",
            ));
        }
        extensions.insert(kind, raw[pos..pos + size].to_vec());
        pos += size;
    }
    Ok(extensions)
}

fn token_account(
    account: Option<&basalt_base::Account>,
    program: &Pubkey,
    mint: &Pubkey,
    owner: &Pubkey,
    amount: u64,
    frozen: bool,
) -> Result<Extensions, Error> {
    let account = match account {
        Some(account) if account.owner == *program => account,
        _ => return Err(refused(NOT_HELD)),
    };
    let raw = &account.data;
    let extensions = layout(raw, program, 165, 2)?;
    if raw[..32] != mint.0 || raw[32..64] != owner.0 {
        return Err(refused("This token account does not belong to the wallet."));
    }
    if [72, 109, 129].iter().any(|&at| u32_at(raw, at) > 1) {
        return Err(refused(UNREAD));
    }
    if raw[108] == 2 && !frozen {
        return Err(refused(
            "This token account is frozen, so its token cannot be sent.",
        ));
    }
    if raw[108] != 1 && raw[108] != 2 {
        return Err(refused("This token account is not open."));
    }
    if u64_at(raw, 64) < amount {
        return Err(refused("The wallet does not hold enough of this token."));
    }
    Ok(extensions)
}

/// What `mint_details` reads from a mint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintDetails {
    /// Token program that owns the mint.
    pub program: Pubkey,
    /// Decimal places of the token.
    pub decimals: u8,
    /// Size in bytes of a new associated token account for this mint.
    pub space: u64,
    /// Mint extensions.
    pub extensions: Extensions,
}

/// Reads and checks a mint; gives its program, decimals, new account size and extensions.
pub fn mint_details(reader: &dyn Reader, mint: &Pubkey) -> Result<MintDetails, Error> {
    let account = match reader.account(mint)? {
        Some(account) if account.owner == TOKEN || account.owner == TOKEN_2022 => account,
        _ => return Err(refused(format!("{mint} is not a token mint."))),
    };
    let program = account.owner;
    let raw = &account.data;
    let extensions = layout(raw, &program, 82, 1)?;
    if raw[45] != 1 || u32_at(raw, 0) > 1 || u32_at(raw, 46) > 1 {
        return Err(refused(
            "This token mint is not open. Check the mint with basalt assets.",
        ));
    }
    let has = |kind| extensions.contains_key(&kind);
    if has(16) != (has(1) && has(4)) || (has(24) && !has(4)) {
        return Err(refused(UNREAD));
    }
    let mut required = BTreeSet::new();
    if program == TOKEN_2022 {
        required.insert(7);
    }
    if has(1) {
        required.insert(2);
    }
    if has(9) {
        required.extend([13, 7]);
    }
    if has(14) {
        required.insert(15);
    }
    let mut space = if required.is_empty() {
        165
    } else {
        166 + required
            .iter()
            .map(|&kind| 4 + extension_spec(kind).unwrap().1.unwrap())
            .sum::<usize>()
    };
    if space == 355 {
        space += 2;
    }
    Ok(MintDetails {
        program,
        decimals: raw[44],
        space: space as u64,
        extensions,
    })
}

/// A checked token transfer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TokenTransfer {
    /// Creation of the recipient's associated account (idempotent).
    pub setup: Instruction,
    /// The transfer itself, signed by the vault.
    pub transfer: Instruction,
    /// Fee the token withholds from the amount.
    pub fee: u64,
    /// True when the recipient's associated account does not exist yet.
    pub missing: bool,
}

/// Checks a token send from the vault's associated account and builds its instructions.
pub fn prepare_token(
    reader: &dyn Reader,
    vault: &Pubkey,
    sponsor: &Pubkey,
    mint: &Pubkey,
    recipient: &Pubkey,
    amount: u64,
    details: &MintDetails,
) -> Result<TokenTransfer, Error> {
    if amount == 0 {
        return Err(refused("Enter a positive amount, such as 0.25."));
    }
    let program = &details.program;
    let mint_extensions = &details.extensions;
    if mint_extensions.contains_key(&10) {
        return Err(refused(
            "This token has a changing display amount. Choose a token with fixed units.",
        ));
    }
    let source = associated_address(vault, mint, program)?;
    let destination = associated_address(recipient, mint, program)?;
    if source == destination {
        return Err(refused("Choose a different recipient address."));
    }
    let source_account = reader.account(&source)?;
    if source_account.is_none() {
        held_elsewhere(reader, vault, mint)?;
    }
    let source_extensions =
        token_account(source_account.as_ref(), program, mint, vault, amount, false)?;
    if source_extensions.contains_key(&13) {
        return Err(refused("This token cannot be transferred."));
    }
    if source_extensions.get(&11).is_some_and(|guard| any(guard)) {
        return Err(refused(
            "This token account blocks transfers by the wallet program, so its token cannot be sent.",
        ));
    }
    let existing = reader.account(&destination)?;
    let missing = existing
        .as_ref()
        .is_none_or(|found| found.owner == SYSTEM && found.data.is_empty());
    if missing
        && mint_extensions
            .get(&6)
            .is_some_and(|state| state.as_slice() != [1])
    {
        return Err(refused(
            "This token opens locked accounts. Ask the recipient for an active account.",
        ));
    }
    if !missing {
        let found = token_account(existing.as_ref(), program, mint, recipient, 0, false)?;
        if found.get(&8).is_some_and(|memo| any(memo)) {
            return Err(refused(
                "This recipient needs a memo with each transfer. Ask the recipient for another account.",
            ));
        }
        if found
            .get(&5)
            .is_some_and(|confidential| confidential[262] == 0)
        {
            return Err(refused(
                "This recipient accepts only confidential transfers of this token. Ask the recipient for another account.",
            ));
        }
        if found.contains_key(&13) {
            return Err(refused(
                "This recipient cannot accept a regular transfer of this token.",
            ));
        }
    }
    let mut fee = 0;
    if let Some(config) = mint_extensions.get(&1) {
        let info = reader.rpc("getEpochInfo", json!([{"commitment": "confirmed"}]))?;
        let epoch = info
            .get("epoch")
            .and_then(Value::as_u64)
            .ok_or_else(|| refused("Could not read the token fee schedule. Try again."))?;
        let at = if epoch >= u64_at(config, 90) { 90 } else { 72 };
        let maximum = u64_at(config, at + 8);
        let basis_points = u16::from_le_bytes([config[at + 16], config[at + 17]]);
        if basis_points > 10_000 {
            return Err(refused("This token has an invalid fee schedule."));
        }
        fee = maximum.min(((amount as u128 * basis_points as u128).div_ceil(10_000)) as u64);
    }
    let mut data = if *program == TOKEN_2022 {
        vec![26, 1]
    } else {
        vec![12]
    };
    data.extend(amount.to_le_bytes());
    data.push(details.decimals);
    if *program == TOKEN_2022 {
        data.extend(fee.to_le_bytes());
    }
    let transfer = Instruction {
        program_id: *program,
        data,
        accounts: vec![
            meta(source, false, true),
            meta(*mint, false, false),
            meta(destination, false, true),
            meta(*vault, true, false),
        ],
    };
    Ok(TokenTransfer {
        setup: create_ata(sponsor, recipient, mint, program)?,
        transfer,
        fee,
        missing,
    })
}

fn held_elsewhere(reader: &dyn Reader, vault: &Pubkey, mint: &Pubkey) -> Result<(), Error> {
    let response = reader
        .rpc(
            "getTokenAccountsByOwner",
            json!([vault.to_string(), {"mint": mint.to_string()},
                   {"encoding": "base64", "dataSlice": {"offset": 0, "length": 72}, "commitment": "confirmed"}]),
        )
        .or_else(|error| match reader.account(mint)? {
            Some(account) if account.owner == TOKEN || account.owner == TOKEN_2022 => Err(error),
            _ => Err(refused(format!("{mint} is not a token mint."))),
        })?;
    let entries = response
        .get("value")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            refused("Could not read the network response. Check the network and try again.")
        })?;
    for entry in entries {
        let token = [TOKEN, TOKEN_2022]
            .iter()
            .find_map(|program| parse_entry(entry, program, vault))
            .ok_or_else(|| {
                refused("Could not read the network response. Check the network and try again.")
            })?;
        let associated = token.address == associated_address(vault, mint, &token.token_program)?;
        if token.mint == *mint && !associated {
            return Err(refused(format!(
                "This token is held in a token account that this command does not send from: {}.",
                token.address
            )));
        }
    }
    Err(refused(NOT_HELD))
}

/// A checked close of the vault's associated token account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TokenClose {
    /// The close instruction, returning the lamports to the vault.
    pub instruction: Instruction,
    /// The token account closed.
    pub address: Pubkey,
    /// Lamports the account holds.
    pub lamports: u64,
    /// True for a wrapped SOL account.
    pub native: bool,
}

/// Checks that the vault's associated account for a mint can be closed and builds the close.
pub fn prepare_close(
    reader: &dyn Reader,
    vault: &Pubkey,
    mint: &Pubkey,
) -> Result<TokenClose, Error> {
    let mut refusal = None;
    for program in [TOKEN, TOKEN_2022] {
        let address = associated_address(vault, mint, &program)?;
        if let Some(account) = reader.account(&address)? {
            if account.owner == program {
                match close_account(&account, address, &program, mint, vault) {
                    Ok(close) => return Ok(close),
                    Err(error) => {
                        refusal.get_or_insert(error);
                    }
                }
            }
        }
    }
    if let Some(error) = refusal {
        return Err(error);
    }
    held_elsewhere(reader, vault, mint)?;
    unreachable!("held_elsewhere always refuses")
}

fn close_account(
    account: &basalt_base::Account,
    address: Pubkey,
    program: &Pubkey,
    mint: &Pubkey,
    vault: &Pubkey,
) -> Result<TokenClose, Error> {
    let extensions = token_account(Some(account), program, mint, vault, 0, true)?;
    let raw = &account.data;
    let native = u32_at(raw, 109) != 0;
    if !native && u64_at(raw, 64) != 0 {
        return Err(refused(
            "This token account still holds tokens. Send them before closing it.",
        ));
    }
    if u32_at(raw, 129) != 0 && raw[133..165] != vault.0 {
        return Err(refused(
            "Another address controls closing this token account, so the wallet cannot close it.",
        ));
    }
    if extensions.get(&2).is_some_and(|v| any(v)) || extensions.get(&17).is_some_and(|v| any(v)) {
        return Err(refused(
            "This token account holds withheld token fees. Harvest them before closing it.",
        ));
    }
    if extensions.get(&5).is_some_and(|v| any(&v[33..225])) {
        return Err(refused(
            "This token account holds confidential balances. Empty them before closing it.",
        ));
    }
    Ok(TokenClose {
        instruction: Instruction {
            program_id: *program,
            data: vec![9],
            accounts: vec![
                meta(address, false, true),
                meta(*vault, true, true),
                meta(*vault, true, true),
            ],
        },
        address,
        lamports: account.lamports,
        native,
    })
}

/// Checks a Metaplex Core asset held by the vault and builds its transfer to the recipient.
pub fn prepare_core(
    reader: &dyn Reader,
    vault: &Pubkey,
    sponsor: &Pubkey,
    asset: &Pubkey,
    recipient: &Pubkey,
    collection: Option<Pubkey>,
) -> Result<Instruction, Error> {
    let account = match reader.account(asset)? {
        Some(account) if account.owner == MPL_CORE => account,
        _ => return Err(refused(format!("{asset} is not a Metaplex Core asset."))),
    };
    let raw = &account.data;
    if raw.len() < 34 || raw[0] != 1 || raw[1..33] != vault.0 {
        return Err(refused("This Core asset is not held by the wallet."));
    }
    let authority = raw[33];
    if authority > 2 {
        return Err(refused("This Core asset cannot be read by basalt."));
    }
    let mut pos = 34 + if authority != 0 { 32 } else { 0 };
    if raw.len() < pos {
        return Err(refused("This Core asset cannot be read by basalt."));
    }
    let expected = (authority == 2).then(|| Pubkey(raw[34..66].try_into().unwrap()));
    let collection = match collection {
        None => expected,
        Some(given) if Some(given) == expected => expected,
        Some(_) => {
            return Err(refused(
                "This asset is not in that collection. Leave --collection out.",
            ))
        }
    };
    for _ in 0..2 {
        if raw.len() < pos + 4 {
            return Err(refused("This Core asset cannot be read by basalt."));
        }
        let size = u32_at(raw, pos) as usize;
        pos += 4;
        if raw.len() < pos + size {
            return Err(refused("This Core asset cannot be read by basalt."));
        }
        if core::str::from_utf8(&raw[pos..pos + size]).is_err() {
            return Err(refused("This Core asset cannot be read by basalt."));
        }
        pos += size;
    }
    if raw.len() <= pos || raw[pos] > 1 || raw.len() < pos + 1 + 8 * raw[pos] as usize {
        return Err(refused("This Core asset cannot be read by basalt."));
    }
    if let Some(group) = &collection {
        match reader.account(group)? {
            Some(found) if found.owner == MPL_CORE && found.data.first() == Some(&5) => {}
            _ => {
                return Err(refused(
                    "The collection of this Core asset cannot be read. Check --collection.",
                ))
            }
        }
    }
    if [*vault, *sponsor, *asset, SYSTEM, MPL_CORE].contains(recipient)
        || sponsor == vault
        || sponsor == asset
    {
        return Err(refused(
            "Choose a recipient other than the wallet and the fee address.",
        ));
    }
    Ok(Instruction {
        program_id: MPL_CORE,
        data: vec![14, 0],
        accounts: vec![
            meta(*asset, false, true),
            meta(collection.unwrap_or(MPL_CORE), false, false),
            meta(*sponsor, true, true),
            meta(*vault, true, false),
            meta(*recipient, false, false),
            meta(SYSTEM, false, false),
            meta(MPL_CORE, false, false),
        ],
    })
}

/// One token account of the vault, as listed by `list_tokens`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TokenEntry {
    /// Token account address.
    pub address: Pubkey,
    /// Token program owning the account.
    pub token_program: Pubkey,
    /// Mint of the token.
    pub mint: Pubkey,
    /// True when the account is the vault's associated account.
    pub associated: bool,
    /// Balance in base units.
    pub amount: u64,
    /// Decimal places of the token, read from the mint by `describe`.
    pub decimals: u8,
    /// True when the mint carries the scaled amount or interest extension.
    pub scaled: bool,
    /// True when a listing could not read the mint: decimals and scaling are unknown.
    pub unread: bool,
}

/// Most token accounts one listing call can return.
pub const LISTING_LIMIT: usize = 20_000;

/// The vault's token accounts: those with a balance by mint, the empty ones, or a count past the limit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Listing {
    /// Accounts with a balance, ordered by mint then address.
    pub tokens: Vec<TokenEntry>,
    /// Accounts with a zero balance, in the same order.
    pub empty: Vec<TokenEntry>,
    /// Number of accounts seen when one call returned more than `LISTING_LIMIT`.
    pub over: Option<usize>,
}

/// The text shown when a wallet has more token accounts than one listing can hold.
pub fn over_limit_text(count: usize) -> String {
    format!(
        "This wallet has more token accounts than Basalt can list ({count}+). Send by mint address: basalt send AMOUNT MINT RECIPIENT."
    )
}

fn parse_entry(entry: &Value, program: &Pubkey, vault: &Pubkey) -> Option<TokenEntry> {
    use base64::{engine::general_purpose::STANDARD, Engine};
    let address: Pubkey = entry.get("pubkey")?.as_str()?.parse().ok()?;
    let account = entry.get("account")?;
    let data = account.get("data")?.as_array()?;
    if data.len() != 2 || data[1] != "base64" {
        return None;
    }
    let raw = STANDARD.decode(data[0].as_str()?).ok()?;
    let ok = account.get("owner")?.as_str() == Some(&program.to_string())
        && account.get("executable")? == &Value::Bool(false)
        && raw.len() == 72
        && raw[32..64] == vault.0;
    ok.then(|| TokenEntry {
        address,
        token_program: *program,
        mint: Pubkey(raw[..32].try_into().unwrap()),
        associated: false,
        amount: u64::from_le_bytes(raw[64..72].try_into().unwrap()),
        decimals: 0,
        scaled: false,
        unread: false,
    })
}

/// Lists the vault's token accounts under both token programs, reading 72 bytes of each.
pub fn list_tokens(reader: &dyn Reader, vault: &Pubkey) -> Result<Listing, Error> {
    let mut all = Vec::new();
    let mut seen = BTreeSet::new();
    let mut count = 0;
    for program in [TOKEN, TOKEN_2022] {
        let response = reader.rpc(
            "getTokenAccountsByOwner",
            json!([vault.to_string(), {"programId": program.to_string()},
                   {"encoding": "base64", "dataSlice": {"offset": 0, "length": 72}, "commitment": "confirmed"}]),
        )?;
        let entries = response
            .get("value")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                refused("Could not read the network response. Check the network and try again.")
            })?;
        count += entries.len();
        if entries.len() > LISTING_LIMIT {
            return Ok(Listing {
                over: Some(count),
                ..Listing::default()
            });
        }
        for entry in entries {
            let mut token = parse_entry(entry, &program, vault)
                .filter(|token| seen.insert(token.address))
                .ok_or_else(|| {
                    refused("Could not read the network response. Check the network and try again.")
                })?;
            token.associated = token.address == associated_address(vault, &token.mint, &program)?;
            all.push(token);
        }
    }
    all.sort_by_key(|token| (token.mint, token.address));
    let (tokens, empty) = all.into_iter().partition(|token| token.amount > 0);
    Ok(Listing {
        tokens,
        empty,
        over: None,
    })
}

fn mint_kinds(raw: &[u8]) -> Vec<u16> {
    let mut kinds = Vec::new();
    let mut pos = 166;
    while raw.len() > 82 && pos + 4 <= raw.len() {
        let kind = u16::from_le_bytes([raw[pos], raw[pos + 1]]);
        pos += 4 + u16::from_le_bytes([raw[pos + 2], raw[pos + 3]]) as usize;
        if kind == 0 || pos > raw.len() {
            break;
        }
        kinds.push(kind);
    }
    kinds
}

/// The first bytes of each mint read for a list of tokens.
const MINT_SLICE: usize = 4096;

/// Reads the mints of these tokens, at most 100 per call, and fills their decimals and scaling.
pub fn describe(reader: &dyn Reader, tokens: &mut [TokenEntry]) -> Result<(), Error> {
    read_mints(reader, tokens, false)
}

/// As `describe` for a read-only list: a token whose mint cannot be read is marked `unread`.
pub fn describe_listing(reader: &dyn Reader, tokens: &mut [TokenEntry]) -> Result<(), Error> {
    read_mints(reader, tokens, true)
}

fn read_mints(reader: &dyn Reader, tokens: &mut [TokenEntry], listing: bool) -> Result<(), Error> {
    use base64::{engine::general_purpose::STANDARD, Engine};
    let mints: Vec<Pubkey> = tokens
        .iter()
        .map(|token| token.mint)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut facts = BTreeMap::new();
    for group in mints.chunks(100) {
        let keys: Vec<String> = group.iter().map(Pubkey::to_string).collect();
        let reply = reader.rpc(
            "getMultipleAccounts",
            json!([keys, {"encoding": "base64", "commitment": "confirmed",
                "dataSlice": {"offset": 0, "length": MINT_SLICE}}]),
        )?;
        let values = reply
            .get("value")
            .and_then(Value::as_array)
            .filter(|values| values.len() == group.len())
            .ok_or_else(|| {
                refused("Could not read the network response. Check the network and try again.")
            })?;
        for (mint, value) in group.iter().zip(values) {
            if listing && value.is_null() {
                continue;
            }
            let read = || -> Option<(Pubkey, Vec<u8>)> {
                let data = value.get("data")?.as_array()?;
                (data.len() == 2
                    && data[1] == "base64"
                    && value.get("executable")? == &Value::Bool(false))
                    .then_some(())?;
                let owner: Pubkey = value.get("owner")?.as_str()?.parse().ok()?;
                Some((owner, STANDARD.decode(data[0].as_str()?).ok()?))
            };
            let read = read();
            if listing
                && !read
                    .as_ref()
                    .is_some_and(|(_, raw)| raw.len() >= 82 && raw[45] == 1)
            {
                continue;
            }
            let (owner, raw) = read
                .ok_or_else(|| refused("A token in this wallet has a mint basalt cannot read."))?;
            if raw.len() < 82 || raw[45] != 1 {
                return Err(refused(
                    "This token mint is not open. Check the mint with basalt assets.",
                ));
            }
            let kinds = mint_kinds(&raw);
            let scaled = kinds.contains(&10) || kinds.contains(&25);
            facts.insert(*mint, (owner, raw[44], scaled));
        }
    }
    for token in tokens {
        let Some(&(owner, decimals, scaled)) = facts.get(&token.mint) else {
            token.unread = true;
            continue;
        };
        if owner != token.token_program && listing {
            token.unread = true;
            continue;
        }
        if owner != token.token_program {
            return Err(refused(
                "A token in this wallet has a mint basalt cannot read.",
            ));
        }
        token.decimals = decimals;
        token.scaled = scaled;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_extension_cut_by_the_read_is_not_present() {
        let mut raw = vec![0; 166];
        raw.extend([10, 0, 8, 0, 1, 2, 3, 4, 5, 6, 7, 8]);
        raw.extend([25, 0, 40, 0, 1, 2]);
        assert_eq!(mint_kinds(&raw), vec![10]);
        raw.truncate(170);
        assert!(mint_kinds(&raw).is_empty());
    }
    use std::time::Instant;

    struct Many(usize, Pubkey);

    impl Reader for Many {
        fn account(&self, _: &Pubkey) -> Result<Option<basalt_base::Account>, Error> {
            unreachable!()
        }
        fn rpc(&self, _: &str, params: Value) -> Result<Value, Error> {
            use base64::{engine::general_purpose::STANDARD, Engine};
            if params[1]["programId"] != TOKEN.to_string() {
                return Ok(json!({"value": []}));
            }
            let value: Vec<Value> = (0..self.0)
                .map(|at| {
                    let mut mint = [0u8; 32];
                    mint[..8].copy_from_slice(&((at * 7919) % self.0.max(1)).to_be_bytes());
                    let mut data = mint.to_vec();
                    data.extend(self.1 .0);
                    data.extend(((at % 3) as u64).to_le_bytes());
                    let mut address = [1u8; 32];
                    address[..8].copy_from_slice(&at.to_le_bytes());
                    json!({"pubkey": Pubkey(address).to_string(), "account": {"owner": TOKEN.to_string(),
                        "executable": false, "lamports": 1, "data": [STANDARD.encode(data), "base64"]}})
                })
                .collect();
            Ok(json!({ "value": value }))
        }
    }

    #[test]
    fn lists_a_thousand_accounts_in_mint_order() {
        let vault = Pubkey([9; 32]);
        let started = Instant::now();
        let listing = list_tokens(&Many(1_000, vault), &vault).unwrap();
        assert!(started.elapsed().as_secs() < 5);
        assert_eq!(listing.tokens.len() + listing.empty.len(), 1_000);
        assert_eq!(listing.empty.len(), 334);
        assert!(listing.tokens.iter().all(|t| t.amount > 0));
        assert!(listing
            .tokens
            .windows(2)
            .all(|w| (w[0].mint, w[0].address) < (w[1].mint, w[1].address)));
        assert_eq!(listing, list_tokens(&Many(1_000, vault), &vault).unwrap());
        assert_eq!(listing.over, None);
    }

    struct Mint(Value);

    impl Reader for Mint {
        fn account(&self, _: &Pubkey) -> Result<Option<basalt_base::Account>, Error> {
            unreachable!()
        }
        fn rpc(&self, _: &str, _: Value) -> Result<Value, Error> {
            Ok(json!({"value": [self.0]}))
        }
    }

    #[test]
    fn listing_keeps_a_token_whose_mint_is_missing_or_unreadable() {
        use base64::{engine::general_purpose::STANDARD, Engine};
        let vault = Pubkey([9; 32]);
        let open = |raw: &[u8], owner: Pubkey| json!({"data": [STANDARD.encode(raw), "base64"], "executable": false, "owner": owner.to_string()});
        let mut shut = vec![0; 82];
        shut[44] = 6;
        let mut good = shut.clone();
        good[45] = 1;
        for mint in [
            Value::Null,
            open(&good[..81], TOKEN),
            open(&shut, TOKEN),
            json!({"data": ["!", "base64"], "executable": false, "owner": TOKEN.to_string()}),
            open(&good, MPL_CORE),
        ] {
            let mut tokens = list_tokens(&Many(1, vault), &vault).unwrap().empty;
            assert!(describe(&Mint(mint.clone()), &mut tokens).is_err());
            describe_listing(&Mint(mint), &mut tokens).unwrap();
            assert!(tokens[0].unread && tokens[0].decimals == 0);
        }
        let mut tokens = list_tokens(&Many(1, vault), &vault).unwrap().empty;
        describe_listing(&Mint(open(&good, tokens[0].token_program)), &mut tokens).unwrap();
        assert!(!tokens[0].unread && tokens[0].decimals == 6);
    }

    #[test]
    fn stops_past_the_listing_limit() {
        let vault = Pubkey([9; 32]);
        let listing = list_tokens(&Many(LISTING_LIMIT + 1, vault), &vault).unwrap();
        assert_eq!(listing.over, Some(20_001));
        assert!(listing.tokens.is_empty() && listing.empty.is_empty());
        assert_eq!(
            over_limit_text(20_001),
            "This wallet has more token accounts than Basalt can list (20001+). Send by mint address: basalt send AMOUNT MINT RECIPIENT."
        );
        let other = Pubkey([8; 32]);
        assert!(list_tokens(&Many(3, vault), &other).is_err());
    }
}
