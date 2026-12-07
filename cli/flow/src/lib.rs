//! The send pipeline of the Basalt client: wallet state, fee budget, the three steps, burst, relay and reclaim.

pub mod pending;
pub mod stop;

use basalt_base::{Error, Instruction, Pubkey, Reader};
use basalt_keys::fee_signature;
use basalt_net::{
    check_expiry, confirmed, current_slot, fee_balance, latest_block, minimum_balance,
    read_account, read_account_at, receipt_race, send_step, settled, slot_and_height, wait, Build,
    Fault, Rpc, Step, BEHIND, BURST, EXPIRY_SLOTS, PIPELINE, RECLAIM,
};
use basalt_wire::{
    close, compile, expected_receipt, initialize, packets, priority, receipt_address,
    receipt_setup, signed_transaction, BURST_LIMITS, MAX_CU, RECEIPT_LEN, SIGNATURE_BYTES, SYSTEM,
    VAULT_SEED,
};
use ed25519_dalek::SigningKey;
use serde_json::{json, Map, Value};

const U64_LIMIT: u128 = 1 << 64;
/// The text Python prints for an interrupted prompt or send.
pub const STOPPED: &str = "Stopped. Check the last send before trying again.";
/// The text of a send stopped before any of its transactions left.
pub const NOTHING_SENT: &str = "Stopped. Nothing was sent.";
/// Owner of the sysvar accounts.
pub const SYSVAR: &str = "Sysvar1111111111111111111111111111111111111";

/// Builds the final instructions and the signed request for a receipt address and an expiry slot.
pub type BuildAction<'a> =
    dyn FnMut(&Pubkey, u64) -> Result<(Vec<Instruction>, Vec<u8>), Error> + 'a;
/// Signs a request; returns its digest and its SLH-DSA signature.
pub type Sign<'a> = dyn FnMut(&[u8]) -> Result<([u8; 32], Vec<u8>), Error> + 'a;
/// Shows the costs and may refuse.
pub type Approve<'a> = dyn FnMut(&Map<String, Value>) -> Result<(), Error> + 'a;
/// Shows one progress line.
pub type Progress<'a> = dyn FnMut(&str) + 'a;

/// A wallet account as read from the network.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vault {
    pub address: Pubkey,
    pub domain: [u8; 32],
    pub key: [u8; 32],
    pub balance: u64,
    pub nonce: u64,
    pub size: u64,
    pub head: [u8; 32],
    pub expiry: u64,
}

impl Vault {
    /// The bytes every signed request of this wallet starts with.
    pub fn scope(&self, program: &Pubkey) -> Vec<u8> {
        [&self.domain[..], &program.0, &self.address.0, &self.key].concat()
    }
}

fn invalid(text: impl Into<String>) -> Error {
    Error::Invalid(text.into())
}

/// Writes a number with comma separators.
pub fn commas(value: u128) -> String {
    let digits = value.to_string();
    let mut out = String::new();
    for (index, digit) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

fn signer(payer: &SigningKey) -> Pubkey {
    Pubkey(payer.verifying_key().to_bytes())
}

fn builder<'a>(payer: &'a SigningKey, instructions: &'a [Instruction]) -> Box<Build<'a>> {
    Box::new(move |hash, limit, fee, sign| {
        let message = compile(&signer(payer), instructions, hash, Some(limit as u32), fee)?;
        let signature = if sign {
            fee_signature(payer, &message.bytes)
        } else {
            [0; 64]
        };
        Ok((
            signed_transaction(&message, &[signature])?,
            bs58::encode(signature).into_string(),
        ))
    })
}

fn step(
    rpc: &Rpc,
    label: &str,
    payer: &SigningKey,
    instructions: &[Instruction],
    price: u64,
    options: Step,
) -> Result<String, Fault> {
    let build = &mut *builder(payer, instructions);
    send_step(rpc, label, build, price, options)
}

/// Sends one transaction signed by the fee key alone and waits for its confirmation.
pub fn submit(
    rpc: &Rpc,
    label: &str,
    instructions: &[Instruction],
    payer: &SigningKey,
    price: u64,
) -> Result<String, Fault> {
    let build = &mut *builder(payer, instructions);
    basalt_net::submit(rpc, label, build, price)
}

/// Simulates the token or asset call at top level before anything is signed.
pub fn dry_run(rpc: &Rpc, payer: &Pubkey, instructions: &[Instruction]) -> Result<(), Fault> {
    basalt_net::dry_run(rpc, &basalt_wire::try_unsigned(payer, instructions)?)
}

fn failed(label: &str, signature: &str, failure: &Value) -> Fault {
    Fault::Refused {
        text: format!("{label} failed. Check {signature} before retrying."),
        failure: failure.clone(),
    }
}

/// Reads a wallet account and checks it belongs to this key and network.
pub fn vault_state<R: Reader + ?Sized>(
    rpc: &R,
    program: &Pubkey,
    domain: &[u8; 32],
    key: &[u8; 32],
    vault: &Pubkey,
) -> Result<Vault, Error> {
    if key.iter().all(|byte| *byte == 0) {
        return Err(invalid("expected a nonzero 32-byte PQ public key"));
    }
    let (expected, _) = Pubkey::find_program_address(&[VAULT_SEED, domain, key], program)
        .ok_or_else(|| invalid("These seeds give no vault address."))?;
    if *vault != expected {
        return Err(invalid(
            "vault address does not match the deployment domain and PQ public key",
        ));
    }
    vault_from(read_account(rpc, vault)?, program, domain, key, vault)
}

/// The wallet described by an account read at its address.
fn vault_from(
    account: Option<basalt_base::Account>,
    program: &Pubkey,
    domain: &[u8; 32],
    key: &[u8; 32],
    vault: &Pubkey,
) -> Result<Vault, Error> {
    let (_, bump) = Pubkey::find_program_address(&[VAULT_SEED, domain, key], program)
        .ok_or_else(|| invalid("These seeds give no vault address."))?;
    let empty = |balance| Vault {
        address: *vault,
        domain: *domain,
        key: *key,
        balance,
        nonce: 0,
        size: 0,
        head: [0; 32],
        expiry: 0,
    };
    let Some(account) = account else {
        return Ok(empty(0));
    };
    let state = &account.data;
    if account.owner == SYSTEM && state.is_empty() {
        return Ok(empty(account.lamports));
    }
    let prefix = [&b"QKEEPV01"[..], domain, key].concat();
    if account.owner != *program
        || !matches!(state.len(), 81 | 121)
        || !state.starts_with(&prefix)
        || state[80] != bump
    {
        return Err(invalid(
            "The wallet account does not match this key and network. Check --key and the network.",
        ));
    }
    let word = |at: usize| u64::from_le_bytes(state[at..at + 8].try_into().unwrap());
    let mut vault = Vault {
        balance: account.lamports,
        nonce: word(72),
        size: state.len() as u64,
        ..empty(0)
    };
    if state.len() == 121 {
        vault.head.copy_from_slice(&state[81..113]);
        vault.expiry = word(113);
    }
    Ok(vault)
}

/// Reads the wallet stored at an address.
pub fn stored_vault<R: Reader + ?Sized>(
    rpc: &R,
    program: &Pubkey,
    address: &Pubkey,
) -> Result<Vault, Error> {
    match read_account(rpc, address)? {
        Some(account)
            if account.owner == *program
                && account.data.starts_with(b"QKEEPV01")
                && account.data.len() >= 81 =>
        {
            let domain = account.data[8..40].try_into().unwrap();
            let key = account.data[40..72].try_into().unwrap();
            vault_state(rpc, program, &domain, &key, address)
        }
        _ => Err(invalid(
            "No Basalt wallet is stored at that address on this network. Check --wallet.",
        )),
    }
}

/// Whether the receipt is already the program's, and the lamports it holds.
pub fn receipt_state<R: Reader + ?Sized>(
    rpc: &R,
    address: &Pubkey,
    program: &Pubkey,
) -> Result<(bool, u64), Error> {
    let Some(account) = read_account(rpc, address)? else {
        return Ok((false, 0));
    };
    if account.owner == SYSTEM && account.data.is_empty() && account.lamports > 0 {
        return Ok((false, account.lamports));
    }
    if account.owner != *program
        || account.data.len() != RECEIPT_LEN as usize
        || account.data[0] > 8
        || account.lamports == 0
    {
        return Err(invalid(
            "The temporary account is occupied. Check earlier sends before retrying.",
        ));
    }
    Ok((true, account.lamports))
}

/// Returns the rent from an interrupted send.
pub fn reclaim(
    rpc: &Rpc,
    program: &Pubkey,
    payer: &SigningKey,
    vault: &Pubkey,
    nonce: u64,
    approve: &mut Approve,
    price: u64,
) -> Result<Value, Error> {
    let sponsor = signer(payer);
    let (seed, address) = receipt_address(&payer.to_bytes(), &sponsor, vault, nonce, program);
    let rent = match read_account(rpc, &address)? {
        Some(account)
            if account.owner == *program
                && account.lamports > 0
                && !account.data.starts_with(b"QKEEPV01") =>
        {
            account.lamports
        }
        _ => return Ok(json!({"receipt": address.to_string(), "refunded_lamports": 0})),
    };
    let mut quote = fee_quote(rpc, &sponsor, 1, price)?;
    for (name, value) in [
        ("receipt_refund", rent),
        ("receipt_top_up", 0),
        ("vault_rent", 0),
        ("vault_top_up", 0),
        ("new_account_rent", 0),
    ] {
        quote.insert(name.into(), json!(value));
    }
    approve(&quote)?;
    let instructions = [close(program, &sponsor, &address, seed.as_bytes())?];
    let signature = submit(rpc, "reclaim rent", &instructions, payer, price)?;
    if let Some((path, _)) = pending::place(vault) {
        let _ = pending::drop(&path, nonce, None);
    }
    let refunded = settled(rpc, &signature, &sponsor, true);
    Ok(
        json!({"receipt": address.to_string(), "refunded_lamports": refunded.unwrap_or(rent),
              "settled": refunded.is_some(), "signature": signature}),
    )
}

/// Network fees of `count` transactions, the largest priority fee, the fee address balance and the reserve it must keep.
pub fn fee_quote<R: Reader + ?Sized>(
    rpc: &R,
    payer: &Pubkey,
    count: u64,
    price: u64,
) -> Result<Map<String, Value>, Error> {
    let base = basalt_net::base_fee(rpc, |hash| Ok(compile(payer, &[], hash, None, 0)?.bytes))?
        as u128
        * count as u128;
    let maximum = priority(MAX_CU, price) * count as u128;
    if base + maximum >= U64_LIMIT {
        return Err(invalid("The priority fee is too large."));
    }
    let balance = fee_balance(rpc, payer)?;
    let reserve = minimum_balance(rpc, 0)?;
    let json = json!({"fees": base as u64, "priority_max": maximum as u64, "fee_address": payer.to_string(),
                      "fee_balance": balance, "fee_reserve": reserve});
    Ok(json.as_object().unwrap().clone())
}

fn number(map: &Map<String, Value>, name: &str) -> u128 {
    map[name].as_u64().unwrap_or_default() as u128
}

/// What the fee address must hold for one send, and how many sends its balance covers.
pub fn fee_budget<R: Reader + ?Sized>(
    rpc: &R,
    payer: &Pubkey,
) -> Result<Map<String, Value>, Error> {
    let mut quote = fee_quote(rpc, payer, 3, 0)?;
    let (fees, reserve, balance) = (
        number(&quote, "fees"),
        number(&quote, "fee_reserve"),
        number(&quote, "fee_balance"),
    );
    let rent = minimum_balance(rpc, RECEIPT_LEN)? as u128;
    quote.insert("receipt_rent".into(), json!(rent as u64));
    let minimum = u64::try_from(fees + rent + reserve)
        .map_err(|_| invalid("Could not read the network fee. Try again."))?;
    quote.insert("minimum".into(), json!(minimum));
    quote.insert(
        "sends".into(),
        json!(balance.saturating_sub(rent + reserve) / fees),
    );
    Ok(quote)
}

/// Refuses when the fee address holds less than `minimum`.
pub fn check_fee_funds(balance: u128, minimum: u128) -> Result<(), Error> {
    if balance < minimum {
        return Err(invalid(format!(
            "Add {} lamports to the fee address, then run the command again.",
            commas(minimum - balance)
        )));
    }
    Ok(())
}

/// Sends step 1, then step 2 once step 1 is processed (or confirmed), sending step 2 again if it ran on a stale state.
#[allow(clippy::too_many_arguments)]
pub fn steps_one_two(
    rpc: &Rpc,
    first: &[Instruction],
    second: &[Instruction],
    payer: &SigningKey,
    price: u64,
    progress: &mut Progress,
    receipt: &(Pubkey, Vec<u8>),
    expiry: u64,
    retry_cost: u128,
    paid: &mut Vec<String>,
    fee: u128,
    pipeline: bool,
) -> Result<(String, String), Fault> {
    progress("1/3 Starting the send");
    stop::leaving(0);
    let one = step(rpc, "step 1", payer, first, price, Step::default())?;
    let state = wait(rpc, std::slice::from_ref(&one), pipeline)?.remove(0);
    if !state["err"].is_null() {
        confirmed(rpc, &one, "step 1")?;
    }
    progress("2/3 Checking the send");
    check_expiry(rpc, expiry)?;
    let fast = pipeline && state["confirmationStatus"] == "processed";
    let mut two = None;
    let attempt = (|| {
        let options = Step {
            commitment: if fast { "processed" } else { "confirmed" },
            min_slot: if fast { state["slot"].as_u64() } else { None },
            receipt: Some(receipt.clone()),
            ..Step::default()
        };
        let sent = step(rpc, "step 2", payer, second, price, options)?;
        two = Some(sent.clone());
        let states = wait(rpc, &[one.clone(), sent.clone()], false)?;
        if !states[0]["err"].is_null() {
            return Err(failed("Step 1", &one, &states[0]["err"]));
        }
        if !states[1]["err"].is_null() {
            return Err(failed("Step 2", &sent, &states[1]["err"]));
        }
        Ok(sent)
    })();
    match attempt {
        Ok(sent) => Ok((one, sent)),
        Err(Fault::Refused { failure, .. }) if fast && failure == receipt_race() => {
            if let Some(sent) = &two {
                paid.push(sent.clone());
                stop::paid(paid);
            }
            confirmed(rpc, &one, "step 1")?;
            check_expiry(rpc, expiry)?;
            check_fee_funds(fee_balance(rpc, &signer(payer))? as u128, retry_cost)?;
            if two.is_some() {
                let up_to = if price > 0 { "up to " } else { "" };
                progress(&format!(
                    "Sending step 2 again, {up_to}{} lamports more in fees",
                    commas(fee)
                ));
            }
            let options = Step {
                receipt: Some(receipt.clone()),
                ..Step::default()
            };
            let sent = step(rpc, "step 2", payer, second, price, options)?;
            confirmed(rpc, &sent, "step 2")?;
            Ok((one, sent))
        }
        Err(error) => Err(error),
    }
}

/// Reads the blockhash the next transactions use and records it in the pending send file.
pub type Mark<'a> = dyn FnMut(&Rpc) -> Result<[u8; 32], Error> + 'a;

/// Sends the three steps back to back; they usually run in order, and a step that ran too early is sent again.
#[allow(clippy::too_many_arguments)]
pub fn burst(
    rpc: &Rpc,
    first: &[Instruction],
    second: &[Instruction],
    third: &[Instruction],
    payer: &SigningKey,
    progress: &mut Progress,
    receipt: &(Pubkey, Vec<u8>),
    expiry: u64,
    reserve: u128,
    fee: u128,
    paid: &mut Vec<String>,
    mark: &mut Mark,
) -> Result<[String; 3], Fault> {
    progress("Sending");
    let hash = Some(mark(rpc)?);
    let at = |limit: Option<u32>| Step {
        blockhash: hash,
        limit: limit.map(u64::from),
        ..Step::default()
    };
    stop::leaving(0);
    let one = step(rpc, "step 1", payer, first, 0, at(None))?;
    let mut two = step(rpc, "step 2", payer, second, 0, at(Some(BURST_LIMITS.0)))?;
    stop::leaving(1);
    let three = step(rpc, "step 3", payer, third, 0, at(Some(BURST_LIMITS.1)))?;
    let states = wait(rpc, &[one.clone(), two.clone(), three.clone()], false)?;
    let failures: Vec<&Value> = states.iter().map(|state| &state["err"]).collect();
    if failures[2].is_null() {
        return Ok([one, two, three]);
    }
    for (signature, failure) in [&two, &three].into_iter().zip(&failures[1..]) {
        if !failure.is_null() {
            paid.push(signature.clone());
        }
    }
    if !paid.is_empty() {
        stop::paid(paid);
    }
    if !failures[0].is_null() {
        return Err(failed("Step 1", &one, failures[0]));
    }
    check_expiry(rpc, expiry)?;
    let more = paid.len() as u128 * fee;
    check_fee_funds(fee_balance(rpc, &signer(payer))? as u128, reserve + more)?;
    let which = if paid.len() == 1 { "3" } else { "2 and 3" };
    progress(&format!(
        "Sending step {which} again, {} lamports more in fees",
        commas(more)
    ));
    let hash = Some(mark(rpc)?);
    if !failures[1].is_null() {
        let options = Step {
            receipt: Some(receipt.clone()),
            blockhash: hash,
            ..Step::default()
        };
        two = step(rpc, "step 2", payer, second, 0, options)?;
        confirmed(rpc, &two, "step 2")?;
        check_expiry(rpc, expiry)?;
    }
    let options = Step {
        blockhash: hash,
        ..Step::default()
    };
    let three = step(rpc, "step 3", payer, third, 0, options)?;
    confirmed(rpc, &three, "step 3")?;
    Ok([one, two, three])
}

/// Relays one signed wallet request in three steps; the fee key pays and holds the deposit.
#[allow(clippy::too_many_arguments)]
pub fn relay(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    build: &mut BuildAction,
    sign: &mut Sign,
    approve: &mut Approve,
    progress: &mut Progress,
    price: u64,
    expiry: Option<u64>,
    new_account_rent: u64,
) -> Result<Value, Error> {
    relay_timed(
        rpc,
        program,
        wallet,
        payer,
        build,
        sign,
        approve,
        progress,
        price,
        expiry,
        new_account_rent,
        PIPELINE,
        BURST,
    )
}

/// Seconds the client keeps watching after an unknown outcome.
pub const WATCH_SECONDS: f64 = 90.0;
/// Seconds between two reads while watching.
pub const WATCH_INTERVAL: f64 = 2.0;
/// Failed reads in a row after which a watch stops.
pub const WATCH_FAILS: u32 = 10;
/// A pending send file whose last slot is further ahead of the network than this is not one.
pub const SLOTS_AHEAD: u64 = 100_000_000;
/// A pending send file whose last block height is further ahead of the network than this is not one.
pub const HEIGHTS_AHEAD: u64 = 1_000;

fn used(nonce: u64) -> String {
    format!(
        "Request {nonce} of this wallet was used by an earlier attempt or another transaction. Check the balances before sending again."
    )
}

fn went_through(nonce: u64) -> String {
    format!(
        "The earlier send of this wallet went through (request {nonce}). Check the balances before sending again."
    )
}

fn reclaim_command(wallet: &Vault) -> String {
    format!("{RECLAIM} {} {}", wallet.address, wallet.nonce)
}

fn did_not_leave(wallet: &Vault) -> String {
    format!(
        "Stopped. The send did not leave. Take back its deposit with: {}",
        reclaim_command(wallet)
    )
}

fn may_go_through(wallet: &Vault, slot: u64) -> String {
    format!(
        "Stopped. The send may still go through until slot {slot}: check the balances before sending again. If it did not go through, take back its deposit with: {}",
        reclaim_command(wallet)
    )
}

fn reclaim_line(wallet: &Vault) -> String {
    format!(
        " To take back its deposit: {RECLAIM} {} {}",
        wallet.address, wallet.nonce
    )
}

/// The text for a request number that moved, with the reclaim command while its temporary account remains.
fn used_here(rpc: &Rpc, program: &Pubkey, payer: &SigningKey, wallet: &Vault) -> Error {
    let mut text = used(wallet.nonce);
    let (_, address) = receipt_address(
        &payer.to_bytes(),
        &signer(payer),
        &wallet.address,
        wallet.nonce,
        program,
    );
    if matches!(receipt_state(rpc, &address, program), Ok((true, _))) {
        text += &reclaim_line(wallet);
    }
    Error::Refused(text)
}

fn nonce_now(rpc: &Rpc, program: &Pubkey, wallet: &Vault) -> Result<u64, Error> {
    caught_up(rpc, program, wallet, None)
}

/// True when a wallet read is older than the wallet this send was built on: a lower request number, or no account where there was one.
fn behind(now: &Vault, built: &Vault) -> bool {
    now.nonce < built.nonce || (built.size != 0 && now.size == 0)
}

/// The wallet's request number from a read not behind the wallet this send was built on, and not older than `slot` when given.
fn caught_up(rpc: &Rpc, program: &Pubkey, wallet: &Vault, slot: Option<u64>) -> Result<u64, Error> {
    let mut left = basalt_net::BEHIND_READS;
    let mut read: fn(&Rpc, &Pubkey) -> _ = read_account_at;
    loop {
        let (account, at) = read(rpc, &wallet.address)?;
        if slot.is_none_or(|slot| at.is_some_and(|at| at >= slot)) {
            let now = vault_from(
                account,
                program,
                &wallet.domain,
                &wallet.key,
                &wallet.address,
            )?;
            if !behind(&now, wallet) {
                return Ok(now.nonce);
            }
        }
        if left == 0 {
            return Err(Error::Rpc(BEHIND.into()));
        }
        left -= 1;
        read = basalt_net::read_account_fresh_at;
        std::thread::sleep(basalt_net::BEHIND_PAUSE);
    }
}

/// The confirmed slot, the block height and the wallet's request number, from a wallet read not older than that slot.
fn observe(rpc: &Rpc, program: &Pubkey, wallet: &Vault) -> Result<(u64, u64, u64), Error> {
    let (slot, height) = slot_and_height(rpc)?;
    Ok((slot, height, caught_up(rpc, program, wallet, Some(slot))?))
}

/// What a watch after an unknown outcome saw.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    Used,
    SlotPassed,
    HeightPassed,
}

/// After an unknown outcome: the request number moved, its last slot passed, or the last block height of its blockhash passed.
fn watch(rpc: &Rpc, program: &Pubkey, wallet: &Vault, expires: u64, height: u64) -> Option<Seen> {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs_f64(WATCH_SECONDS);
    let mut fails = 0;
    loop {
        match observe(rpc, program, wallet) {
            Ok((_, _, nonce)) if nonce != wallet.nonce => return Some(Seen::Used),
            Ok((slot, _, _)) if slot > expires => return Some(Seen::SlotPassed),
            Ok((_, now, _)) if now > height => return Some(Seen::HeightPassed),
            Ok(_) => fails = 0,
            Err(_) => fails += 1,
        }
        if std::time::Instant::now() >= deadline || fails >= WATCH_FAILS {
            return None;
        }
        std::thread::sleep(std::time::Duration::from_secs_f64(WATCH_INTERVAL));
    }
}

/// Waits while an earlier send of this wallet can still land: until its last slot or the last block height of its blockhash passes, or until its request is used.
fn wait_pending(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    progress: &mut Progress,
) -> Result<(), Error> {
    let Some((path, network)) = pending::place(&wallet.address) else {
        return Ok(());
    };
    let Some(found) = pending::read(&path)? else {
        return Ok(());
    };
    if (found.wallet.as_str(), found.network.as_str())
        != (wallet.address.to_string().as_str(), network.as_str())
    {
        return Ok(());
    }
    let deadline =
        std::time::Instant::now() + std::time::Duration::from_secs_f64(2.0 * WATCH_SECONDS);
    let (mut fails, mut told) = (0, false);
    loop {
        match observe(rpc, program, wallet) {
            Ok((slot, height, nonce)) => {
                if found.last_slot > slot.saturating_add(SLOTS_AHEAD)
                    || found.last_block_height > height.saturating_add(HEIGHTS_AHEAD)
                {
                    return Err(pending::not_pending(&path));
                }
                if nonce < found.request {
                    return Err(Error::Rpc(BEHIND.into()));
                }
                let over = nonce > found.request
                    || slot > found.last_slot
                    || height > found.last_block_height;
                if over {
                    pending::drop(&path, found.request, Some(found.last_slot))?;
                    if nonce > found.request {
                        return Err(Error::Refused(went_through(found.request)));
                    }
                    return Ok(());
                }
                fails = 0;
                if !told {
                    progress(&format!(
                        "An earlier send of request {} of this wallet can still land until block height {}. Waiting.",
                        found.request, found.last_block_height
                    ));
                    told = true;
                }
            }
            Err(_) => fails += 1,
        }
        if fails >= WATCH_FAILS || std::time::Instant::now() >= deadline {
            return Err(Error::Rpc(format!(
                "The endpoint does not answer, so nothing was signed and the pending send of request {} is kept: run the command again in a moment, or use another endpoint with --rpc.",
                found.request
            )));
        }
        std::thread::sleep(std::time::Duration::from_secs_f64(WATCH_INTERVAL));
    }
}

/// Where one attempt of a send stands when it stops.
#[derive(Default)]
struct Attempt {
    expires: Option<u64>,
    deposit: bool,
    signed: bool,
    owned: bool,
    height: Option<u64>,
    sent: Vec<String>,
    done: Option<(Option<String>, Pubkey, Map<String, Value>)>,
}

/// The result of a send whose three steps are confirmed.
fn sent_result(
    closed: &Option<String>,
    steps: &[String],
    paid: &[String],
    receipt: &Pubkey,
    nonce: u64,
    slot: u64,
    cost: &Map<String, Value>,
) -> Value {
    let transactions: Vec<&String> = closed.iter().chain(steps).collect();
    json!({"signature": steps[2], "transactions": transactions, "failed_transactions": paid,
          "receipt": receipt.to_string(), "nonce": nonce + 1, "expiry_slot": slot, "cost": cost})
}

/// `relay` with the timing switches given.
#[allow(clippy::too_many_arguments)]
pub fn relay_timed(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    build: &mut BuildAction,
    sign: &mut Sign,
    approve: &mut Approve,
    progress: &mut Progress,
    price: u64,
    expiry: Option<u64>,
    new_account_rent: u64,
    pipeline: bool,
    burst_on: bool,
) -> Result<Value, Error> {
    if wallet.nonce == u64::MAX {
        return Err(invalid("This wallet cannot make any more requests."));
    }
    stop::on_stop(NOTHING_SENT);
    let result = (|| {
        wait_pending(rpc, program, wallet, progress)?;
        let place = pending::place(&wallet.address).map(|(path, _)| path);
        let mut paid = Vec::new();
        let mut retry = false;
        loop {
            let mut state = Attempt {
                expires: expiry,
                ..Attempt::default()
            };
            let fault = match attempt(
                rpc,
                program,
                wallet,
                payer,
                build,
                sign,
                approve,
                progress,
                price,
                expiry,
                new_account_rent,
                pipeline,
                burst_on,
                &mut paid,
                place.as_deref(),
                &mut state,
            ) {
                Ok(result) => return Ok(result),
                Err(fault) => fault,
            };
            if !state.deposit {
                return Err(fault.into());
            }
            let error: Error = fault.into();
            let text = error.to_string();
            if !retry
                && !state.owned
                && matches!(error, Error::Refused(_))
                && (text.starts_with("The network refused step 1")
                    || text.starts_with("Step 1 failed"))
                && earlier_holds(rpc, program, payer, wallet)
            {
                retry = true;
                progress("An earlier attempt of this request holds its temporary account");
                continue;
            }
            return failure(
                rpc,
                program,
                wallet,
                payer,
                progress,
                &paid,
                place.as_deref(),
                &state,
                error,
            );
        }
    })();
    stop::clear();
    result
}

/// True when the request number is unchanged and the temporary account of this request is the program's.
fn earlier_holds(rpc: &Rpc, program: &Pubkey, payer: &SigningKey, wallet: &Vault) -> bool {
    let (_, address) = receipt_address(
        &payer.to_bytes(),
        &signer(payer),
        &wallet.address,
        wallet.nonce,
        program,
    );
    nonce_now(rpc, program, wallet).is_ok_and(|nonce| nonce == wallet.nonce)
        && matches!(receipt_state(rpc, &address, program), Ok((true, _)))
}

/// The signatures an attempt sent, then those an unknown outcome names.
fn sent_signatures(sent: &[String], text: &str) -> Vec<String> {
    let mut all = sent.to_vec();
    let named = text
        .split_once("Check ")
        .and_then(|(_, rest)| rest.split_once(" before retrying"))
        .map_or("", |(named, _)| named);
    for signature in named.split(" and ").filter(|s| !s.is_empty()) {
        if !all.iter().any(|known| known == signature) {
            all.push(signature.to_string());
        }
    }
    all
}

/// True when the network's history holds the transaction confirmed without error.
fn landed(rpc: &Rpc, signature: &str) -> bool {
    rpc.rpc(
        "getSignatureStatuses",
        json!([[signature], {"searchTransactionHistory": true}]),
    )
    .ok()
    .and_then(|reply| reply.get("value")?.get(0).cloned())
    .is_some_and(|status| {
        status.get("err").is_some_and(Value::is_null)
            && matches!(
                status.get("confirmationStatus").and_then(Value::as_str),
                Some("confirmed" | "finalized")
            )
    })
}

/// The text with which a send that took a deposit stops, or its result when the watch shows it completed.
#[allow(clippy::too_many_arguments)]
fn failure(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    progress: &mut Progress,
    paid: &[String],
    place: Option<&std::path::Path>,
    state: &Attempt,
    error: Error,
) -> Result<Value, Error> {
    let mut recover = match state.expires {
        Some(slot) => format!("This request cannot complete after slot {slot}."),
        None => "No expiry slot was chosen for this request yet.".into(),
    };
    recover += &reclaim_line(wallet);
    if !paid.is_empty() {
        recover += &format!(" Earlier attempts paid a fee: {}.", paid.join(" "));
    }
    let mut text = error.to_string();
    let unknown =
        text.is_empty() || text.starts_with("Outcome unknown") || text.starts_with("Solana RPC");
    let slot = state.expires.unwrap_or(0);
    let (mut outcome, mut kept) = (None, false);
    if state.signed {
        outcome = if unknown {
            progress(&format!("No answer yet. Watching until slot {slot}."));
            watch(rpc, program, wallet, slot, state.height.unwrap_or(u64::MAX))
        } else {
            match nonce_now(rpc, program, wallet) {
                Ok(nonce) => (nonce != wallet.nonce).then_some(Seen::Used),
                Err(error) => {
                    kept = matches!(&error, Error::Rpc(text) if text == BEHIND);
                    None
                }
            }
        };
    }
    if (outcome.is_some() || !unknown || !state.signed) && !kept {
        if let (Some(path), Some(slot)) = (place, state.expires) {
            let _ = pending::drop(path, wallet.nonce, Some(slot));
        }
    }
    let sent = sent_signatures(&state.sent, &text);
    match outcome {
        Some(Seen::Used) if unknown && sent.len() == 3 => {
            if let Some((closed, receipt, cost)) = &state.done {
                if landed(rpc, &sent[2]) {
                    return Ok(sent_result(
                        closed,
                        &sent,
                        paid,
                        receipt,
                        wallet.nonce,
                        slot,
                        cost,
                    ));
                }
            }
            return Err(Error::Refused(format!(
                "Request {} of this wallet was used while this send was in flight: it most likely completed. Check balances with basalt assets before sending again. Transactions: {}.",
                wallet.nonce,
                sent.join(" ")
            )));
        }
        Some(Seen::Used) => return Err(used_here(rpc, program, payer, wallet)),
        Some(seen) => {
            text = if seen == Seen::SlotPassed {
                format!(
                    "Not sent: slot {slot} has passed and request {} of this wallet was not used, so this request can no longer act.",
                    wallet.nonce
                )
            } else {
                format!(
                    "Not sent: request {} of this wallet was not used and the transactions of this send can no longer land.",
                    wallet.nonce
                )
            };
            recover = recover[recover.find("To take back").unwrap_or(0)..].to_string();
        }
        None if text.is_empty() || text.starts_with("Solana RPC") => {
            return Err(invalid(format!(
                "Could not read the network response. {recover}"
            )));
        }
        None => {}
    }
    let text = format!("{text} {recover}");
    Err(match error {
        Error::Refused(_) => Error::Refused(text),
        Error::Rpc(_) => Error::Rpc(text),
        Error::Invalid(_) => Error::Invalid(text),
    })
}

/// One attempt of a send: approval, the close of an earlier attempt, the signature, the three steps.
#[allow(clippy::too_many_arguments)]
fn attempt(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    build: &mut BuildAction,
    sign: &mut Sign,
    approve: &mut Approve,
    progress: &mut Progress,
    price: u64,
    expiry: Option<u64>,
    new_account_rent: u64,
    pipeline: bool,
    burst_on: bool,
    paid: &mut Vec<String>,
    place: Option<&std::path::Path>,
    state: &mut Attempt,
) -> Result<Value, Fault> {
    let sponsor = signer(payer);
    let (seed, address) = receipt_address(
        &payer.to_bytes(),
        &sponsor,
        &wallet.address,
        wallet.nonce,
        program,
    );
    let (owned, existing) = receipt_state(rpc, &address, program)?;
    state.deposit = owned;
    state.owned = owned;
    let rent = minimum_balance(rpc, RECEIPT_LEN)?;
    let top_up = rent.saturating_sub(existing);
    let vault_rent = if wallet.size > 0 {
        0
    } else {
        minimum_balance(rpc, 81)?
    };
    let vault_top_up = vault_rent.saturating_sub(wallet.balance);
    let mut first = Vec::new();
    if wallet.size == 0 {
        first.push(initialize(
            program,
            &sponsor,
            &wallet.address,
            &wallet.domain,
            &wallet.key,
        ));
    }
    first.extend(receipt_setup(
        program,
        &sponsor,
        &address,
        &seed,
        !owned && existing > 0,
        if owned { rent } else { top_up },
    ));
    let count = if owned { 4 } else { 3 };
    let quote = fee_quote(rpc, &sponsor, count, price)?;
    let (fees, priority_max, reserve) = (
        number(&quote, "fees"),
        number(&quote, "priority_max"),
        number(&quote, "fee_reserve"),
    );
    let burst_now = burst_on && price == 0 && !owned;
    let retry_fees = if burst_now {
        2 * (fees / 3)
    } else if pipeline {
        (fees + priority_max) / count as u128
    } else {
        0
    };
    let mut cost = quote.clone();
    for (name, value) in [
        (
            "receipt_refund",
            if owned { rent } else { rent.max(existing) } as u128,
        ),
        ("receipt_top_up", top_up as u128),
        ("receipt_held", if owned { existing as u128 } else { 0 }),
        ("vault_rent", vault_rent as u128),
        ("vault_top_up", vault_top_up as u128),
        ("new_account_rent", new_account_rent as u128),
        ("retry_fees", retry_fees),
    ] {
        cost.insert(name.into(), json!(value));
    }
    let ceiling = priority(MAX_CU, price) as u64;
    let (last, _) = build(&address, expiry.filter(|slot| *slot != 0).unwrap_or(1))?;
    for instructions in packets(
        program,
        &sponsor,
        &address,
        &seed,
        &wallet.key,
        &first,
        &[0; SIGNATURE_BYTES],
        &[0; 32],
        &last,
    )? {
        compile(&sponsor, &instructions, &[0; 32], Some(MAX_CU), ceiling)?;
    }
    let last_slot = || -> Result<u64, Error> {
        let slot = current_slot(rpc)?;
        let last = match expiry {
            Some(last) => last,
            None => slot
                .checked_add(EXPIRY_SLOTS)
                .ok_or_else(|| invalid("Could not read the network clock. Try again."))?,
        };
        if last <= slot {
            return Err(invalid(format!(
                "This request can no longer land before its last slot {last}. Choose a later expiry and run the command again."
            )));
        }
        Ok(last)
    };
    if expiry.is_some() {
        last_slot()?;
    }
    approve(&cost)?;
    let mut closed = None;
    if owned {
        stop::on_stop(&did_not_leave(wallet));
        progress("Closing the earlier attempt of this request");
        closed = Some(submit(
            rpc,
            "closing the earlier attempt",
            &[close(program, &sponsor, &address, seed.as_bytes())?],
            payer,
            price,
        ));
    }
    if nonce_now(rpc, program, wallet)? != wallet.nonce {
        state.deposit = false;
        let used = used_here(rpc, program, payer, wallet);
        return Err(match closed {
            Some(Err(fault)) => Error::Refused(format!("{} {used}", Error::from(fault))),
            _ => used,
        }
        .into());
    }
    let closed = closed.transpose()?;
    if owned {
        stop::on_stop(NOTHING_SENT);
    }
    state.deposit = false;
    let slot = last_slot()?;
    state.expires = Some(slot);
    let (last, request) = build(&address, slot)?;
    if let Some(path) = place {
        pending::writable(path)?;
    }
    let (digest, proof) = sign(&request)?;
    let [first, second, third] = packets(
        program,
        &sponsor,
        &address,
        &seed,
        &wallet.key,
        &first,
        &proof,
        &digest,
        &last,
    )?;
    let receipt = (address, expected_receipt(&wallet.key, &digest));
    let retry_cost = reserve + 2 * (fees + priority_max) / count as u128 + new_account_rent as u128;
    state.deposit = true;
    stop::stages(&did_not_leave(wallet), &may_go_through(wallet, slot));
    state.done = Some((closed.clone(), address, cost.clone()));
    state.signed = true;
    let height = &mut state.height;
    let mut mark = |rpc: &Rpc| -> Result<[u8; 32], Error> {
        let (hash, last_height) = latest_block(rpc, "confirmed")?;
        if let Some(path) = place {
            pending::write(
                path,
                &pending::Pending {
                    wallet: wallet.address.to_string(),
                    network: pending::place(&wallet.address)
                        .map(|(_, network)| network)
                        .unwrap_or_default(),
                    request: wallet.nonce,
                    last_slot: slot,
                    last_block_height: last_height,
                },
            )?;
        }
        *height = Some(last_height);
        Ok(hash)
    };
    let [one, two, signature] = if burst_now {
        burst(
            rpc,
            &first,
            &second,
            &third,
            payer,
            progress,
            &receipt,
            slot,
            reserve + new_account_rent as u128,
            fees / 3,
            paid,
            &mut mark,
        )?
    } else {
        let (one, two) = steps_one_two(
            rpc,
            &first,
            &second,
            payer,
            price,
            progress,
            &receipt,
            slot,
            retry_cost,
            paid,
            (fees + priority_max) / count as u128,
            pipeline,
        )?;
        state.sent = vec![one.clone(), two.clone()];
        check_expiry(rpc, slot)?;
        progress("3/3 Completing the send");
        let options = Step {
            blockhash: Some(mark(rpc)?),
            ..Step::default()
        };
        stop::leaving(1);
        let signature = step(rpc, "step 3", payer, &third, price, options)?;
        confirmed(rpc, &signature, "step 3")?;
        [one, two, signature]
    };
    if let Some(path) = place {
        let _ = pending::drop(path, wallet.nonce, Some(slot));
    }
    Ok(sent_result(
        &closed,
        &[one, two, signature],
        paid,
        &address,
        wallet.nonce,
        slot,
        &cost,
    ))
}

/// The wallet balance and the part above its rent-exempt minimum.
pub fn sol_balance<R: Reader + ?Sized>(rpc: &R, wallet: &Vault) -> Result<Value, Error> {
    let minimum = minimum_balance(rpc, if wallet.size > 0 { wallet.size } else { 81 })?;
    Ok(
        json!({"total_lamports": wallet.balance, "spendable_lamports": wallet.balance.saturating_sub(minimum)}),
    )
}

/// Reads a recipient account; refuses one the network marks executable, naming what is sent.
pub fn recipient_account<R: Reader + ?Sized>(
    rpc: &R,
    recipient: &Pubkey,
    sent: &str,
) -> Result<Option<basalt_base::Account>, Error> {
    read_account(rpc, recipient).map_err(|error| match error {
        Error::Invalid(text) if text.ends_with(basalt_net::PROGRAM_ACCOUNT) => invalid(format!(
            "This address is a program account: the network marks it executable. Only that program's authority could move {sent} sent there. Choose another recipient."
        )),
        error => error,
    })
}

/// Owners whose accounts keep what they receive: the loaders.
pub const LOADERS: [&str; 5] = [
    "BPFLoader1111111111111111111111111111111111",
    "BPFLoader2111111111111111111111111111111111",
    "BPFLoaderUpgradeab1e11111111111111111111111",
    "LoaderV411111111111111111111111111111111111",
    "NativeLoader1111111111111111111111111111111",
];

/// Whether an account belongs to the Token program or Token-2022.
pub fn token_owned(account: &basalt_base::Account) -> bool {
    [basalt_assets::TOKEN, basalt_assets::TOKEN_2022].contains(&account.owner)
}

/// Whether an account is a Basalt wallet account of the program.
pub fn wallet_account(account: &basalt_base::Account, program: &Pubkey) -> bool {
    account.owner == *program
        && account.data.starts_with(b"QKEEPV01")
        && matches!(account.data.len(), 81 | 121)
}

/// The lamports a SOL payment leaves in a recipient address it opens; refuses recipients that cannot receive it.
pub fn payee_cost<R: Reader + ?Sized>(
    rpc: &R,
    vault: &Pubkey,
    program: &Pubkey,
    recipient: &Pubkey,
    amount: u64,
) -> Result<u64, Error> {
    if [*vault, SYSTEM, *program].contains(recipient) {
        return Err(invalid("Choose a different recipient address."));
    }
    let account = recipient_account(rpc, recipient, "SOL")?;
    if account.as_ref().is_some_and(token_owned) {
        return Err(invalid("This address is a token account or a mint, not a wallet address. Use the address of the wallet that owns it."));
    }
    if account.as_ref().is_some_and(|account| {
        let owner = account.owner.to_string();
        account.owner == basalt_assets::MPL_CORE
            || owner == SYSVAR
            || LOADERS.contains(&owner.as_str())
            || (account.owner == *program && !wallet_account(account, program))
    }) {
        return Err(invalid(
            "This address cannot receive SOL. Choose another recipient.",
        ));
    }
    if account.is_none() {
        let minimum = minimum_balance(rpc, 0)?;
        if amount < minimum {
            return Err(invalid(format!(
                "Send at least {} lamports to open this recipient address.",
                commas(minimum as u128)
            )));
        }
        return Ok(minimum);
    }
    Ok(0)
}

/// Refuses a payment larger than what the wallet holds above its rent-exempt minimum.
pub fn check_spendable<R: Reader + ?Sized>(
    rpc: &R,
    wallet: &Vault,
    amount: u128,
    size: Option<u64>,
) -> Result<(), Error> {
    if wallet.balance == 0 {
        return Err(invalid("Fund the wallet address with SOL before sending."));
    }
    let space = [size.unwrap_or(0), wallet.size, 81]
        .into_iter()
        .find(|space| *space != 0)
        .unwrap();
    let spendable = wallet.balance.saturating_sub(minimum_balance(rpc, space)?);
    if amount > spendable as u128 {
        return Err(invalid(format!(
            "Only {} lamports are spendable. Send less or fund the wallet address.",
            commas(spendable as u128)
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_lower_or_missing_wallet_read_is_behind_and_a_higher_one_is_not() {
        let built = Vault {
            address: Pubkey([1; 32]),
            domain: [2; 32],
            key: [3; 32],
            balance: 9,
            nonce: 4,
            size: 81,
            head: [0; 32],
            expiry: 0,
        };
        let read = |nonce, size| Vault {
            nonce,
            size,
            ..built
        };
        assert!(behind(&read(3, 81), &built));
        assert!(behind(&read(0, 0), &built));
        assert!(!behind(&read(4, 81), &built));
        assert!(!behind(&read(5, 81), &built));
    }

    struct NoRent;

    impl Reader for NoRent {
        fn account(&self, _: &Pubkey) -> Result<Option<basalt_base::Account>, Error> {
            Ok(None)
        }
        fn rpc(&self, _: &str, _: Value) -> Result<Value, Error> {
            Ok(json!(0))
        }
    }

    #[test]
    fn a_total_above_u64_is_not_spendable() {
        let wallet = Vault {
            address: Pubkey([1; 32]),
            domain: [0; 32],
            key: [2; 32],
            balance: u64::MAX,
            nonce: 0,
            size: 121,
            head: [0; 32],
            expiry: 0,
        };
        assert!(check_spendable(&NoRent, &wallet, u64::MAX as u128, None).is_ok());
        assert!(check_spendable(&NoRent, &wallet, u64::MAX as u128 + 1, None).is_err());
    }

    struct Held(String, Vec<u8>);

    impl Reader for Held {
        fn account(&self, _: &Pubkey) -> Result<Option<basalt_base::Account>, Error> {
            unreachable!()
        }
        fn rpc(&self, _: &str, _: Value) -> Result<Value, Error> {
            use base64::{engine::general_purpose::STANDARD, Engine};
            Ok(json!({"context": {"slot": 1}, "value": {
                "data": [STANDARD.encode(&self.1), "base64"], "owner": self.0, "lamports": 1, "executable": false}}))
        }
    }

    #[test]
    fn sol_recipients_that_cannot_hold_are_refused() {
        let (vault, program, recipient) = (Pubkey([1; 32]), Pubkey([3; 32]), Pubkey([9; 32]));
        let check = |owner: String, data: Vec<u8>| {
            payee_cost(&Held(owner, data), &vault, &program, &recipient, 1)
                .map_err(|e| e.to_string())
        };
        let wallet = |size: usize| [b"QKEEPV01".to_vec(), vec![0; size - 8]].concat();
        for owner in [basalt_assets::TOKEN, basalt_assets::TOKEN_2022] {
            assert_eq!(
                check(owner.to_string(), vec![]).unwrap_err(),
                "This address is a token account or a mint, not a wallet address. Use the address of the wallet that owns it."
            );
        }
        for (owner, data) in [
            (basalt_assets::MPL_CORE.to_string(), vec![]),
            (LOADERS[2].to_string(), vec![]),
            (SYSVAR.to_string(), vec![]),
            (program.to_string(), vec![0; 93]),
            (program.to_string(), wallet(93)),
        ] {
            assert_eq!(
                check(owner, data).unwrap_err(),
                "This address cannot receive SOL. Choose another recipient."
            );
        }
        for (owner, data) in [
            (basalt_assets::SYSTEM.to_string(), vec![]),
            (basalt_assets::SYSTEM.to_string(), vec![1]),
            (Pubkey([7; 32]).to_string(), vec![1]),
            (program.to_string(), wallet(81)),
            (program.to_string(), wallet(121)),
        ] {
            assert_eq!(check(owner, data), Ok(0));
        }
    }
}
