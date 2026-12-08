//! The commands, as `client/wallet.py` runs them.

use crate::args::Args;
use crate::password::Opened;
use crate::{refuse, Fail};
use basalt_base::{Error, Instruction, Pubkey, Reader};
use basalt_flow::{self as flow, check_spendable, payee_cost, Vault};
use basalt_keys::{is_encrypted, public_key, read_fee_key, read_key, vault_address};
use basalt_net::{minimum_balance, read_account, verify_genesis, Profile, Rpc};
use basalt_wire::{
    describe_sol, describe_token, execute_message, last_fits, payment_plan, send_amount,
    withdraw_message,
};
use ed25519_dalek::SigningKey;
use serde_json::{json, Map, Value};
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};

type Out = Result<Value, Fail>;

/// A number with `,` between thousands, as Python's `:,` writes it.
pub fn grouped(value: u64) -> String {
    let digits = value.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn n(map: &Map<String, Value>, name: &str) -> u64 {
    map.get(name).and_then(Value::as_u64).unwrap_or(0)
}

/// The fee key's address.
pub fn fee_pubkey(payer: &SigningKey) -> Pubkey {
    Pubkey(payer.verifying_key().to_bytes())
}

/// `shlex.quote`.
pub fn quote(part: &str) -> String {
    let safe = |c: char| c.is_ascii_alphanumeric() || "@%+=:,./-_".contains(c);
    if !part.is_empty() && part.chars().all(safe) {
        part.to_string()
    } else {
        format!("'{}'", part.replace('\'', "'\"'\"'"))
    }
}

/// The command line that runs `verb` with the network and key paths this command resolved.
pub fn command_text(args: &Args, verb: &str, fees: Option<&str>, key: bool) -> String {
    let mut parts = vec!["basalt".to_string()];
    let profile = crate::profile(args).ok();
    match profile.as_ref().map_or("mainnet", |p| p.name) {
        "local" => parts.push("--local".into()),
        name => parts.extend(["--network".into(), name.into()]),
    }
    parts.push(verb.into());
    let env = |name: &str| std::env::var(name).ok();
    if let (true, Some(path)) = (
        key,
        crate::chosen(&[args.text("key").map(str::to_string), env("BASALT_KEY")]),
    ) {
        parts.extend(["--key".into(), path]);
    }
    let chosen = crate::chosen(&[
        args.text("fees").map(str::to_string),
        env("BASALT_FEES"),
        profile.and_then(|p| env(p.payer_env)),
    ]);
    if let Some(path) = fees.map(str::to_string).or(chosen) {
        parts.extend(["--fees".into(), path]);
    }
    parts
        .iter()
        .map(|part| quote(part))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The sentence that follows a printed command when a custom endpoint is in use.
pub fn rpc_note(args: &Args) -> &'static str {
    let custom = crate::profile(args).is_ok_and(|p| p.name != "local" && p.custom_host().is_some());
    if args.text("rpc").is_some() || custom {
        " Use the same --rpc."
    } else {
        ""
    }
}

/// Why sends are refused on this network, or `None` when they may start.
pub fn send_notice(profile: &Profile) -> Result<Option<String>, Fail> {
    match basalt_net::program_check(&basalt_net::connect(profile), profile) {
        Ok(()) => Ok(None),
        Err(basalt_base::Error::Refused(text)) => Ok(Some(text)),
        Err(error) => Err(error.into()),
    }
}

/// Prints what one send needs at the fee address.
pub fn print_fee_budget(budget: &Map<String, Value>) {
    println!(
        "{}",
        crate::fit(&format!(
        "Keep {} lamports at the fee address for one send ({} in fees, {} returned after the send, {} kept in the address). Its {} lamports cover {} such sends without a priority fee.",
        grouped(n(budget, "minimum")),
        grouped(n(budget, "fees")),
        grouped(n(budget, "receipt_rent")),
        grouped(n(budget, "fee_reserve")),
        grouped(n(budget, "fee_balance")),
        grouped(n(budget, "sends"))
    )));
}

fn lexists(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok()
}

/// A wallet key file, or the test key when `BASALT_TEST_GENPKEY` names one in a debug build.
pub fn create_key(path: &Path) -> Result<[u8; 32], Fail> {
    create_key_with(path, None)
}

/// A wallet key file, encrypted with this password when one is given.
pub fn create_key_with(path: &Path, password: Option<&[u8]>) -> Result<[u8; 32], Fail> {
    #[cfg(debug_assertions)]
    if let Ok(test) = std::env::var("BASALT_TEST_GENPKEY") {
        if lexists(path) {
            return refuse(format!(
                "A file already exists at {}. Choose another path with --key.",
                path.display()
            ));
        }
        let pem = std::fs::read(test)
            .map_err(|e| Fail::from(basalt_base::Error::Invalid(e.to_string())))?;
        let key = public_key(&pem)?;
        match password {
            Some(password) => {
                basalt_keys::save_key(path, &basalt_keys::encrypt_key(&pem, password)?)?
            }
            None => basalt_keys::save_key(path, &pem)?,
        }
        return Ok(key);
    }
    Ok(basalt_keys::create_key_with(path, password)?)
}

/// The wallet key file, with Python's message when it is missing.
pub fn open_key(path: &Path) -> Result<zeroize::Zeroizing<Vec<u8>>, Fail> {
    if !lexists(path) {
        return refuse(format!(
            "Could not open {}. Check the path or run basalt new.",
            path.display()
        ));
    }
    Ok(read_key(path)?)
}

/// Creates the wallet key and, when missing, the fee key.
pub fn new(args: &Args, profile: &Profile, key_path: &Path, fee_path: &Path) -> Out {
    if args.flag("password_stdin") && !args.flag("encrypt") {
        return refuse("--password-stdin needs --encrypt with new.");
    }
    if lexists(key_path) {
        return refuse(format!(
            "A file already exists at {}. Choose another path with --key.",
            key_path.display()
        ));
    }
    let password = if args.flag("encrypt") {
        match crate::password::new_password()? {
            Some(password) => Some(password),
            None => return refuse("Cancelled."),
        }
    } else {
        None
    };
    let reuse = lexists(fee_path);
    let payer = if reuse {
        read_fee_key(fee_path)?
    } else {
        basalt_keys::create_fee_key()?
    };
    let rpc = basalt_net::connect(profile);
    verify_genesis(&rpc, profile)?;
    let budget = flow::fee_budget(&rpc, &fee_pubkey(&payer))?;
    if !reuse {
        basalt_keys::save_key(fee_path, basalt_keys::fee_key_json(&payer).as_bytes())?;
    }
    let key = create_key_with(key_path, password.as_ref().map(|p| p.as_bytes()))?;
    let address = vault_address(&key, &profile.domain, &profile.program.0)?;
    println!("Wallet address {address}");
    println!("Fee address {} pays for your sends.", fee_pubkey(&payer));
    println!();
    print_fee_budget(&budget);
    println!();
    println!(
        "Back up your wallet key at {} (needed to spend) and your fee key at {} (needed to return a deposit from an interrupted send).",
        key_path.display(),
        fee_path.display()
    );
    println!();
    if n(&budget, "sends") > 0 {
        println!("Fund the wallet address, then run");
    } else {
        println!("Fund the wallet and fee addresses, then run");
    }
    println!("{}", command_text(args, "assets", None, true));
    if !rpc_note(args).is_empty() {
        println!("{}", rpc_note(args).trim_start());
    }
    let mut out = Map::new();
    out.insert("wallet".into(), json!(address.to_string()));
    out.insert("fee_address".into(), json!(fee_pubkey(&payer).to_string()));
    out.extend(budget);
    Ok(Value::Object(out))
}

/// The key file's lock `.<name>.lock`, taken before the key is read; refused when a change was interrupted.
fn key_lock(key_path: &Path) -> Result<(std::fs::File, zeroize::Zeroizing<Vec<u8>>), Fail> {
    if !lexists(key_path) {
        open_key(key_path)?;
    }
    let folder = key_path.parent().filter(|p| !p.as_os_str().is_empty());
    basalt_keys::private_directory(folder.unwrap_or(Path::new(".")), false)?;
    let lock = lock_file(&basalt_keys::beside_key(key_path, ".lock")?)?;
    basalt_keys::no_pending(key_path)?;
    Ok((lock, open_key(key_path)?))
}

/// Moves a wallet key file to a new name under the locks of both names, when it still holds the key `shown`.
pub fn rename_key(key_path: &Path, new_path: &Path, shown: Option<[u8; 32]>) -> Result<(), Fail> {
    let folder = key_path.parent().filter(|p| !p.as_os_str().is_empty());
    basalt_keys::private_directory(folder.unwrap_or(Path::new(".")), false)?;
    if !std::fs::symlink_metadata(key_path).is_ok_and(|m| m.file_type().is_file()) {
        return refuse("key must be a regular file");
    }
    basalt_keys::no_pending(key_path)?;
    basalt_keys::no_pending(new_path)?;
    let _old = lock_file(&basalt_keys::beside_key(key_path, ".lock")?)?;
    let _new = lock_file(&basalt_keys::beside_key(new_path, ".lock")?)?;
    if public_key(&open_key(key_path)?).ok() != shown {
        return refuse(CHANGED);
    }
    basalt_keys::move_key(key_path, new_path)?;
    Ok(())
}

/// Encrypts a wallet key file in place with a new password.
pub fn encrypt(key_path: &Path, profile: &Profile) -> Out {
    let (_lock, pem) = key_lock(key_path)?;
    let key = public_key(&pem)?;
    if is_encrypted(&pem) {
        return refuse(ENCRYPTED_ALREADY);
    }
    #[cfg(unix)]
    if std::fs::symlink_metadata(key_path)
        .is_ok_and(|m| std::os::unix::fs::MetadataExt::nlink(&m) > 1)
    {
        return refuse(
            "This wallet key file has a second name. Remove the copy you do not need, then encrypt.",
        );
    }
    let address = vault_address(&key, &profile.domain, &profile.program.0)?;
    crate::password::askable()?;
    println!("Wallet    {address}");
    println!("A forgotten password cannot be recovered: the funds are lost.");
    println!();
    let Some(password) = crate::password::new_password()? else {
        return refuse("Cancelled.");
    };
    let sealed = basalt_keys::encrypt_key(&pem, password.as_bytes())?;
    basalt_keys::replace_key(key_path, &sealed, |data| {
        match basalt_keys::decrypt_key(data, password.as_bytes()) {
            Ok(plain) if basalt_keys::same_key(&plain, &pem) => Ok(()),
            _ => Err(Error::Invalid(basalt_keys::DAMAGED.into())),
        }
    })?;
    if !crate::password::stdin_given() {
        println!();
    }
    println!("Encrypted. Basalt asks for this password at every send.");
    println!("Copies of this key file made before now are not encrypted.");
    Ok(Value::Null)
}

/// Writes an encrypted wallet key file back unencrypted.
pub fn decrypt(key_path: &Path, profile: &Profile) -> Out {
    let (_lock, pem) = key_lock(key_path)?;
    let key = public_key(&pem)?;
    if !is_encrypted(&pem) {
        return refuse(NOT_ENCRYPTED);
    }
    let address = vault_address(&key, &profile.domain, &profile.program.0)?;
    crate::password::askable()?;
    println!("Wallet    {address}");
    println!();
    let plain = match crate::password::open(&pem, "Password > ")? {
        Opened::Key(plain) => plain,
        Opened::Cancelled => return refuse("Cancelled."),
        Opened::Wrong => return refuse("Wrong password. Nothing was changed."),
    };
    basalt_keys::replace_key(key_path, &plain, |data| {
        if data == plain.as_slice() {
            Ok(())
        } else {
            Err(Error::Invalid(basalt_keys::DAMAGED.into()))
        }
    })?;
    if !crate::password::stdin_given() {
        println!();
    }
    println!("Decrypted. Any program on this computer can read the key file.");
    Ok(Value::Null)
}

/// The refusal to encrypt an encrypted key.
pub const ENCRYPTED_ALREADY: &str = "This wallet key is already encrypted.";
/// The refusal to decrypt an unencrypted key.
pub const NOT_ENCRYPTED: &str = "This wallet key is not encrypted.";

/// Asks once for approval, unless `--yes`.
pub fn confirm(args: &Args) -> Result<(), Error> {
    ask(args, "Continue? [y/N] ")
}

/// Asks this yes/no question once, unless `--yes`.
pub fn ask(args: &Args, question: &str) -> Result<(), Error> {
    if args.flag("yes") {
        return Ok(());
    }
    if !crate::session::terminal_input() {
        return Err(Error::Refused(
            "Add --yes to run this command without a prompt.".into(),
        ));
    }
    let sealed = SEALED.lock().unwrap_or_else(|e| e.into_inner()).clone();
    if let Some((pem, action)) = sealed {
        discard_typed_ahead()?;
        let prompt = format!("Password to {action} (Enter alone cancels) > ");
        return match crate::password::open(&pem, &prompt) {
            Ok(Opened::Key(plain)) => {
                *OPENED.lock().unwrap_or_else(|e| e.into_inner()) = Some(plain);
                Ok(())
            }
            Ok(Opened::Wrong) => Err(Error::Refused(NOTHING_SENT.into())),
            Ok(_) => Err(Error::Refused("Cancelled.".into())),
            Err(fail) => Err(Error::Refused(fail.text)),
        };
    }
    print!("{question}");
    std::io::stdout().flush().ok();
    discard_typed_ahead()?;
    let line = crate::answer();
    crate::line_read();
    let Some(line) = line else {
        return Err(Error::Invalid(STOPPED.into()));
    };
    if !matches!(line.trim().to_lowercase().as_str(), "y" | "yes") {
        return Err(Error::Refused("Cancelled.".into()));
    }
    Ok(())
}

/// Drops what was typed on the terminal before the question was shown; refuses when that fails.
fn discard_typed_ahead() -> Result<(), Error> {
    if crate::session::test_session() || !std::io::stdin().is_terminal() {
        return Ok(());
    }
    #[cfg(unix)]
    let cleared = {
        #[cfg(target_os = "linux")]
        const TCIFLUSH: i32 = 0;
        #[cfg(not(target_os = "linux"))]
        const TCIFLUSH: i32 = 1;
        extern "C" {
            fn tcflush(fd: i32, action: i32) -> i32;
        }
        // SAFETY: tcflush on standard input has no memory preconditions.
        unsafe { tcflush(0, TCIFLUSH) == 0 }
    };
    #[cfg(windows)]
    let cleared = {
        const STD_INPUT_HANDLE: u32 = -10i32 as u32;
        extern "system" {
            fn GetStdHandle(which: u32) -> *mut std::ffi::c_void;
            fn FlushConsoleInputBuffer(handle: *mut std::ffi::c_void) -> i32;
        }
        // SAFETY: both calls take a standard handle and no buffers.
        unsafe { FlushConsoleInputBuffer(GetStdHandle(STD_INPUT_HANDLE)) != 0 }
    };
    if !cleared {
        return Err(Error::Refused(
            "Could not clear earlier typing on the terminal, so nothing was sent.".into(),
        ));
    }
    Ok(())
}

pub use flow::STOPPED;

type Sealed = Option<(zeroize::Zeroizing<Vec<u8>>, &'static str)>;
static SEALED: std::sync::Mutex<Sealed> = std::sync::Mutex::new(None);
static OPENED: std::sync::Mutex<Option<zeroize::Zeroizing<Vec<u8>>>> = std::sync::Mutex::new(None);
static STDIN_READ: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The end of an action whose password was refused three times.
pub const NOTHING_SENT: &str = "Cancelled. Nothing was sent.";
/// The refusal of a second signature when the password came from standard input.
pub const NEW_SIGNATURE: &str = "This action needs a new signature. Run it again.";

/// Empties the opened and sealed key slots when dropped.
struct Slots;

impl Drop for Slots {
    fn drop(&mut self) {
        *SEALED.lock().unwrap_or_else(|e| e.into_inner()) = None;
        *OPENED.lock().unwrap_or_else(|e| e.into_inner()) = None;
        STDIN_READ.store(false, std::sync::atomic::Ordering::Relaxed);
    }
}

/// The unencrypted key opened for the next signature, asked now when none is.
fn opened_key(pem: &[u8]) -> Result<zeroize::Zeroizing<Vec<u8>>, Error> {
    if let Some(plain) = OPENED.lock().unwrap_or_else(|e| e.into_inner()).take() {
        return Ok(plain);
    }
    let stdin = crate::password::stdin_given();
    if stdin && STDIN_READ.swap(true, std::sync::atomic::Ordering::Relaxed) {
        return Err(Error::Refused(NEW_SIGNATURE.into()));
    }
    match crate::password::open(pem, "Wallet password > ") {
        Ok(Opened::Key(plain)) => Ok(plain),
        Ok(Opened::Wrong) if stdin => Err(Error::Refused(basalt_keys::WRONG_PASSWORD.into())),
        Ok(Opened::Wrong) => Err(Error::Refused(NOTHING_SENT.into())),
        Ok(_) => Err(Error::Refused("Cancelled.".into())),
        Err(fail) => Err(Error::Refused(fail.text)),
    }
}

static RECLAIM: std::sync::Mutex<Option<(String, &'static str)>> = std::sync::Mutex::new(None);

/// `text` with its reclaim command replaced by `line`, followed by `note`.
fn with_reclaim(text: &str, line: &str, note: &str) -> String {
    let marker = format!("{} ", basalt_net::RECLAIM);
    let Some(at) = text.find(&marker) else {
        return text.to_string();
    };
    let rest = &text[at + marker.len()..];
    let end = rest
        .match_indices(' ')
        .nth(1)
        .map_or(rest.len(), |(i, _)| i);
    let note = if note.is_empty() {
        String::new()
    } else {
        format!(".{note}")
    };
    format!(
        "{}{line} {}{note}{}",
        &text[..at],
        &rest[..end],
        &rest[end..]
    )
}

/// `text` with the reclaim command of this command line.
fn reclaim_shaped(text: &str) -> String {
    match &*RECLAIM.lock().unwrap_or_else(|e| e.into_inner()) {
        Some((line, note)) => with_reclaim(text, line, note),
        None => text.to_string(),
    }
}

/// A relay failure with the reclaim command of this command line.
fn relayed(error: Error) -> Fail {
    let fixed = reclaim_shaped;
    let error = match error {
        Error::Refused(text) => Error::Refused(fixed(&text)),
        Error::Rpc(text) => Error::Rpc(fixed(&text)),
        Error::Invalid(text) => Error::Invalid(fixed(&text)),
    };
    error.into()
}

fn object(value: Value) -> Map<String, Value> {
    match value {
        Value::Object(map) => map,
        _ => Map::new(),
    }
}

/// Shows the cost of a send, checks the fee address and asks for approval.
pub fn approve(args: &Args, description: &str, cost: &Map<String, Value>) -> Result<(), Error> {
    println!("{}", crate::fit(description));
    println!();
    println!("Network fees {} lamports.", grouped(n(cost, "fees")));
    if let Some(address) = cost.get("fee_address").and_then(Value::as_str) {
        println!("Paid from the fee address {address}.");
    }
    if n(cost, "retry_fees") > 0 {
        println!(
            "Up to {} more only if a step has to be sent again.",
            grouped(n(cost, "retry_fees"))
        );
    }
    if n(cost, "priority_max") > 0 {
        println!(
            "{}",
            crate::fit(&format!(
                "Up to {} additional lamports for faster processing. Each step is priced after checking its work.",
                grouped(n(cost, "priority_max"))
            ))
        );
    }
    if n(cost, "receipt_held") > 0 {
        println!(
            "{}",
            crate::fit(&format!(
                "An earlier attempt of this request is closed first: its deposit of {} lamports returns to the fee address, which then pays this send's deposit of {}. That deposit returns when finished.",
                grouped(n(cost, "receipt_held")),
                grouped(n(cost, "receipt_refund"))
            ))
        );
    } else if n(cost, "receipt_refund") > 0 {
        println!(
            "{}",
            crate::fit(&format!(
                "The temporary account holds {} lamports, with {} from the fee address now. All return when finished.",
                grouped(n(cost, "receipt_refund")),
                grouped(n(cost, "receipt_top_up"))
            ))
        );
    }
    if n(cost, "vault_rent") > 0 {
        println!(
            "{}",
            crate::fit(&format!(
                "Opening the wallet keeps {} lamports there, with {} from the fee address.",
                grouped(n(cost, "vault_rent")),
                grouped(n(cost, "vault_top_up"))
            ))
        );
    }
    println!();
    flow::check_fee_funds(n(cost, "fee_balance") as u128, required(cost))?;
    confirm(args)
}

/// Lamports the fee address must hold before a send starts.
fn required(cost: &Map<String, Value>) -> u128 {
    [
        "fees",
        "priority_max",
        "fee_reserve",
        "receipt_top_up",
        "vault_top_up",
        "new_account_rent",
    ]
    .iter()
    .map(|name| n(cost, name) as u128)
    .sum()
}

fn sol(lamports: u128) -> String {
    basalt_wire::display_amount(u64::try_from(lamports).unwrap_or(u64::MAX), 9)
}

/// The rows of a send review: the send's own rows around the cost rows; a row with no amount is left out.
pub fn review_rows(
    rows: &[(&'static str, String)],
    cost: &Map<String, Value>,
    paid: &str,
) -> Vec<(&'static str, String)> {
    let amount = |name: &str| n(cost, name) as u128;
    let head = rows
        .iter()
        .take_while(|(label, _)| matches!(*label, "From" | "Send" | "To" | "Receives" | "Rent"))
        .count();
    let mut out = rows[..head].to_vec();
    let mut fees = format!("{} SOL", sol(amount("fees")));
    if amount("retry_fees") > 0 {
        fees += &format!(
            ", up to {} more if a step is sent again",
            sol(amount("retry_fees"))
        );
    }
    out.push(("Fees", fees));
    if amount("priority_max") > 0 {
        out.push((
            "Priority",
            format!(
                "up to {} SOL for faster processing, each step priced after checking its work",
                sol(amount("priority_max"))
            ),
        ));
    }
    let (refund, top_up) = (amount("receipt_refund"), amount("receipt_top_up"));
    if refund > 0 {
        let mut text = format!("{} SOL, returned when the send is finished", sol(refund));
        if amount("receipt_held") > 0 {
            text += &format!(
                "; paid after an earlier attempt is closed and its {} SOL returns to the fee key",
                sol(amount("receipt_held"))
            );
        } else if top_up < refund {
            text += &format!("; {} SOL of it from the fee key now", sol(top_up));
        }
        out.push(("Deposit", text));
    }
    out.extend(rows[head..].iter().cloned());
    if amount("vault_rent") > 0 {
        let mut text = format!(
            "{} SOL stays in the wallet, opened by this send",
            sol(amount("vault_rent"))
        );
        if amount("vault_top_up") > 0 {
            text += &format!(
                "; {} SOL of it from the fee key",
                sol(amount("vault_top_up"))
            );
        }
        out.push(("Wallet", text));
    }
    out.push((
        "Paid by",
        format!(
            "the fee key{}, which holds {} SOL{paid}",
            cost.get("fee_address")
                .and_then(Value::as_str)
                .map(|address| format!(" {address}"))
                .unwrap_or_default(),
            sol(amount("fee_balance"))
        ),
    ));
    out
}

/// The review text: the title with the network on the right, then one row per fact, wrapped at 78 columns like `crate::fit`.
pub fn review_text(
    network: &str,
    rows: &[(&'static str, String)],
    level: crate::session::Level,
) -> String {
    let gap = 62usize
        .saturating_sub("Review".len() + network.chars().count())
        .max(2);
    let mut out = format!(
        "{}{}{network}\n\n",
        crate::session::paint("Review", "1", level),
        " ".repeat(gap)
    );
    for (label, value) in rows {
        let mut line = String::new();
        let mut lines = Vec::new();
        for word in value.split(' ') {
            if !line.is_empty() && line.chars().count() + 1 + word.chars().count() > 67 {
                lines.push(std::mem::take(&mut line));
            }
            if !line.is_empty() {
                line.push(' ');
            }
            line += word;
        }
        lines.push(line);
        for (at, part) in lines.iter().enumerate() {
            let head = if at == 0 { *label } else { "" };
            out += &format!(
                "{}{part}\n",
                crate::session::paint(&format!("{head:<11}"), "2", level)
            );
        }
    }
    out
}

/// Shows the review of a guided send, checks the fee address and asks to send.
pub fn review(
    args: &Args,
    network: &str,
    rows: &[(&'static str, String)],
    paid: &str,
    cost: &Map<String, Value>,
) -> Result<(), Error> {
    let rows = review_rows(rows, cost, paid);
    println!("{}", review_text(network, &rows, crate::session::styled()));
    flow::check_fee_funds(n(cost, "fee_balance") as u128, required(cost))?;
    ask(args, "Send now? [y/N] ")
}

/// The rent a new token account takes from the fee address now, and the rest of its full rent the ceiling also counts.
pub fn rent_split(rent: u64, held: u64) -> (u64, u64) {
    let now = rent.saturating_sub(held);
    (now, rent - now)
}

/// Names the network in a refusal that says an account is not a mint or a Core asset.
fn on_network(error: Error, network: &str) -> Error {
    match error {
        Error::Refused(text) => Error::Refused(
            text.replace(
                " is not a token mint.",
                &format!(" is not a token mint on {network}. Check the mint with basalt assets."),
            )
            .replace(
                " is not a Metaplex Core asset.",
                &format!(" is not a Metaplex Core asset on {network}."),
            ),
        ),
        other => other,
    }
}

fn network() -> Error {
    Error::Invalid("Could not read the network response. Check the network and try again.".into())
}

/// The wallet's execute instruction for `call`; refuses when its last transaction would carry more than 64 account keys.
pub fn execute_action(
    program: &Pubkey,
    vault: &Pubkey,
    receipt: &Pubkey,
    payer: &Pubkey,
    call: &Instruction,
    nonce: u64,
    expiry: u64,
) -> Result<Instruction, Error> {
    basalt_wire::execute_instruction(program, vault, receipt, payer, call, nonce, expiry)
}

fn execute_builder<'a>(
    wallet: &'a Vault,
    program: &'a Pubkey,
    payer: Pubkey,
    call: Instruction,
    setup: Vec<Instruction>,
) -> impl FnMut(&Pubkey, u64) -> Result<(Vec<Instruction>, Vec<u8>), basalt_base::Error> + 'a {
    move |receipt, expiry| {
        let action = execute_action(
            program,
            &wallet.address,
            receipt,
            &payer,
            &call,
            wallet.nonce,
            expiry,
        )?;
        let metas: Vec<([u8; 32], bool, bool)> = call
            .accounts
            .iter()
            .map(|m| (m.pubkey.0, m.is_writable, m.is_signer))
            .collect();
        let request = execute_message(
            &wallet.scope(program),
            &payer.0,
            wallet.nonce,
            expiry,
            &call.program_id.0,
            &metas,
            &call.data,
        );
        let mut list = setup.clone();
        list.push(action);
        last_fits(program, &payer, &list)?;
        Ok((list, request))
    }
}

/// Prints the wallet's SOL and the fee address balance.
pub fn print_sol(rpc: &Rpc, wallet: &Vault, fee_address: Option<&Pubkey>) -> Out {
    let sol = flow::sol_balance(rpc, wallet)?;
    let get = |name: &str| sol[name].as_u64().unwrap_or(0);
    println!(
        "{}",
        crate::fit(&format!(
            "Wallet SOL {} total, {} spendable.",
            describe_sol(get("total_lamports")),
            describe_sol(get("spendable_lamports"))
        ))
    );
    let Some(fee_address) = fee_address else {
        return Ok(json!({ "sol": sol }));
    };
    let fees = basalt_net::fee_balance(rpc, fee_address)?;
    println!("Fee address {fee_address} has {}.", describe_sol(fees));
    Ok(json!({"sol": sol, "fee_lamports": fees}))
}

/// The line shown instead of the fee block when the fee key file is missing.
pub fn no_fee_line(fee_path: &Path) -> String {
    format!(
        "No fee key at {}. If you had one, restore your copy before sending: a deposit from an interrupted send can only be returned with the fee key that paid it.",
        fee_path.display()
    )
}

/// Prints a confirmed send and the balances after it.
pub fn show_result(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &Pubkey,
    profile: &Profile,
    result: &mut Map<String, Value>,
    token_addresses: &[(&str, Pubkey, u8)],
) {
    let signature = result["signature"].as_str().unwrap_or_default().to_string();
    println!("Confirmed {signature}");
    if let Some(earlier) = result
        .get("failed_transactions")
        .and_then(Value::as_array)
        .filter(|e| !e.is_empty())
    {
        let list: Vec<&str> = earlier.iter().filter_map(Value::as_str).collect();
        let label = if list.len() > 1 {
            "Earlier attempts"
        } else {
            "An earlier attempt"
        };
        println!("{label} paid a fee: {}", list.join(" "));
    }
    match profile.name {
        "mainnet" => println!("https://explorer.solana.com/tx/{signature}"),
        "devnet" => println!("https://explorer.solana.com/tx/{signature}?cluster=devnet"),
        _ => {}
    }
    println!();
    let refreshed = (|| -> Result<(), Fail> {
        let current =
            flow::vault_state(rpc, program, &wallet.domain, &wallet.key, &wallet.address)?;
        let balances = print_sol(rpc, &current, Some(payer))?;
        result.insert("balances".into(), balances);
        for (label, address, decimals) in token_addresses {
            let amount = read_account(rpc, address)?
                .map(|a| {
                    u64::from_le_bytes(
                        a.data
                            .get(64..72)
                            .and_then(|s| s.try_into().ok())
                            .unwrap_or_default(),
                    )
                })
                .unwrap_or(0);
            println!("{label} now has {}.", describe_token(amount, *decimals));
        }
        Ok(())
    })();
    match refreshed {
        Err(fail) if fail.text == basalt_net::BEHIND => println!("{}", basalt_net::BEHIND),
        Err(_) => println!("Balances could not be refreshed. Run basalt assets."),
        Ok(()) => {}
    }
    println!();
}

fn progress_line(line: &str) {
    println!("{line}");
    std::io::stdout().flush().ok();
}

fn address_arg(text: &str) -> Result<Pubkey, Fail> {
    Ok(Pubkey(basalt_wire::recipient_address(text)?))
}

/// Refuses a token or Core asset recipient that cannot hold what is sent; `blocked` adds the wallet, the program and the sent addresses.
fn asset_recipient<R: Reader + ?Sized>(
    rpc: &R,
    program: &Pubkey,
    recipient: &Pubkey,
    blocked: &[Pubkey],
    core: bool,
) -> Result<(), Error> {
    use basalt_assets::{ASSOCIATED_TOKEN, MPL_CORE, SYSTEM, TOKEN, TOKEN_2022};
    let refused = |text: &str| Err(Error::Refused(text.to_string()));
    if [SYSTEM, TOKEN, TOKEN_2022, ASSOCIATED_TOKEN, MPL_CORE]
        .iter()
        .chain(blocked)
        .any(|address| address == recipient)
    {
        return refused("Choose a different recipient address.");
    }
    let sent = if core { "the asset" } else { "tokens" };
    let Some(account) = flow::recipient_account(rpc, recipient, sent)? else {
        return Ok(());
    };
    if flow::token_owned(&account) {
        return refused("This address is a token account or a mint, not a wallet address. Use the address of the wallet that owns it.");
    }
    if (account.owner == SYSTEM && account.data.is_empty())
        || flow::wallet_account(&account, program)
    {
        return Ok(());
    }
    refused(if core {
        "This address cannot receive this asset. Choose another recipient."
    } else {
        "This address cannot receive tokens. Choose another recipient."
    })
}

/// Sends SOL, a token or a Core asset.
pub fn send(
    args: &Args,
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    sign: &mut flow::Sign,
) -> Out {
    let fee_address = fee_pubkey(payer);
    let mut extra_rent = 0;
    let mut reopen_rent = 0;
    let mut token_addresses: Vec<(&str, Pubkey, u8)> = Vec::new();
    let named = args.text("recipient").unwrap_or_default();
    let (token, asset, collection) = (
        args.bytes("token"),
        args.bytes("asset"),
        args.bytes("collection"),
    );
    let amount_text = args.text("amount");
    if named == "fees" && (token.is_some() || asset.is_some()) {
        return refuse("Use fees as a recipient only for SOL.");
    }
    let recipient = if named == "fees" {
        fee_address
    } else {
        address_arg(named)?
    };
    if collection.is_some() && asset.is_none() {
        return refuse("Use --collection with --asset.");
    }
    let raw = args.flag("raw");
    let mut description;
    let mut rows: Vec<(&'static str, String)> = Vec::new();
    let mut paid = "";
    let mut build: Box<flow::BuildAction> = if let Some(asset) = asset {
        if amount_text.is_some() || raw {
            return refuse("For a Core asset, give its address with --asset and omit the amount.");
        }
        let asset = Pubkey(asset);
        let call = basalt_assets::prepare_core(
            rpc,
            &wallet.address,
            &fee_address,
            &asset,
            &recipient,
            collection.map(Pubkey),
        )
        .map_err(|e| on_network(e, rpc.profile.name))?;
        asset_recipient(
            rpc,
            program,
            &recipient,
            &[wallet.address, *program, asset, call.accounts[1].pubkey],
            true,
        )?;
        flow::dry_run(rpc, &fee_address, std::slice::from_ref(&call))?;
        description =
            format!("Send one Core asset {asset} to {recipient}.\nThe fee address is the payer named to the Core program.");
        rows.push(("Send", format!("Core asset {asset}")));
        paid = " and is the Core payer";
        Box::new(execute_builder(wallet, program, fee_address, call, vec![]))
    } else if amount_text.is_none() {
        return refuse("Enter the amount to send.");
    } else if let Some(mint) = token {
        let mint = Pubkey(mint);
        let details =
            basalt_assets::mint_details(rpc, &mint).map_err(|e| on_network(e, rpc.profile.name))?;
        let decimals = details.decimals;
        let amount = send_amount(amount_text.unwrap_or_default(), decimals, raw)?;
        let prepared = basalt_assets::prepare_token(
            rpc,
            &wallet.address,
            &fee_address,
            &mint,
            &recipient,
            amount,
            &details,
        )?;
        asset_recipient(
            rpc,
            program,
            &recipient,
            &[wallet.address, *program, mint],
            false,
        )?;
        flow::dry_run(
            rpc,
            &fee_address,
            &[prepared.setup.clone(), prepared.transfer.clone()],
        )?;
        description = format!(
            "Send {} of token {mint} to {recipient}.",
            describe_token(amount, decimals)
        );
        let units = |raw: u64| basalt_wire::display_amount(raw, decimals);
        rows.push(("Send", format!("{} of token {mint}", units(amount))));
        if prepared.fee > 0 {
            rows.push((
                "Receives",
                format!(
                    "{} (the token charges {})",
                    units(amount - prepared.fee),
                    units(prepared.fee)
                ),
            ));
            description += &format!(
                "\nThe token charges {}. The recipient gets {}.",
                describe_token(prepared.fee, decimals),
                describe_token(amount - prepared.fee, decimals)
            );
        }
        if prepared.missing {
            let account = read_account(rpc, &prepared.setup.accounts[1].pubkey)?;
            let rent = minimum_balance(rpc, details.space)?;
            (extra_rent, reopen_rent) = rent_split(rent, account.map_or(0, |a| a.lamports));
            description += &format!(
                "\nThe recipient needs a token account. It keeps {} lamports, with {} from the fee address.",
                grouped(rent),
                grouped(extra_rent)
            );
            if extra_rent < rent {
                description += &format!(
                    "\nIf that address is emptied before the send lands, the fee address pays all {} lamports.",
                    grouped(rent)
                );
            }
            let mut text = format!(
                "{} SOL for the recipient's new token account",
                sol(rent.into())
            );
            if extra_rent < rent {
                text += &format!(
                    "; {} SOL of it from the fee key, up to all of it if that address is emptied before the send lands",
                    sol(extra_rent.into())
                );
            }
            rows.push(("Account", text));
        } else {
            reopen_rent = minimum_balance(rpc, details.space)?;
            description += &format!(
                "\nIf the recipient closes that token account before the send lands, reopening it takes {} lamports from the fee address.",
                grouped(reopen_rent)
            );
            rows.push((
                "Reopen",
                format!(
                    "{} SOL from the fee key if the recipient closes its token account before the send lands",
                    sol(reopen_rent.into())
                ),
            ));
        }
        token_addresses.push(("Wallet", prepared.transfer.accounts[0].pubkey, decimals));
        token_addresses.push(("Recipient", prepared.transfer.accounts[2].pubkey, decimals));
        Box::new(execute_builder(
            wallet,
            program,
            fee_address,
            prepared.transfer,
            vec![prepared.setup],
        ))
    } else {
        let amount = send_amount(amount_text.unwrap_or_default(), 9, raw)?;
        check_spendable(rpc, wallet, amount.into(), None)?;
        let rent = payee_cost(rpc, &wallet.address, program, &recipient, amount)?;
        description = format!("Send {} to {recipient}.", describe_sol(amount));
        rows.push(("Send", format!("{} SOL", sol(amount.into()))));
        if rent > 0 {
            description += &format!(
                "\nThe recipient's new SOL address keeps {} lamports from this payment.",
                grouped(rent)
            );
            rows.push((
                "Rent",
                format!(
                    "{} SOL of it stays in the recipient's new address as its minimum",
                    sol(rent.into())
                ),
            ));
        }
        let scope: [u8; 128] = wallet.scope(program).try_into().unwrap();
        Box::new(move |receipt: &Pubkey, expiry| {
            let ix = basalt_wire::withdraw(
                program,
                &wallet.address,
                &recipient,
                receipt,
                &fee_address,
                amount,
                wallet.nonce,
                expiry,
            )?;
            Ok((
                vec![ix],
                withdraw_message(
                    &scope,
                    &fee_address.0,
                    &recipient.0,
                    amount,
                    wallet.nonce,
                    expiry,
                ),
            ))
        })
    };
    if wallet.head != [0; 32] {
        description += "\nThis also cancels the remaining payments of the current plan.";
        rows.push((
            "Plan",
            "this send cancels the remaining payments of the current plan".into(),
        ));
    }
    let to = if named == "fees" {
        format!("your fee key {recipient}")
    } else {
        recipient.to_string()
    };
    rows.insert(1, ("To", to));
    rows.insert(0, ("From", wallet.address.to_string()));
    let network = crate::session::network(&rpc.profile);
    let mut approve_send = |cost: &Map<String, Value>| {
        let mut cost = cost.clone();
        cost.insert("reopen_rent".into(), json!(reopen_rent));
        if args.flag("guided") {
            review(args, &network, &rows, paid, &cost)
        } else {
            approve(args, &description, &cost)
        }
    };
    let price = args.number("priority_fee").unwrap_or(0);
    let mut result = object(
        flow::relay(
            rpc,
            program,
            wallet,
            payer,
            &mut build,
            sign,
            &mut approve_send,
            &mut |line: &str| progress_line(line),
            price,
            None,
            extra_rent,
        )
        .map_err(relayed)?,
    );
    show_result(
        rpc,
        program,
        wallet,
        &fee_address,
        &rpc.profile,
        &mut result,
        &token_addresses,
    );
    if let Some(asset) = asset {
        println!(
            "Core asset {} was transferred to {recipient}.",
            Pubkey(asset)
        );
    }
    Ok(Value::Object(result))
}

fn plan_json(plan: &basalt_wire::Plan) -> Map<String, Value> {
    let payments: Vec<Value> = plan
        .payments
        .iter()
        .map(|p| {
            json!({"recipient": p.recipient, "amount": p.amount, "nonce": p.nonce,
                   "next": hex(&p.next), "claim_data": hex(&p.claim_data)})
        })
        .collect();
    let mut out = Map::new();
    out.insert("head".into(), json!(hex(&plan.head)));
    out.insert("authorize_data".into(), json!(hex(&plan.authorize_data)));
    out.insert("payments".into(), json!(payments));
    out
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Installs or cancels a payment plan.
pub fn install_plan(
    args: &Args,
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    sign: &mut flow::Sign,
) -> Out {
    let payments = args.payments();
    let slot = basalt_net::current_slot(rpc)?;
    let expires = match args.number("expires") {
        Some(expires) => expires,
        None => slot.checked_add(1500).ok_or_else(network)?,
    };
    let scope: [u8; 128] = wallet.scope(program).try_into().unwrap();
    let sponsor = fee_pubkey(payer);
    let (request, plan) = payment_plan(&scope, &sponsor.0, wallet.nonce, expires, &payments)?;
    let details = plan_json(&plan);
    let from = format!("From wallet {}.\n", wallet.address);
    let mut description = from.clone() + "Cancel the current payment plan.";
    if !payments.is_empty() {
        let total: u128 = payments.iter().map(|(_, a)| *a as u128).sum();
        check_spendable(rpc, wallet, total, Some(121))?;
        let mut opened = Vec::new();
        for (recipient, amount) in &payments {
            if !opened.contains(recipient) {
                payee_cost(rpc, &wallet.address, program, &Pubkey(*recipient), *amount)?;
                opened.push(*recipient);
            }
        }
        description = from
            + "Install this payment plan. Its payments run in order, each when it is submitted.";
        description += &plan_window(expires, slot);
        for item in &plan.payments {
            description += &format!("\nPay {} to {}.", describe_sol(item.amount), item.recipient);
        }
        if wallet.head != [0; 32] {
            description += "\nThis replaces the current plan: its remaining payments can no longer be claimed.";
        }
        if wallet.size < 121 {
            let extra = minimum_balance(rpc, 121)?
                .checked_sub(minimum_balance(rpc, 81)?)
                .ok_or_else(network)?;
            description += &format!(
                "\nKeep {} more lamports at the wallet address to store the plan.",
                grouped(extra)
            );
        }
    }
    let mut build = |receipt: &Pubkey, _expiry| {
        Ok((
            vec![basalt_wire::authorize(
                program,
                &wallet.address,
                receipt,
                &sponsor,
                &plan.authorize_data,
            )],
            request.clone(),
        ))
    };
    let mut confirm_plan = |cost: &Map<String, Value>| {
        approve(args, &description, cost)?;
        if !plan.payments.is_empty() {
            progress_line("Payments, valid once the plan is installed:");
        }
        for item in &plan.payments {
            progress_line(&basalt_net::py_json(
                &json!({"recipient": item.recipient, "amount": item.amount,
                                                   "nonce": item.nonce, "next": hex(&item.next)}),
            ));
        }
        Ok(())
    };
    let price = args.number("priority_fee").unwrap_or(0);
    let mut result = object(
        flow::relay(
            rpc,
            program,
            wallet,
            payer,
            &mut build,
            sign,
            &mut confirm_plan,
            &mut |line: &str| progress_line(line),
            price,
            Some(expires),
            0,
        )
        .map_err(relayed)?,
    );
    show_result(
        rpc,
        program,
        wallet,
        &fee_pubkey(payer),
        &rpc.profile,
        &mut result,
        &[],
    );
    for item in &plan.payments {
        println!(
            "{} {} {} --request {} --next {} --wallet {}",
            command_text(args, "claim", None, false),
            item.recipient,
            item.amount,
            item.nonce,
            hex(&item.next),
            wallet.address
        );
    }
    if !plan.payments.is_empty() && !rpc_note(args).is_empty() {
        println!("{}", rpc_note(args).trim_start());
    }
    result.extend(details);
    Ok(Value::Object(result))
}

/// Sends the next payment of an installed plan.
pub fn claim(args: &Args, rpc: &Rpc, program: &Pubkey, wallet: &Vault, payer: &SigningKey) -> Out {
    if wallet.head == [0; 32] {
        return refuse("There is no active payment plan. Run basalt plan to install one.");
    }
    basalt_net::check_expiry(rpc, wallet.expiry)?;
    let recipient = Pubkey(args.bytes("recipient").unwrap());
    let (amount, number, next) = (
        args.number("amount").unwrap(),
        args.number("request").unwrap(),
        args.bytes("next").unwrap(),
    );
    let request = basalt_wire::pay_message(
        &wallet.scope(program),
        &recipient.0,
        amount,
        number,
        wallet.expiry,
        &next,
    );
    let digest: [u8; 32] = <sha2::Sha256 as sha2::Digest>::digest(&request).into();
    if wallet.nonce != number || digest != wallet.head {
        return refuse(
            "That payment is not next in the plan. Check the commands printed by basalt plan.",
        );
    }
    check_spendable(rpc, wallet, amount.into(), None)?;
    let rent = payee_cost(rpc, &wallet.address, program, &recipient, amount)?;
    let mut description = format!("Pay {} to {recipient}.", describe_sol(amount));
    if rent > 0 {
        description += &format!(
            "\nThe recipient's new SOL address keeps {} lamports from this payment.",
            grouped(rent)
        );
    }
    description += &format!(
        "\nThe payment comes from wallet {}.\nThe fee key {} pays the fees.",
        wallet.address,
        fee_pubkey(payer)
    );
    let price = args.number("priority_fee").unwrap_or(0);
    let cost = flow::fee_quote(rpc, &fee_pubkey(payer), 1, price)?;
    let mut shown = cost.clone();
    for name in [
        "receipt_refund",
        "receipt_top_up",
        "vault_rent",
        "vault_top_up",
        "new_account_rent",
    ] {
        shown.insert(name.into(), json!(0));
    }
    approve(args, &description, &shown)?;
    basalt_net::check_expiry(rpc, wallet.expiry)?;
    let ix = basalt_wire::claim(program, &wallet.address, &recipient, amount, number, &next);
    let signature = flow::submit(rpc, "payment", &[ix], payer, price)?;
    let mut result = Map::new();
    result.insert("signature".into(), json!(signature));
    result.insert("cost".into(), Value::Object(cost));
    show_result(
        rpc,
        program,
        wallet,
        &fee_pubkey(payer),
        &rpc.profile,
        &mut result,
        &[],
    );
    Ok(Value::Object(result))
}

/// Closes the wallet's token account for a mint and returns its lamports.
pub fn close_token(
    args: &Args,
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
    sign: &mut flow::Sign,
) -> Out {
    let mint = Pubkey(args.bytes("token").unwrap());
    let close = basalt_assets::prepare_close(rpc, &wallet.address, &mint)
        .map_err(|e| on_network(e, rpc.profile.name))?;
    let sponsor = fee_pubkey(payer);
    flow::dry_run(rpc, &sponsor, std::slice::from_ref(&close.instruction))?;
    let mut description = format!(
        "Close {}token account {} of token {mint} and return {} lamports to {}.",
        if close.native { "" } else { "empty " },
        close.address,
        grouped(close.lamports),
        wallet.address
    );
    if wallet.head != [0; 32] {
        description += "\nThis also cancels the remaining payments of the current plan.";
    }
    let mut build = execute_builder(wallet, program, sponsor, close.instruction.clone(), vec![]);
    let mut approve_close = |cost: &Map<String, Value>| approve(args, &description, cost);
    let price = args.number("priority_fee").unwrap_or(0);
    let mut result = object(
        flow::relay(
            rpc,
            program,
            wallet,
            payer,
            &mut build,
            sign,
            &mut approve_close,
            &mut |line: &str| progress_line(line),
            price,
            None,
            0,
        )
        .map_err(relayed)?,
    );
    show_result(
        rpc,
        program,
        wallet,
        &sponsor,
        &rpc.profile,
        &mut result,
        &[],
    );
    let signature = result["signature"].as_str().unwrap_or_default().to_string();
    let returned = basalt_net::settled(rpc, &signature, &wallet.address, false);
    println!(
        "Returned {}{} lamports to {}.",
        if returned.is_none() { "about " } else { "" },
        grouped(returned.unwrap_or(close.lamports)),
        wallet.address
    );
    result.insert("closed_account".into(), json!(close.address.to_string()));
    result.insert(
        "returned_lamports".into(),
        json!(returned.unwrap_or(close.lamports)),
    );
    result.insert("settled".into(), json!(returned.is_some()));
    Ok(Value::Object(result))
}

/// Signs a payment or a plan without the network.
pub fn offline(args: &Args, key: &[u8; 32], profile: &Profile, sign: &mut flow::Sign) -> Out {
    let domain = args.bytes("domain").unwrap_or(profile.domain);
    let program = args.bytes("program").unwrap_or(profile.program.0);
    if profile.endpoint.is_some() && (domain, program) != (profile.domain, profile.program.0) {
        return refuse(format!(
            "The chosen wallet program does not match {}. Use --local for a test deployment.",
            profile.name
        ));
    }
    for public in [basalt_net::mainnet(), basalt_net::devnet()] {
        if profile.name == "local" && (domain, program) == (public.domain, public.program.0) {
            return refuse(format!(
                "This wallet program is the one of {0}. Use --network {0}.",
                public.name
            ));
        }
    }
    let address = vault_address(key, &domain, &program)?.0;
    if args.bytes("vault").is_some_and(|vault| vault != address) {
        return refuse("The wallet address does not match this key and network.");
    }
    let expires = args.number("expires").unwrap_or(0);
    if expires == 0 {
        return refuse("Set --expires to the request's expiry slot.");
    }
    let Some(sponsor) = args.bytes("sponsor") else {
        return refuse("Set --sponsor to the fee address that will send the request.");
    };
    if sponsor == [0; 32] || sponsor == address || sponsor == program {
        return refuse(
            "The sponsor is the fee address that will send the request. Check --sponsor.",
        );
    }
    let mut scope = [0u8; 128];
    for (i, part) in [domain, program, address, *key].iter().enumerate() {
        scope[32 * i..32 * i + 32].copy_from_slice(part);
    }
    let nonce = args.number("request").unwrap_or(0);
    let mut fields = Map::new();
    fields.insert("sponsor".into(), json!(Pubkey(sponsor).to_string()));
    let (request, extra) = if args.command == "plan" {
        let (request, plan) = payment_plan(&scope, &sponsor, nonce, expires, &args.payments())?;
        (request, plan_json(&plan))
    } else {
        let recipient = args.bytes("recipient").unwrap();
        let amount = args.number("amount").unwrap();
        fields.insert("recipient".into(), json!(Pubkey(recipient).to_string()));
        fields.insert("amount".into(), json!(amount));
        (
            withdraw_message(&scope, &sponsor, &recipient, amount, nonce, expires),
            Map::new(),
        )
    };
    fields.insert("request".into(), json!(nonce));
    fields.insert("last_slot".into(), json!(expires));
    fields.insert("wallet".into(), json!(Pubkey(address).to_string()));
    fields.insert("program".into(), json!(Pubkey(program).to_string()));
    fields.insert("domain".into(), json!(hex(&domain)));
    let (digest, signature) = sign(&request)?;
    let mut out = Map::new();
    out.insert("public_key".into(), json!(hex(key)));
    out.insert("digest".into(), json!(hex(&digest)));
    out.insert("signature".into(), json!(hex(&signature)));
    out.extend(fields);
    out.extend(extra);
    println!("{}", basalt_net::py_json(&Value::Object(out)));
    Ok(Value::Null)
}

/// A request digest and its signature.
pub type Signed = ([u8; 32], Vec<u8>);

/// The signer of wallet requests; a debug build replays `BASALT_TEST_SIGNATURES` when set.
pub fn signer(
    pem: zeroize::Zeroizing<Vec<u8>>,
    key: [u8; 32],
) -> impl Fn(&[u8]) -> Result<Signed, Error> {
    #[cfg(debug_assertions)]
    let recorded: std::cell::RefCell<Vec<Vec<u8>>> = std::cell::RefCell::new(
        std::env::var("BASALT_TEST_SIGNATURES")
            .ok()
            .and_then(|path| std::fs::read_to_string(path).ok())
            .map(|text| text.split_whitespace().rev().map(unhex).collect())
            .unwrap_or_default(),
    );
    move |request: &[u8]| {
        #[cfg(debug_assertions)]
        if let Some(signature) = recorded.borrow_mut().pop() {
            OPENED.lock().unwrap_or_else(|e| e.into_inner()).take();
            return Ok((basalt_keys::request_digest(&key, request)?, signature));
        }
        if basalt_keys::is_encrypted(&pem) {
            return basalt_keys::sign_request(&opened_key(&pem)?, &key, request);
        }
        basalt_keys::sign_request(&pem, &key, request)
    }
}

#[cfg(debug_assertions)]
fn unhex(text: &str) -> Vec<u8> {
    (0..text.len() / 2)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap_or(0))
        .collect()
}

/// The text when a loaded key differs from the one the session screen shows.
pub const CHANGED: &str = "The key files changed. Check the wallet shown now, then choose again.";

/// Refuses when the session screen showed another address than the loaded key's.
pub fn same_as_shown(shown: Option<&str>, loaded: &Pubkey) -> Result<(), Fail> {
    match shown {
        Some(shown) if shown != loaded.to_string() => refuse(CHANGED),
        _ => Ok(()),
    }
}

/// The PEM, public key and address of a wallet key file.
pub type WalletKey = (zeroize::Zeroizing<Vec<u8>>, [u8; 32], Pubkey);

/// The wallet address, its key and its PEM, read from the key file.
pub fn wallet_key(key_path: &Path, profile: &Profile) -> Result<WalletKey, Fail> {
    let pem = open_key(key_path)?;
    let key = public_key(&pem)?;
    let address = vault_address(&key, &profile.domain, &profile.program.0)?;
    Ok((pem, key, address))
}

/// The refusal when another process holds the wallet's send lock.
pub const LOCKED: &str =
    "Another Basalt command is already sending for this wallet. Wait for it to finish.";

/// Takes the wallet's send lock in its state folder, held until the file is dropped; refused at once when another process holds it.
pub fn wallet_lock(folder: &Path, wallet: &Pubkey) -> Result<std::fs::File, Error> {
    lock_file(&folder.join(format!("lock-{wallet}")))
}

/// Takes an OS lock on this file, created empty when missing, held until the file is dropped; refused at once when another process holds it.
fn lock_file(path: &Path) -> Result<std::fs::File, Error> {
    let failed = |error: std::io::Error| {
        Error::Invalid(format!(
            "Could not open the lock file {}: {error}",
            basalt_base::shown_path(path)
        ))
    };
    let mut options = std::fs::OpenOptions::new();
    options.read(true).write(true).create(true).truncate(false);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600).custom_flags(libc::O_NOFOLLOW);
    }
    #[cfg(windows)]
    if std::fs::symlink_metadata(path).is_ok_and(|meta| !meta.file_type().is_file()) {
        return Err(failed(std::io::Error::other("expected a regular file")));
    }
    let file = options.open(path).map_err(failed)?;
    match file.try_lock() {
        Ok(()) => Ok(file),
        Err(std::fs::TryLockError::WouldBlock) => Err(Error::Refused(LOCKED.to_string())),
        Err(std::fs::TryLockError::Error(error)) => Err(failed(error)),
    }
}

/// Runs a parsed command.
pub fn run(args: &Args, profile: &Profile, key_path: Option<PathBuf>, fee_path: &Path) -> Out {
    let network_label = match profile.name {
        "local" => "Local network for test SOL.",
        "devnet" => "Devnet for test SOL.",
        _ => "Mainnet.",
    };
    let command = args.command.as_str();
    drop(Slots);
    let _slots = Slots;
    crate::password::from_stdin(args.flag("password_stdin"));
    let offline_plan = command == "plan" && args.number("request").is_some();
    if command == "plan" && !offline_plan {
        if args.bytes("sponsor").is_some() {
            return refuse("Use --sponsor with --request to sign a plan offline.");
        }
        if ["domain", "program", "vault"]
            .iter()
            .any(|f| args.bytes(f).is_some())
        {
            return refuse("Use the selected network to install a plan.");
        }
    }
    let sends = matches!(
        command,
        "send" | "reclaim" | "close-token" | "plan" | "claim"
    ) && !offline_plan;
    if sends {
        if let Some(text) = send_notice(profile)? {
            return refuse(text);
        }
    }
    if matches!(command, "new" | "address") {
        eprintln!("{network_label}\n");
    }
    *RECLAIM.lock().unwrap_or_else(|e| e.into_inner()) = Some((
        command_text(args, "reclaim", Some(&fee_path.display().to_string()), true),
        rpc_note(args),
    ));
    flow::stop::shape_with(reclaim_shaped);
    if let Some(key) = key_path.as_deref() {
        flow::pending::pending_in(&crate::state_folder(key), profile.name);
    }
    let key_path = key_path.unwrap_or_default();
    if command == "import" {
        let paths: Vec<PathBuf> = ["path", "path2"]
            .iter()
            .filter_map(|dest| args.text(dest).map(crate::expand))
            .collect();
        return crate::import::import(&paths, &key_path, fee_path, profile);
    }
    if command == "new" {
        return new(args, profile, &key_path, fee_path);
    }
    if command == "encrypt" {
        return encrypt(&key_path, profile);
    }
    if command == "decrypt" {
        return decrypt(&key_path, profile);
    }
    if command == "keygen" {
        println!("{{\"public_key\": \"{}\"}}", hex(&create_key(&key_path)?));
        return Ok(Value::Null);
    }
    let explicit_reclaim = command == "reclaim" && args.bytes("wallet").is_some();
    let explicit_claim = command == "claim" && args.bytes("wallet").is_some();
    let owned = if explicit_reclaim || explicit_claim {
        None
    } else {
        Some(wallet_key(&key_path, profile)?)
    };
    let _lock = match (sends, key_path.as_os_str().is_empty()) {
        (true, false) => {
            let wallet = args
                .bytes("wallet")
                .map(Pubkey)
                .or(owned.as_ref().map(|owned| owned.2));
            wallet
                .map(|wallet| wallet_lock(&crate::state_folder(&key_path), &wallet))
                .transpose()?
        }
        _ => None,
    };
    if let (Some((shown, _)), Some((_, _, address))) = (&args.expect, &owned) {
        same_as_shown(Some(shown), address)?;
    }
    let signs = matches!(command, "send" | "close-token" | "plan" | "sign");
    if let Some((pem, _, _)) = owned.as_ref().filter(|o| signs && is_encrypted(&o.0)) {
        crate::password::askable()?;
        let asks = !args.flag("yes") && command != "sign" && !offline_plan;
        if crate::password::stdin_given() && asks {
            return refuse("Add --yes to run this command without a prompt.");
        }
        if asks {
            let action = match command {
                "close-token" => "close",
                "plan" if args.flag("cancel") => "cancel",
                "plan" => "start",
                _ => "send",
            };
            *SEALED.lock().unwrap_or_else(|e| e.into_inner()) = Some((pem.clone(), action));
        }
    }
    if command == "address" {
        let (_, _, address) = owned.as_ref().unwrap();
        let tty = std::io::stdout().is_terminal();
        let say = |line: String| {
            if tty {
                println!("{line}")
            } else {
                eprintln!("{line}")
            }
        };
        if !tty {
            println!("{address}");
        }
        say(format!("Wallet address, where you receive: {address}"));
        if fee_path.exists() {
            say(String::new());
            say(format!(
                "Fee address, pays for your sends: {}",
                fee_pubkey(&read_fee_key(fee_path)?)
            ));
        }
        return Ok(Value::Null);
    }
    if command == "sign" || (command == "plan" && args.number("request").is_some()) {
        let (pem, key, _) = owned.unwrap();
        return offline(args, &key, profile, &mut signer(pem, key));
    }
    let (rpc, program) = basalt_net::open(profile)?;
    let payer = match command {
        "reclaim" => Some(read_fee_key(fee_path)?),
        "assets" if !lexists(fee_path) => None,
        "assets" => Some(read_fee_key(fee_path)?),
        _ => Some(ensure_fee_key(&rpc, fee_path)?),
    };
    if let (Some((_, shown)), Some(payer)) = (&args.expect, &payer) {
        same_as_shown(shown.as_deref(), &fee_pubkey(payer))?;
    }
    progress_line(&format!("{network_label}\n"));
    let wallet = if explicit_claim {
        Some(flow::stored_vault(
            &rpc,
            &program,
            &Pubkey(args.bytes("wallet").unwrap()),
        )?)
    } else if explicit_reclaim {
        None
    } else {
        let (_, key, address) = owned.as_ref().unwrap();
        Some(flow::vault_state(
            &rpc,
            &program,
            &profile.domain,
            key,
            address,
        )?)
    };
    if command == "assets" {
        let fee_address = payer.as_ref().map(fee_pubkey);
        let wallet = wallet.unwrap();
        let balances = print_sol(&rpc, &wallet, fee_address.as_ref())?;
        let mut listing = basalt_assets::list_tokens(&rpc, &wallet.address)?;
        let all = args.flag("all");
        if all || args.flag("verbose") {
            listing.tokens.extend(listing.empty.iter().cloned());
            listing.tokens.sort_by_key(|t| (t.mint, t.address));
        }
        basalt_assets::describe_listing(&rpc, &mut listing.tokens)?;
        let tokens = &listing.tokens;
        println!();
        if let Some(count) = listing.over {
            println!("{}", crate::fit(&basalt_assets::over_limit_text(count)));
        }
        for token in tokens.iter().filter(|t| all || t.amount > 0) {
            let tail = if token.associated {
                "."
            } else {
                ", a token account that send and close-token do not use."
            };
            let units = match token.unread {
                true => token_units(token),
                false => format!(
                    "{} ({} base units)",
                    token_units(token),
                    grouped(token.amount)
                ),
            };
            println!(
                "Token {} has {units} in {}{tail}",
                token.mint, token.address
            );
        }
        if !all && !listing.empty.is_empty() {
            println!(
                "{} empty token accounts. basalt assets --all lists them.",
                listing.empty.len()
            );
        }
        if listing.over.is_some() || !tokens.is_empty() || !listing.empty.is_empty() {
            println!();
        }
        match &fee_address {
            Some(fee_address) => print_fee_budget(&flow::fee_budget(&rpc, fee_address)?),
            None => println!("{}", crate::fit(&no_fee_line(fee_path))),
        }
        let mut out = Map::new();
        out.insert("wallet".into(), json!(wallet.address.to_string()));
        out.insert(
            "tokens".into(),
            Value::Array(listing.tokens.iter().map(token_json).collect()),
        );
        if let Value::Object(balances) = balances {
            out.extend(balances);
        }
        return Ok(Value::Object(out));
    }
    let payer = payer.unwrap();
    if command == "reclaim" {
        return reclaim_command(args, &rpc, &program, wallet.as_ref(), &payer, fee_path);
    }
    let wallet = wallet.unwrap();
    let mut sign: Box<flow::Sign> = match owned {
        Some((pem, key, _)) if command != "claim" => Box::new(signer(pem, key)),
        _ => Box::new(|_: &[u8]| Err(Error::Invalid("no wallet key".into()))),
    };
    let sign = sign.as_mut();
    match command {
        "send" => send(args, &rpc, &program, &wallet, &payer, sign),
        "plan" => install_plan(args, &rpc, &program, &wallet, &payer, sign),
        "claim" => claim(args, &rpc, &program, &wallet, &payer),
        _ => close_token(args, &rpc, &program, &wallet, &payer, sign),
    }
}

/// `reclaim`: returns the deposit of an interrupted send.
pub fn reclaim_command(
    args: &Args,
    rpc: &Rpc,
    program: &Pubkey,
    wallet: Option<&Vault>,
    payer: &SigningKey,
    fee_path: &Path,
) -> Out {
    let _ = fee_path;
    let explicit = args.bytes("wallet").is_some();
    if explicit != args.number("request").is_some() {
        return refuse("Give both the wallet address and request number, or omit both.");
    }
    let target = args
        .bytes("wallet")
        .map(Pubkey)
        .unwrap_or_else(|| wallet.unwrap().address);
    let last = args
        .number("request")
        .unwrap_or_else(|| wallet.unwrap().nonce);
    let first = if explicit {
        last
    } else {
        last.saturating_sub(EARLIER)
    };
    let mut approve_reclaim = |cost: &Map<String, Value>| {
        approve(args, "Return the deposit from the interrupted send.", cost)
    };
    let price = args.number("priority_fee").unwrap_or(0);
    let mut reclaim_at = |number: u64| -> Result<Map<String, Value>, Fail> {
        Ok(object(flow::reclaim(
            rpc,
            program,
            payer,
            &target,
            number,
            &mut approve_reclaim,
            price,
        )?))
    };
    let mut result = reclaim_at(last)?;
    let waiting = n(&result, "refunded_lamports") > 0;
    for earlier in (first..last).rev().filter(|_| !waiting) {
        if receipt_lamports(rpc, program, &target, earlier, payer)? > 0 {
            result = reclaim_at(earlier)?;
            break;
        }
    }
    let refunded = n(&result, "refunded_lamports");
    if refunded > 0 {
        println!(
            "Confirmed {}",
            result["signature"].as_str().unwrap_or_default()
        );
        println!();
        let settled = result
            .get("settled")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        println!(
            "Returned {}{} lamports to {}.",
            if settled { "" } else { "about " },
            grouped(refunded),
            fee_pubkey(payer)
        );
    } else {
        let requests = if first == last {
            format!("request {last}")
        } else {
            format!("requests {first}–{last}")
        };
        println!(
            "No deposit is waiting for {requests} of wallet {target} under fee key {}.",
            fee_pubkey(payer)
        );
    }
    Ok(Value::Object(result))
}

/// The amount from base units and decimals, labelled when the mint scales its displayed amount.
pub fn token_units(token: &basalt_assets::TokenEntry) -> String {
    if token.unread {
        return format!("{} base units, mint not readable", grouped(token.amount));
    }
    let computed = basalt_wire::display_amount(token.amount, token.decimals);
    if token.scaled {
        format!("{computed} (unscaled)")
    } else {
        computed
    }
}

fn token_json(token: &basalt_assets::TokenEntry) -> Value {
    json!({"address": token.address.to_string(), "token_program": token.token_program.to_string(),
           "mint": token.mint.to_string(), "associated": token.associated, "amount": token.amount,
           "decimals": token.decimals, "ui_amount": basalt_wire::display_amount(token.amount, token.decimals)})
}

/// How many requests before the current one a bare `reclaim` looks at.
const EARLIER: u64 = 16;

/// Lamports of the deposit an interrupted send left behind for this wallet and fee key; 0 when none.
pub fn waiting_deposit(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Vault,
    payer: &SigningKey,
) -> Result<u64, Fail> {
    receipt_lamports(rpc, program, &wallet.address, wallet.nonce, payer)
}

/// Lamports of the receipt this fee key paid for one request of a wallet; 0 when none.
fn receipt_lamports(
    rpc: &Rpc,
    program: &Pubkey,
    wallet: &Pubkey,
    request: u64,
    payer: &SigningKey,
) -> Result<u64, Fail> {
    let (_, receipt) = basalt_wire::receipt_address(
        &payer.to_bytes(),
        &fee_pubkey(payer),
        wallet,
        request,
        program,
    );
    Ok(match read_account(rpc, &receipt)? {
        Some(account) if account.owner == *program => account.lamports,
        _ => 0,
    })
}

/// A new fee key, or the test key when `BASALT_TEST_FEEKEY` names one in a debug build.
pub fn fresh_fee_key() -> Result<SigningKey, Fail> {
    #[cfg(debug_assertions)]
    if let Ok(test) = std::env::var("BASALT_TEST_FEEKEY") {
        return Ok(read_fee_key(Path::new(&test))?);
    }
    Ok(basalt_keys::create_fee_key()?)
}

/// The fee key; when its file is missing, creates it and prints its address and the lamports to put on it.
pub fn ensure_fee_key(rpc: &Rpc, fee_path: &Path) -> Result<SigningKey, Fail> {
    if lexists(fee_path) {
        return Ok(read_fee_key(fee_path)?);
    }
    let payer = fresh_fee_key()?;
    let budget = flow::fee_budget(rpc, &fee_pubkey(&payer))?;
    basalt_keys::save_key(fee_path, basalt_keys::fee_key_json(&payer).as_bytes())?;
    println!(
        "Created the fee key at {}. Put at least {} lamports on its address {} to pay for one send without a priority fee.",
        fee_path.display(),
        grouped(n(&budget, "minimum")),
        fee_pubkey(&payer)
    );
    Ok(payer)
}

/// The plan line naming the last slot a payment can run and the slots left.
fn plan_window(expires: u64, slot: u64) -> String {
    format!(
        "\nPayments can run through slot {expires}, {} slots from now. Submit them earlier.",
        grouped(expires.saturating_sub(slot))
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use basalt_base::AccountMeta;

    #[test]
    fn mainnet_has_its_own_program_and_wallet_address() {
        let (main, dev) = (basalt_net::mainnet(), basalt_net::devnet());
        assert_eq!(
            main.program,
            "BASALLukwuXwv7d2iNsg1DeC6wmooo5GuoUfLzuRdQrz"
                .parse()
                .unwrap()
        );
        assert_eq!(
            dev.program,
            "ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u"
                .parse()
                .unwrap()
        );
        let key = [7u8; 32];
        let address = |p: &basalt_net::Profile| {
            basalt_keys::vault_address(&key, &p.domain, &p.program.0).unwrap()
        };
        assert_ne!(address(&main), address(&dev));
    }

    #[test]
    fn plan_window_names_slots_left_without_minutes() {
        assert_eq!(
            plan_window(401_500, 400_000),
            "\nPayments can run through slot 401500, 1,500 slots from now. Submit them earlier."
        );
        assert!(plan_window(10, 20).contains(", 0 slots from now."));
    }

    #[test]
    fn endpoint_note_follows_the_command() {
        std::env::remove_var("BASALT_RPC");
        let mut args = Args::default();
        args.values
            .insert("network", crate::args::Value::Text("devnet".into()));
        args.values.insert(
            "rpc",
            crate::args::Value::Text("https://rpc.example".into()),
        );
        assert!(
            command_text(&args, "claim", None, false).starts_with("basalt --network devnet claim")
        );
        assert_eq!(rpc_note(&args), " Use the same --rpc.");
        assert_eq!(rpc_note(&Args::default()), "");
        let line = "basalt --network devnet reclaim --fees f.json";
        let note = " Use the same --rpc.";
        assert_eq!(
            with_reclaim(
                "Slot 9. To take back its deposit: basalt reclaim A 3",
                line,
                note
            ),
            format!("Slot 9. To take back its deposit: {line} A 3. Use the same --rpc.")
        );
        assert_eq!(
            with_reclaim("To take back its deposit: basalt reclaim A 3 Earlier attempts paid a fee: s.", line, note),
            format!("To take back its deposit: {line} A 3. Use the same --rpc. Earlier attempts paid a fee: s.")
        );
        assert_eq!(
            with_reclaim("To take back its deposit: basalt reclaim A 3", line, ""),
            format!("To take back its deposit: {line} A 3")
        );
    }

    #[test]
    fn local_signing_refuses_a_public_scope() {
        for public in [basalt_net::mainnet(), basalt_net::devnet()] {
            let mut args = Args::default();
            args.values
                .insert("domain", crate::args::Value::Bytes(public.domain));
            args.values
                .insert("program", crate::args::Value::Bytes(public.program.0));
            args.values.insert("expires", crate::args::Value::Number(9));
            let mut sign = |_: &[u8]| -> Result<([u8; 32], Vec<u8>), Error> { panic!("signed") };
            let fail = offline(&args, &[7; 32], &basalt_net::local(), &mut sign).unwrap_err();
            assert_eq!(
                fail.text,
                format!(
                    "This wallet program is the one of {0}. Use --network {0}.",
                    public.name
                )
            );
        }
    }

    #[test]
    fn offline_signing_needs_the_sponsor() {
        for command in ["sign", "plan"] {
            let mut args = Args {
                command: command.into(),
                ..Args::default()
            };
            args.values.insert("request", crate::args::Value::Number(1));
            args.values.insert("expires", crate::args::Value::Number(9));
            args.values.insert("cancel", crate::args::Value::Flag);
            let mut sign = |_: &[u8]| -> Result<([u8; 32], Vec<u8>), Error> { panic!("signed") };
            let fail = offline(&args, &[7; 32], &basalt_net::local(), &mut sign).unwrap_err();
            assert_eq!(
                fail.text,
                "Set --sponsor to the fee address that will send the request."
            );
        }
    }

    #[test]
    fn a_fee_path_beside_the_launcher_name_stays_intact() {
        let line = command_text(
            &Args::default(),
            "reclaim",
            Some("../basalt keys/fees.json"),
            false,
        );
        assert_eq!(
            line,
            "basalt --network mainnet reclaim --fees '../basalt keys/fees.json'"
        );
    }

    #[test]
    fn fee_path_kept_when_chosen() {
        let default = crate::expand("~/.basalt/fees.json").display().to_string();
        let mut args = Args::default();
        args.values
            .insert("fees", crate::args::Value::Text(default.clone()));
        let line = command_text(&args, "reclaim", None, false);
        assert_eq!(
            line,
            format!(
                "basalt --network mainnet reclaim --fees {}",
                quote(&default)
            )
        );
        std::env::set_var("BASALT_FEES", &default);
        let line = command_text(&Args::default(), "reclaim", None, false);
        std::env::remove_var("BASALT_FEES");
        assert_eq!(
            line,
            format!(
                "basalt --network mainnet reclaim --fees {}",
                quote(&default)
            )
        );
    }

    #[test]
    fn rent_of_a_new_address_follows_the_amount_sent() {
        let rows = [
            ("Send", "0.001 SOL".to_string()),
            ("To", "R".to_string()),
            (
                "Rent",
                "0.00089088 SOL of it stays in the recipient's new address as its minimum"
                    .to_string(),
            ),
        ];
        let labels: Vec<&str> = review_rows(&rows, &Map::new(), "")
            .iter()
            .map(|(label, _)| *label)
            .collect();
        assert_eq!(labels, ["Send", "To", "Rent", "Fees", "Paid by"]);
    }

    #[test]
    fn unscaled_label() {
        let token = |scaled| basalt_assets::TokenEntry {
            address: key(1),
            token_program: key(2),
            mint: key(3),
            associated: true,
            amount: 100,
            decimals: 2,
            scaled,
            unread: false,
        };
        assert_eq!(token_units(&token(true)), "1 (unscaled)");
        assert_eq!(token_units(&token(false)), "1");
        let mut unread = token(false);
        unread.unread = true;
        assert_eq!(token_units(&unread), "100 base units, mint not readable");
    }

    fn key(byte: u8) -> Pubkey {
        Pubkey([byte; 32])
    }

    fn call(count: u32) -> Instruction {
        let target = key(9);
        let mut accounts = vec![AccountMeta {
            pubkey: target,
            is_signer: false,
            is_writable: false,
        }];
        for i in 1..count {
            let mut address = [0; 32];
            address[..4].copy_from_slice(&i.to_le_bytes());
            accounts.push(AccountMeta {
                pubkey: Pubkey(address),
                is_signer: false,
                is_writable: true,
            });
        }
        Instruction {
            program_id: target,
            data: b"ix".to_vec(),
            accounts,
        }
    }

    fn action(call: &Instruction) -> Result<Instruction, Error> {
        execute_action(&key(1), &key(2), &key(3), &key(4), call, 7, 8)
    }

    #[test]
    fn counts_the_accounts_of_the_last_transaction() {
        assert_eq!(action(&call(60)).unwrap().accounts.len(), 63);
        assert_eq!(
            action(&call(61)).unwrap_err().to_string(),
            "This call needs 65 accounts in one transaction; the limit is 64. Use fewer distinct accounts."
        );
        let mut twice = call(2);
        twice.accounts.push(AccountMeta {
            is_writable: false,
            ..twice.accounts[1]
        });
        assert_eq!(
            action(&twice).unwrap_err().to_string(),
            "The same account appears twice with different signer or writable flags. Give both entries the same flags."
        );
    }

    #[test]
    fn counts_setup_and_program_ids_of_the_last_transaction() {
        let meta = |byte: u8, writable: bool| AccountMeta {
            pubkey: key(byte),
            is_signer: false,
            is_writable: writable,
        };
        let transfer = Instruction {
            program_id: key(20),
            data: vec![12],
            accounts: vec![meta(5, true), meta(6, false), meta(7, true), meta(2, false)],
        };
        let create = Instruction {
            program_id: key(21),
            data: vec![1],
            accounts: vec![
                meta(4, true),
                meta(7, true),
                meta(8, false),
                meta(6, false),
                meta(22, false),
                meta(20, false),
            ],
        };
        let action = action(&transfer).unwrap();
        let mut keys: Vec<Pubkey> = vec![key(4), key(1)];
        for ix in [&create, &action] {
            keys.push(ix.program_id);
            keys.extend(ix.accounts.iter().map(|m| m.pubkey));
        }
        keys.sort_by_key(|k| k.0);
        keys.dedup();
        assert_eq!(keys.len(), 11);
        assert!(last_fits(&key(1), &key(4), &[create.clone(), action]).is_ok());
        let wide = execute_action(&key(1), &key(2), &key(3), &key(4), &call(60), 7, 8).unwrap();
        assert_eq!(
            last_fits(&key(1), &key(4), &[create, wide]).unwrap_err().to_string(),
            "This call needs 70 accounts in one transaction; the limit is 64. Use fewer distinct accounts."
        );
    }

    #[test]
    fn prefunded_new_token_account_counts_full_rent() {
        assert_eq!(rent_split(2_039_280, 1_000_000), (1_039_280, 1_000_000));
        assert_eq!(rent_split(2_039_280, 5_000_000), (0, 2_039_280));
        assert_eq!(rent_split(2_039_280, 0), (2_039_280, 0));
    }
}

#[cfg(test)]
mod mistakes {
    use super::*;
    use basalt_base::{Account, Reader};

    struct Wallet;

    impl Reader for Wallet {
        fn account(&self, _: &Pubkey) -> Result<Option<Account>, Error> {
            Ok(Some(Account {
                owner: basalt_assets::SYSTEM,
                data: vec![],
                lamports: 1,
            }))
        }
        fn rpc(&self, method: &str, _: Value) -> Result<Value, Error> {
            Err(Error::Rpc(format!(
                "Solana RPC {method}: Invalid param: could not find mint"
            )))
        }
    }

    struct Holder(Option<(&'static str, bool)>, Vec<u8>);

    impl Reader for Holder {
        fn account(&self, _: &Pubkey) -> Result<Option<Account>, Error> {
            unreachable!()
        }
        fn rpc(&self, _: &str, _: Value) -> Result<Value, Error> {
            use base64::{engine::general_purpose::STANDARD, Engine};
            Ok(match self.0 {
                None => json!({"context": {"slot": 1}, "value": null}),
                Some((owner, executable)) => json!({"context": {"slot": 1}, "value": {
                    "data": [STANDARD.encode(&self.1), "base64"], "owner": owner, "lamports": 1, "executable": executable}}),
            })
        }
    }

    #[test]
    fn a_second_signature_from_standard_input_stops() {
        crate::password::from_stdin(true);
        STDIN_READ.store(true, std::sync::atomic::Ordering::Relaxed);
        let refused = opened_key(b"").err().map(|e| e.to_string());
        drop(Slots);
        crate::password::from_stdin(false);
        assert_eq!(refused.as_deref(), Some(NEW_SIGNATURE));
    }

    #[test]
    fn one_send_lock_per_wallet() {
        let dir = std::env::temp_dir().join(format!("basalt-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let wallet = Pubkey([4; 32]);
        let first = wallet_lock(&dir, &wallet).unwrap();
        assert_eq!(
            wallet_lock(&dir, &wallet).unwrap_err(),
            Error::Refused(LOCKED.to_string())
        );
        assert!(wallet_lock(&dir, &Pubkey([5; 32])).is_ok());
        drop(first);
        drop(wallet_lock(&dir, &wallet).unwrap());
        let path = dir.join(format!("lock-{wallet}"));
        assert_eq!(std::fs::metadata(&path).unwrap().len(), 0);
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            assert_eq!(std::fs::metadata(&path).unwrap().mode() & 0o777, 0o600);
            std::fs::remove_file(&path).unwrap();
            std::os::unix::fs::symlink(dir.join("elsewhere"), &path).unwrap();
            assert!(wallet_lock(&dir, &wallet).is_err());
            assert!(!dir.join("elsewhere").exists());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn asset_recipients_that_cannot_hold_are_refused() {
        let (vault, recipient) = (Pubkey([1; 32]), Pubkey([9; 32]));
        let program = Pubkey([3; 32]);
        let basalt = program.to_string();
        let basalt = Box::leak(basalt.into_boxed_str()) as &'static str;
        let check =
            |held: Option<(&'static str, bool)>, data: Vec<u8>, address: &Pubkey, core: bool| {
                asset_recipient(&Holder(held, data), &program, address, &[vault], core)
                    .map_err(|e| e.to_string())
            };
        let other = "11111111111111111111111111111111";
        for address in [
            vault,
            basalt_assets::SYSTEM,
            basalt_assets::TOKEN_2022,
            basalt_assets::MPL_CORE,
        ] {
            assert_eq!(
                check(None, vec![], &address, false).unwrap_err(),
                "Choose a different recipient address."
            );
        }
        assert_eq!(
            check(Some((other, true)), vec![], &recipient, false).unwrap_err(),
            "This address is a program account: the network marks it executable. Only that program's authority could move tokens sent there. Choose another recipient."
        );
        assert_eq!(
            check(Some(("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", false)), vec![], &recipient, true).unwrap_err(),
            "This address is a token account or a mint, not a wallet address. Use the address of the wallet that owns it."
        );
        let wallet = |size: usize| [b"QKEEPV01".to_vec(), vec![0; size - 8]].concat();
        for (owner, data) in [
            ("CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d", vec![]),
            (flow::SYSVAR, vec![]),
            (flow::LOADERS[2], vec![]),
            (basalt, vec![0; 93]),
            ("ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u", vec![]),
            (other, vec![1]),
            (basalt, wallet(93)),
        ] {
            assert_eq!(
                check(Some((owner, false)), data, &recipient, false).unwrap_err(),
                "This address cannot receive tokens. Choose another recipient."
            );
        }
        assert_eq!(
            check(Some((flow::SYSVAR, false)), vec![], &recipient, true).unwrap_err(),
            "This address cannot receive this asset. Choose another recipient."
        );
        for (held, data) in [
            (None, vec![]),
            (Some((other, false)), vec![]),
            (Some((basalt, false)), wallet(81)),
            (Some((basalt, false)), wallet(121)),
        ] {
            assert_eq!(check(held, data, &recipient, false), Ok(()));
        }
    }

    #[test]
    fn mistakes_on_the_key_commands_read_as_plain_sentences() {
        let key = Pubkey([7; 32]);
        let named = |r: Result<(), Error>| on_network(r.unwrap_err(), "mainnet").to_string();
        let cases = [
            (
                send_amount("0", 9, false)
                    .map(drop)
                    .unwrap_err()
                    .to_string(),
                "Enter a positive amount, such as 0.25.".to_string(),
            ),
            (
                basalt_wire::recipient_address("notanaddress")
                    .unwrap_err()
                    .to_string(),
                "notanaddress is not a Solana address.".to_string(),
            ),
            (
                named(basalt_assets::mint_details(&Wallet, &key).map(drop)),
                format!("{key} is not a token mint on mainnet. Check the mint with basalt assets."),
            ),
            (
                named(basalt_assets::prepare_close(&Wallet, &Pubkey([1; 32]), &key).map(drop)),
                format!("{key} is not a token mint on mainnet. Check the mint with basalt assets."),
            ),
            (
                named(
                    basalt_assets::prepare_core(
                        &Wallet,
                        &Pubkey([1; 32]),
                        &Pubkey([2; 32]),
                        &key,
                        &Pubkey([3; 32]),
                        None,
                    )
                    .map(drop),
                ),
                format!("{key} is not a Metaplex Core asset on mainnet."),
            ),
        ];
        for (actual, expected) in cases {
            assert_eq!(actual, expected);
        }
    }
}
