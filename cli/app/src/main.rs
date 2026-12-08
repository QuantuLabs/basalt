//! The Basalt wallet client.

macro_rules! println {
    () => { $crate::emit(false, format_args!("\n")) };
    ($($t:tt)*) => { $crate::emit(false, format_args!("{}\n", format_args!($($t)*))) };
}
macro_rules! print {
    ($($t:tt)*) => { $crate::emit(false, format_args!($($t)*)) };
}
macro_rules! eprintln {
    () => { $crate::emit(true, format_args!("\n")) };
    ($($t:tt)*) => { $crate::emit(true, format_args!("{}\n", format_args!($($t)*))) };
}
macro_rules! eprint {
    ($($t:tt)*) => { $crate::emit(true, format_args!($($t)*)) };
}

mod args;
mod commands;
mod guide;
mod import;
mod keys;
mod password;
mod session;

use args::{parse, Args, Parsed};
use basalt_base::Error;
use basalt_net::{py_json, Profile};
use serde_json::Value;
use std::path::{Component, Path, PathBuf};

/// What `basalt --version` prints.
pub const VERSION: &str = concat!("basalt ", env!("CARGO_PKG_VERSION"));

/// A failure shown as `Error. <text>`.
#[derive(Debug)]
pub struct Fail {
    pub text: String,
    pub detail: String,
}

impl From<Error> for Fail {
    fn from(error: Error) -> Self {
        let kind = match &error {
            Error::Refused(_) => "refused",
            Error::Rpc(_) => "network",
            Error::Invalid(_) => "invalid",
        };
        let detail = format!("{kind}: {error}");
        let text = match &error {
            Error::Rpc(text) if text.starts_with("Solana RPC") => {
                "Could not read the network response. Check the network and try again.".to_string()
            }
            other => other.to_string(),
        };
        Fail { text, detail }
    }
}

impl From<basalt_net::Fault> for Fail {
    fn from(fault: basalt_net::Fault) -> Self {
        Error::from(fault).into()
    }
}

/// Shortcut for a refusal with a fixed text.
pub fn refuse<T>(text: impl Into<String>) -> Result<T, Fail> {
    Err(Error::Refused(text.into()).into())
}

/// `os.path.expanduser` for `~` and `~/...`.
pub fn expand(path: &str) -> PathBuf {
    let home = std::env::var("HOME")
        .or_else(|_| std::env::var("USERPROFILE"))
        .unwrap_or_default();
    match path.strip_prefix('~') {
        Some("") => PathBuf::from(home),
        Some(rest) if rest.starts_with(std::path::is_separator) => {
            PathBuf::from(home).join(rest.trim_start_matches(std::path::is_separator))
        }
        _ => PathBuf::from(path),
    }
}

/// `os.path.abspath`: absolute and normalized without reading links.
pub fn absolute(path: &Path) -> PathBuf {
    if let Some(path) = cfg!(windows)
        .then(|| std::path::absolute(path).ok())
        .flatten()
    {
        return path;
    }
    let joined = std::env::current_dir().unwrap_or_default().join(path);
    let mut out = PathBuf::from("/");
    for part in joined.components() {
        match part {
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(name) => out.push(name),
            Component::Prefix(_) | Component::RootDir => out.push(part),
            Component::CurDir => {}
        }
    }
    out
}

fn real(path: &Path) -> PathBuf {
    let path = absolute(path);
    let mut existing = path.clone();
    let mut rest = Vec::new();
    while std::fs::canonicalize(&existing).is_err() {
        match (existing.file_name(), existing.parent()) {
            (Some(name), Some(parent)) => {
                rest.push(name.to_owned());
                existing = parent.to_path_buf();
            }
            _ => return path,
        }
    }
    let mut out = std::fs::canonicalize(&existing).unwrap_or(existing);
    out.extend(rest.iter().rev());
    out
}

/// The first non-empty value.
pub fn chosen(values: &[Option<String>]) -> Option<String> {
    values
        .iter()
        .flatten()
        .find(|value| !value.is_empty())
        .cloned()
}

/// Wallet key path (absent for a claim or reclaim of a named wallet) and fee key path.
pub fn key_paths(args: &Args, profile: &Profile) -> Result<(Option<PathBuf>, PathBuf), Fail> {
    for name in ["key", "fees"] {
        if args.text(name) == Some("") {
            return refuse(format!("Give a file after --{name}."));
        }
    }
    let directory = expand("~/.basalt");
    let env = |name: &str| std::env::var(name).ok();
    let named =
        matches!(args.command.as_str(), "claim" | "reclaim") && args.bytes("wallet").is_some();
    let key = match chosen(&[args.text("key").map(str::to_string), env("BASALT_KEY")]) {
        _ if named => None,
        Some(key) => Some(expand(&key)),
        None => Some(default_key(&args.command)?),
    };
    let fees = expand(
        &chosen(&[
            args.text("fees").map(str::to_string),
            env("BASALT_FEES"),
            env(profile.payer_env),
        ])
        .unwrap_or(format!("{}/fees.json", directory.display())),
    );
    let uses_fees = !matches!(
        args.command.as_str(),
        "address" | "keygen" | "sign" | "encrypt" | "decrypt"
    ) && !(args.command == "plan" && args.number("request").is_some());
    settings_apart(args, key.iter().chain([&fees]))?;
    if let Some(key) = &key {
        if uses_fees && real(key) == real(&fees) {
            return refuse("Choose different paths for the wallet key and fee key.");
        }
    }
    let wallets = directory.join("wallets");
    let parents: Vec<PathBuf> = key
        .iter()
        .chain(uses_fees.then_some(&fees))
        .filter_map(|path| absolute(path).parent().map(Path::to_path_buf))
        .collect();
    let folders = [&directory, &wallets];
    let has = |folder: &Path| parents.iter().any(|parent| same_entry(parent, folder));
    let used = if has(&wallets) {
        &folders[..]
    } else if has(&directory) {
        &folders[..1]
    } else {
        &[]
    };
    let create = matches!(args.command.as_str(), "new" | "keygen" | "import");
    for folder in used {
        if create {
            let reason = if folder.is_relative() {
                Some("no home folder is set".to_string())
            } else {
                basalt_keys::private_directory(folder, true)
                    .err()
                    .map(|e| e.to_string())
            };
            if let Some(reason) = reason {
                return refuse(cannot_write(folder, &reason));
            }
        }
        basalt_keys::private_directory(folder, false)?;
    }
    Ok((key, fees))
}

/// The wallet key used when none is chosen.
pub fn default_key(command: &str) -> Result<PathBuf, Fail> {
    default_key_in(&expand("~/.basalt"), command)
}

/// The default wallet key under this Basalt folder.
fn default_key_in(directory: &Path, command: &str) -> Result<PathBuf, Fail> {
    let folder = directory.join("wallets");
    let first = folder.join("wallet-1.pem");
    let mut list = session::wallets_in(directory)?;
    match (command, list.len()) {
        ("import", _) => Ok(session::next_wallet(&folder)),
        (_, 0) => Ok(first),
        ("new" | "keygen", _) => refuse(NEW_WALLET),
        (_, 1) => Ok(list.remove(0)),
        _ => refuse(SEVERAL_WALLETS),
    }
}

/// The refusal of `new` without `--key` when a wallet exists.
pub const NEW_WALLET: &str = "A wallet is already in ~/.basalt/wallets. Create another in the screen under Wallets, or choose a new file with --key FILE.";
/// The refusal of a command without `--key` when several wallets exist.
pub const SEVERAL_WALLETS: &str =
    "Several wallets are in ~/.basalt/wallets. Choose one with --key FILE.";

/// The folder of the files kept beside a wallet key: `~/.basalt` for a key in `~/.basalt/wallets`.
pub fn state_folder(key: &Path) -> PathBuf {
    state_folder_in(key, &expand("~/.basalt/wallets"))
}

/// The state folder of a key, with this wallets folder; both compared in their absolute form.
fn state_folder_in(key: &Path, wallets: &Path) -> PathBuf {
    let key = absolute(key);
    match wallets.parent() {
        Some(basalt)
            if key
                .parent()
                .is_some_and(|folder| same_entry(folder, wallets)) =>
        {
            basalt.to_path_buf()
        }
        _ => key.parent().unwrap_or(&key).to_path_buf(),
    }
}

/// The refusal when the key folder cannot be created or written.
pub fn cannot_write(folder: &Path, reason: &str) -> String {
    format!(
        "Basalt cannot write its keys in {}: {}.\nRun basalt new --key <file> --fees <file> to choose another place.",
        folder.display(),
        reason.trim_end_matches('.')
    )
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if let Some(options) = session::options(&argv).filter(|_| session::wanted()) {
        std::process::exit(session::run(options));
    }
    let networks_only = |o: &Vec<String>| {
        !o.iter()
            .any(|w| w.starts_with("--key") || w.starts_with("--fees"))
    };
    if let Some(options) = session::options(&argv).filter(networks_only) {
        std::process::exit(guide::start(options));
    }
    if argv.len() == 1 && argv[0] == "--version" {
        println!("{VERSION}");
        return;
    }
    let (argv, guided) = match guide::reorder_send(argv) {
        Ok(reordered) => reordered,
        Err(text) => {
            eprintln!("Error. {text}");
            std::process::exit(2);
        }
    };
    let mut args = match parse(&argv) {
        Parsed::Help(text) => {
            print!("{text}");
            return;
        }
        Parsed::Usage(text) => {
            eprint!("{text}");
            std::process::exit(2);
        }
        Parsed::Run(args) => args,
    };
    if guided {
        guide::mark(&mut args);
    }
    std::process::exit(run_main(args));
}

static INDENT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static FRESH: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
static BLANK: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static LINES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The number of line ends written so far.
pub fn lines() -> usize {
    LINES.load(std::sync::atomic::Ordering::Relaxed)
}

/// Whether the last text written ended with a blank line.
pub fn after_blank() -> bool {
    BLANK.load(std::sync::atomic::Ordering::Relaxed)
}

/// Starts or stops the two-space margin of everything printed.
pub fn indent(on: bool) {
    INDENT.store(on, std::sync::atomic::Ordering::Relaxed);
    FRESH.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The margin a fresh line gets now.
#[cfg_attr(not(unix), allow(dead_code))]
pub fn margin() -> &'static str {
    if INDENT.load(std::sync::atomic::Ordering::Relaxed) {
        "  "
    } else {
        ""
    }
}

/// The longest answer a prompt accepts, in characters.
pub const LINE_LIMIT: usize = 4096;

/// One answer line, read through its newline; a longer line reads as a single invalid character; `None` at the end of input.
pub fn read_answer(input: &mut impl std::io::BufRead) -> Option<String> {
    let mut kept = Vec::new();
    let mut long = false;
    loop {
        let buffer = input.fill_buf().ok()?;
        if buffer.is_empty() {
            if kept.is_empty() && !long {
                return None;
            }
            break;
        }
        let end = buffer.iter().position(|b| *b == b'\n');
        let take = end.map_or(buffer.len(), |at| at + 1);
        let room = (4 * LINE_LIMIT + 1).saturating_sub(kept.len());
        long |= take > room;
        kept.extend_from_slice(&buffer[..take.min(room)]);
        input.consume(take);
        if end.is_some() {
            break;
        }
    }
    let line = String::from_utf8_lossy(&kept).into_owned();
    if long || line.trim_end_matches(['\r', '\n']).chars().count() > LINE_LIMIT {
        return Some("\u{FFFD}".into());
    }
    Some(line)
}

/// One answer line from standard input; on Unix read a byte at a time, so nothing after the newline is taken.
pub fn answer() -> Option<String> {
    #[cfg(unix)]
    {
        read_answer(&mut Unbuffered(0, 0, false))
    }
    #[cfg(windows)]
    {
        read_answer(&mut std::io::stdin().lock())
    }
}

/// Standard input read one byte per call, never ahead of the line asked for.
#[cfg(unix)]
struct Unbuffered(i32, u8, bool);

#[cfg(unix)]
impl std::io::Read for Unbuffered {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        let byte = std::io::BufRead::fill_buf(self)?;
        let n = byte.len().min(out.len());
        out[..n].copy_from_slice(&byte[..n]);
        std::io::BufRead::consume(self, n);
        Ok(n)
    }
}

#[cfg(unix)]
impl std::io::BufRead for Unbuffered {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        use std::os::fd::FromRawFd;
        if !self.2 {
            // SAFETY: the descriptor stays open while read; ManuallyDrop never closes it.
            let mut input =
                std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(self.0) });
            let mut byte = [0u8];
            loop {
                match std::io::Read::read(&mut *input, &mut byte) {
                    Ok(0) => return Ok(&[]),
                    Ok(_) => break,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            (self.1, self.2) = (byte[0], true);
        }
        Ok(std::slice::from_ref(&self.1))
    }

    fn consume(&mut self, n: usize) {
        if n > 0 {
            self.2 = false;
        }
    }
}

/// Marks the start of a new line after an answer typed on the terminal.
pub fn line_read() {
    FRESH.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Writes text to standard output or standard error, with the margin while it is on.
pub fn emit(err: bool, args: std::fmt::Arguments) {
    use std::io::Write;
    use std::sync::atomic::Ordering::Relaxed;
    let mut text = args.to_string();
    LINES.fetch_add(text.matches('\n').count(), Relaxed);
    if !text.is_empty() {
        let blank = text.ends_with("\n\n") || (text == "\n" && FRESH.load(Relaxed));
        BLANK.store(blank, Relaxed);
    }
    if INDENT.load(Relaxed) {
        let mut out = String::with_capacity(text.len() + 8);
        for c in text.chars() {
            if FRESH.load(Relaxed) && c != '\n' {
                out.push_str("  ");
            }
            FRESH.store(c == '\n', Relaxed);
            out.push(c);
        }
        text = out;
    } else if let Some(last) = text.chars().last() {
        FRESH.store(last == '\n', Relaxed);
    }
    if err {
        std::io::stderr().write_all(text.as_bytes()).ok();
    } else {
        std::io::stdout().write_all(text.as_bytes()).ok();
    }
}

/// Splits a line longer than 78 columns at its sentence ends, or a single sentence at its last comma or colon that fits; a sentence with an address, path or link stays whole.
pub fn fit(text: &str) -> String {
    let mut lines = Vec::new();
    for line in text.split('\n') {
        if line.chars().count() <= 78 {
            lines.push(line.to_string());
            continue;
        }
        let mut rest = line;
        let mut sentences = Vec::new();
        while let Some(at) = rest
            .match_indices(". ")
            .map(|(i, _)| i)
            .find(|&i| rest[i + 2..].starts_with(|c: char| c.is_ascii_uppercase()))
        {
            sentences.push(&rest[..=at]);
            rest = &rest[at + 2..];
        }
        sentences.push(rest);
        let one = sentences.len() == 1;
        for sentence in sentences {
            let mut part = sentence;
            while one
                && part.chars().count() > 78
                && !part
                    .split(' ')
                    .any(|w| w.chars().count() >= 32 || w.contains('/'))
            {
                let cut = part
                    .match_indices([',', ':'])
                    .map(|(i, _)| i)
                    .rfind(|&i| part[i + 1..].starts_with(' ') && part[..=i].chars().count() <= 78);
                let Some(cut) = cut else { break };
                lines.push(part[..=cut].to_string());
                part = &part[cut + 2..];
            }
            lines.push(part.to_string());
        }
    }
    lines.join("\n")
}

/// Runs a parsed command as Python's `main` does and returns the exit code.
pub fn run_main(args: Args) -> i32 {
    if let Some(folder) = settings_path(&args)
        .parent()
        .filter(|folder| folder.is_dir())
    {
        basalt_net::pace::keep_in(folder);
    }
    let verbose = args.flag("verbose");
    report(execute(args), verbose)
}

/// Prints a command result as `run_main` does and returns the exit code.
pub fn report(result: Result<Value, Fail>, verbose: bool) -> i32 {
    match result {
        Ok(value) => {
            if verbose && value != Value::Null {
                println!("{}", py_json(&value));
            }
            0
        }
        Err(fail) => {
            show_error(&fail);
            if verbose {
                eprintln!("Details {}", fail.detail);
            }
            2
        }
    }
}

/// Runs a parsed command and returns its result without printing it.
pub fn execute(mut args: Args) -> Result<Value, Fail> {
    let profile = profile(&args)?;
    let (key_path, fee_path) = key_paths(&args, &profile)?;
    args.values
        .entry("priority_fee")
        .or_insert(args::Value::Number(0));
    commands::run(&args, &profile, key_path, &fee_path)
}

/// The network named by `--network` or `--devnet`.
fn network_option(args: &Args) -> Option<String> {
    args.text("network")
        .map(str::to_string)
        .or(args.flag("devnet").then(|| "devnet".to_string()))
}

/// The network named on the command line or in `BASALT_NETWORK`, when one is.
pub fn network_given(args: &Args) -> Option<String> {
    network_option(args).or(chosen(&[std::env::var("BASALT_NETWORK").ok()]))
}

/// The wallet key path chosen on the command line or in `BASALT_KEY`, else the default.
fn chosen_key(args: &Args) -> PathBuf {
    let key = chosen(&[
        args.text("key").map(str::to_string),
        std::env::var("BASALT_KEY").ok(),
    ])
    .unwrap_or("~/.basalt/wallets/wallet-1.pem".into());
    absolute(&expand(&key))
}

/// The settings file beside the wallet key.
pub fn settings_path(args: &Args) -> PathBuf {
    state_folder(&chosen_key(args)).join("settings")
}

/// True when both paths name one entry: the same file when both exist, else the same canonical path in any case.
/// Whether two paths name the same entry: device and inode on Unix when both exist, else the canonical path.
pub fn same_entry(a: &Path, b: &Path) -> bool {
    match (std::fs::metadata(a), std::fs::metadata(b)) {
        #[cfg(unix)]
        (Ok(a), Ok(b)) => {
            use std::os::unix::fs::MetadataExt;
            (a.dev(), a.ino()) == (b.dev(), b.ino())
        }
        _ => {
            let folded = |path: &Path| real(path).to_string_lossy().to_lowercase();
            folded(a) == folded(b)
        }
    }
}

/// Refuses key paths that name the settings file beside the keys or its staging files.
pub fn settings_apart<'a>(
    args: &Args,
    paths: impl IntoIterator<Item = &'a PathBuf>,
) -> Result<(), Fail> {
    let target = settings_path(args);
    let settings = real(&target);
    for path in paths {
        let real = real(path);
        if same_entry(path, &target) || settings_name(&real) && real.parent() == settings.parent() {
            return refuse("Choose a key path other than the settings file beside the keys.");
        }
    }
    Ok(())
}

/// Refuses before the settings are read or written when any configured key path names the settings file.
pub fn settings_checked(args: &Args) -> Result<PathBuf, Fail> {
    settings_apart(
        args,
        &configured_keys(args, |name| std::env::var(name).ok()),
    )?;
    Ok(settings_path(args))
}

/// Every key path the options and environment name, for every network, used or not.
fn configured_keys(args: &Args, env: impl Fn(&str) -> Option<String>) -> Vec<PathBuf> {
    let networks = [
        basalt_net::local(),
        basalt_net::devnet(),
        basalt_net::mainnet(),
    ];
    [
        args.text("key").map(str::to_string),
        env("BASALT_KEY"),
        args.text("fees").map(str::to_string),
        env("BASALT_FEES"),
    ]
    .into_iter()
    .chain(networks.iter().map(|profile| env(profile.payer_env)))
    .flatten()
    .filter(|path| !path.is_empty())
    .map(|path| absolute(&expand(&path)))
    .chain([chosen_key(args), absolute(&expand("~/.basalt/fees.json"))])
    .collect()
}

/// Refuses to replace an existing file that is not a settings file: only comments and known `name=value` lines.
pub fn settings_replaceable(path: &Path) -> Result<(), Fail> {
    let mut file = match basalt_base::open_plain(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Ok(file) => file,
        Err(_) => return not_settings(path),
    };
    let mut text = String::new();
    if std::io::Read::read_to_string(&mut std::io::Read::take(&mut file, 65536), &mut text).is_err()
    {
        return not_settings(path);
    }
    let settings_line = |line: &str| {
        let line = line.trim();
        line.is_empty()
            || line.starts_with('#')
            || line.split_once('=').is_some_and(|(name, _)| {
                matches!(name.trim(), "network" | "rpc.mainnet" | "rpc.devnet")
            })
    };
    if text.lines().all(settings_line) {
        Ok(())
    } else {
        not_settings(path)
    }
}

fn not_settings(path: &Path) -> Result<(), Fail> {
    refuse(format!(
        "{} is not a settings file, so it is left as it is.",
        basalt_base::shown_path(path)
    ))
}

/// The saved settings; none when the file is missing, refused when it is not a plain file under 64 KiB or a value is invalid.
pub fn read_settings(path: &Path) -> Result<std::collections::BTreeMap<String, String>, Fail> {
    let unreadable =
        |reason: &str| refuse(format!("The settings file {} {reason}", path.display()));
    let mut file = match basalt_base::open_plain(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Default::default()),
        Ok(file) => file,
        Err(_) => return unreadable("must be a plain file under 64 KiB."),
    };
    let Ok(meta) = file.metadata() else {
        return unreadable("cannot be read.");
    };
    if !meta.is_file() || meta.len() >= 65536 {
        return unreadable("must be a plain file under 64 KiB.");
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        extern "C" {
            fn getuid() -> u32;
        }
        // SAFETY: getuid has no preconditions.
        if meta.uid() != unsafe { getuid() } || meta.mode() & 0o022 != 0 {
            return unreadable(&format!(
                "must be yours and closed to changes by other users. Fix it with: chmod 600 {}",
                path.display()
            ));
        }
    }
    let mut text = String::new();
    if std::io::Read::read_to_string(&mut std::io::Read::take(&mut file, 65536), &mut text).is_err()
    {
        return unreadable("cannot be read.");
    }
    let mut settings = std::collections::BTreeMap::new();
    for (at, line) in text.lines().enumerate() {
        let Some((name, value)) = line.split_once('=') else {
            let mut name = line.split(|c: char| c.is_whitespace() || c == ':');
            match name.find(|word| !word.is_empty()) {
                Some(name @ ("network" | "rpc.mainnet" | "rpc.devnet")) => {
                    return unreadable(&format!("is malformed on line {}: {name}.", at + 1))
                }
                _ => continue,
            }
        };
        let (name, value) = (name.trim(), value.trim());
        let valid = match name {
            "network" => matches!(value, "mainnet" | "devnet"),
            "rpc.mainnet" | "rpc.devnet" => basalt_net::endpoint_parts(value).is_ok(),
            _ => continue,
        };
        if !valid {
            return unreadable(&format!("has an invalid value on line {}: {name}.", at + 1));
        }
        settings.insert(name.to_string(), value.to_string());
    }
    Ok(settings)
}

/// True for the settings file and its staging files beside the keys.
pub fn settings_name(path: &Path) -> bool {
    path.file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "settings" || name.starts_with(".settings"))
}

/// Writes the settings atomically, readable by the owner only.
pub fn write_settings(
    path: &Path,
    settings: &std::collections::BTreeMap<String, String>,
) -> std::io::Result<()> {
    use std::io::Write;
    let text: String = settings
        .iter()
        .map(|(name, value)| format!("{name}={value}\n"))
        .collect();
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let temporary = path.with_file_name(format!(".settings.{}.{stamp}", std::process::id()));
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options.open(&temporary)?;
    let written = file
        .write_all(text.as_bytes())
        .and_then(|()| file.sync_all())
        .and_then(|()| std::fs::rename(&temporary, path));
    if written.is_err() {
        let _ = std::fs::remove_file(&temporary);
    }
    written
}

/// The base profile of a network name.
pub fn named(name: &str) -> Result<Profile, Fail> {
    match name {
        "mainnet" => Ok(basalt_net::mainnet()),
        "devnet" => Ok(basalt_net::devnet()),
        _ => refuse("Choose the network mainnet or devnet."),
    }
}

/// The network and endpoint: options, then `BASALT_NETWORK` and `BASALT_RPC`, then the saved settings, then mainnet.
pub fn profile(args: &Args) -> Result<Profile, Fail> {
    let option = network_option(args);
    if args.flag("local") && option.is_some()
        || args.flag("devnet") && args.text("network").is_some_and(|n| n != "devnet")
    {
        return refuse("Choose one network with --local or --devnet.");
    }
    if args.flag("local") {
        return Ok(basalt_net::local());
    }
    let saved = read_settings(&settings_checked(args)?)?;
    let name = match network_given(args) {
        Some(name) => name,
        None => saved
            .get("network")
            .filter(|n| matches!(n.as_str(), "mainnet" | "devnet"))
            .cloned()
            .unwrap_or("mainnet".into()),
    };
    let profile = named(&name)?;
    if args.text("rpc") == Some("") {
        return refuse("Choose an endpoint URL with --rpc.");
    }
    let rpc = chosen(&[
        args.text("rpc").map(str::to_string),
        std::env::var("BASALT_RPC").ok(),
        saved.get(&format!("rpc.{name}")).cloned(),
    ]);
    Ok(match rpc {
        Some(url) => profile.with_endpoint(&url)?,
        None => profile,
    })
}

/// Prints a failure as `Error. <text>`.
pub fn show_error(fail: &Fail) {
    eprintln!("Error. {}", fail.text);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_network_fee_key_at_the_settings_path_is_refused() {
        let folder = std::env::temp_dir().join(format!("basalt-netfees-{}", std::process::id()));
        let mut args = Args::default();
        let key = folder.join("key.pem").display().to_string();
        args.values.insert("key", args::Value::Text(key));
        let settings = folder.join("settings").display().to_string();
        std::env::set_var("BASALT_MAINNET_FEE_PAYER", &settings);
        let refused = settings_checked(&args);
        std::env::remove_var("BASALT_MAINNET_FEE_PAYER");
        assert_eq!(
            refused.unwrap_err().text,
            "Choose a key path other than the settings file beside the keys."
        );
    }

    #[test]
    fn a_key_at_the_settings_path_is_never_replaced() {
        let folder = std::env::temp_dir().join(format!("basalt-keyset-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let settings = folder.join("settings").display().to_string();
        let mut args = Args::default();
        let key = folder.join("key.pem").display().to_string();
        args.values.insert("key", args::Value::Text(key));
        args.values.insert(
            "fees",
            args::Value::Text(folder.join("f.json").display().to_string()),
        );
        for name in ["PQS_LOCAL_FEE_PAYER", "BASALT_FEES", "BASALT_KEY"] {
            let env = |asked: &str| (asked == name).then(|| settings.clone());
            let paths = configured_keys(&args, env);
            assert_eq!(
                settings_apart(&args, &paths).unwrap_err().text,
                "Choose a key path other than the settings file beside the keys.",
                "{name}"
            );
        }
        let path = folder.join("settings");
        std::fs::write(&path, "# basalt\nnetwork=devnet\n").unwrap();
        assert!(settings_replaceable(&path).is_ok());
        for text in ["[1,2,3]", "-----BEGIN PRIVATE KEY-----\nMC4CAQAw==\n", "x"] {
            std::fs::write(&path, text).unwrap();
            assert_eq!(
                settings_replaceable(&path).unwrap_err().text,
                format!("{settings} is not a settings file, so it is left as it is.")
            );
        }
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn an_overlong_answer_reads_as_one_invalid_line() {
        let long = format!("{}\ny\n", "a".repeat(LINE_LIMIT + 1));
        let mut input = std::io::Cursor::new(long.into_bytes());
        assert_eq!(read_answer(&mut input).as_deref(), Some("\u{FFFD}"));
        assert_eq!(read_answer(&mut input).as_deref(), Some("y\n"));
        assert_eq!(read_answer(&mut input), None);
        let mut short = std::io::Cursor::new(b"no newline".to_vec());
        assert_eq!(read_answer(&mut short).as_deref(), Some("no newline"));
    }

    #[cfg(unix)]
    #[test]
    fn a_key_named_through_a_linked_home_has_the_same_state_folder() {
        let root = std::env::temp_dir().join(format!("basalt-linked-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (home, link) = (root.join("home"), root.join("link"));
        let wallets = home.join(".basalt/wallets");
        std::fs::create_dir_all(&wallets).unwrap();
        std::os::unix::fs::symlink(&home, &link).unwrap();
        let plain = state_folder_in(&wallets.join("wallet-1.pem"), &wallets);
        assert_eq!(plain, home.join(".basalt"));
        let linked = link.join(".basalt/wallets/wallet-1.pem");
        assert_eq!(state_folder_in(&linked, &wallets), plain);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn an_answer_is_read_without_reading_ahead() {
        use std::io::Seek;
        use std::os::fd::AsRawFd;
        let path = std::env::temp_dir().join(format!("basalt-answer-{}", std::process::id()));
        std::fs::write(&path, "y\nn\n").unwrap();
        let mut file = std::fs::File::open(&path).unwrap();
        let line = read_answer(&mut Unbuffered(file.as_raw_fd(), 0, false));
        assert_eq!(line.as_deref(), Some("y\n"));
        assert_eq!(file.stream_position().unwrap(), 2);
        std::fs::remove_file(&path).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn unix_paths() {
        assert_eq!(absolute(Path::new("/a/./b/../c")), PathBuf::from("/a/c"));
        assert_eq!(absolute(Path::new("/..")), PathBuf::from("/"));
        let home = std::env::var("HOME").unwrap();
        assert_eq!(
            expand("~/.basalt/key.pem"),
            Path::new(&home).join(".basalt/key.pem")
        );
        assert_eq!(expand("~x/k.pem"), PathBuf::from("~x/k.pem"));
    }

    #[cfg(unix)]
    #[test]
    fn default_wallet_key() {
        use std::os::unix::fs::PermissionsExt;
        let home = std::env::temp_dir().join(format!("basalt-default-{}", std::process::id()));
        let wallets = home.join("wallets");
        std::fs::create_dir_all(&home).unwrap();
        let private = std::fs::Permissions::from_mode(0o700);
        std::fs::set_permissions(&home, private.clone()).unwrap();
        let first = wallets.join("wallet-1.pem");
        assert_eq!(default_key_in(&home, "assets").unwrap(), first);
        assert_eq!(default_key_in(&home, "new").unwrap(), first);
        assert_eq!(default_key_in(&home, "import").unwrap(), first);
        std::fs::write(home.join("key.pem"), "k").unwrap();
        assert_eq!(default_key_in(&home, "assets").unwrap(), first);
        assert_eq!(std::fs::read(home.join("key.pem")).unwrap(), b"k");
        assert!(!wallets.exists());
        std::fs::create_dir(&wallets).unwrap();
        std::fs::set_permissions(&wallets, private.clone()).unwrap();
        std::fs::write(&first, "k").unwrap();
        assert_eq!(default_key_in(&home, "address").unwrap(), first);
        assert_eq!(default_key_in(&home, "new").unwrap_err().text, NEW_WALLET);
        assert_eq!(
            default_key_in(&home, "import").unwrap(),
            wallets.join("wallet-2.pem")
        );
        std::fs::write(wallets.join("wallet-2.pem"), "b").unwrap();
        let fail = default_key_in(&home, "assets").unwrap_err();
        assert_eq!(fail.text, SEVERAL_WALLETS);
        std::fs::set_permissions(&wallets, std::fs::Permissions::from_mode(0o755)).unwrap();
        let fail = default_key_in(&home, "assets").unwrap_err();
        assert!(fail.text.contains("private directory"), "{}", fail.text);
        std::fs::set_permissions(&wallets, private).unwrap();
        std::fs::set_permissions(&home, std::fs::Permissions::from_mode(0o755)).unwrap();
        let fail = default_key_in(&home, "assets").unwrap_err();
        assert!(
            fail.text.contains(&home.display().to_string()),
            "{}",
            fail.text
        );
        std::fs::remove_dir_all(&home).unwrap();
    }

    #[test]
    fn state_folder_from_every_spelling() {
        let here = std::env::current_dir().unwrap();
        let basalt = here.parent().unwrap().to_path_buf();
        assert_eq!(state_folder_in(Path::new("wallet-1.pem"), &here), basalt);
        let wallets = here.join("wallets");
        assert_eq!(
            state_folder_in(Path::new("wallets/wallet-1.pem"), &wallets),
            here
        );
        assert_eq!(
            state_folder_in(&wallets.join("wallet-1.pem"), &wallets),
            here
        );
        assert_eq!(state_folder_in(Path::new("./k.pem"), &wallets), here);
        assert_eq!(state_folder_in(Path::new("k.pem"), &wallets), here);
        assert_eq!(
            state_folder(&expand("~/.basalt/wallets/wallet-1.pem")),
            expand("~/.basalt")
        );
    }

    #[cfg(unix)]
    #[test]
    fn settings_file_rules() {
        use std::os::unix::fs::PermissionsExt;
        let folder = std::env::temp_dir().join(format!("basalt-settings-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("settings");
        assert!(read_settings(&path).unwrap().is_empty());
        for (text, line) in [
            ("network=moon\n", 1),
            ("network=devnet\nrpc.devnet=ftp://x\n", 2),
            ("# basalt\nnetwork devnet\n", 2),
            ("network: devnet\n", 1),
        ] {
            std::fs::write(&path, text).unwrap();
            let fail = read_settings(&path).unwrap_err();
            assert!(
                fail.text.contains(&path.display().to_string()),
                "{}",
                fail.text
            );
            assert!(fail.text.contains(&format!("line {line}")), "{}", fail.text);
        }
        let mut args = Args::default();
        args.values
            .insert("network", args::Value::Text("devnet".into()));
        args.values
            .insert("key", args::Value::Text(path.display().to_string()));
        assert!(profile(&args).is_err());
        std::fs::write(&path, "# basalt\n network = devnet \n").unwrap();
        let read = read_settings(&path).unwrap();
        assert_eq!(read.get("network").map(String::as_str), Some("devnet"));
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o664)).unwrap();
        assert_eq!(
            read_settings(&path).unwrap_err().text,
            format!(
                "The settings file {0} must be yours and closed to changes by other users. Fix it with: chmod 600 {0}",
                path.display()
            )
        );
        std::fs::remove_file(&path).unwrap();
        let staging = folder.join(".settings.tmp");
        std::fs::write(&staging, "x").unwrap();
        let saved = [("network".to_string(), "devnet".to_string())].into();
        write_settings(&path, &saved).unwrap();
        write_settings(&path, &saved).unwrap();
        assert_eq!(std::fs::read_to_string(&staging).unwrap(), "x");
        let mode = std::fs::metadata(&path).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
        assert_eq!(read_settings(&path).unwrap(), saved);
        args.command = "assets".into();
        for name in ["settings", ".settings.tmp"] {
            let key = folder.join(name).display().to_string();
            args.values.insert("key", args::Value::Text(key.clone()));
            let fail = key_paths(&args, &basalt_net::devnet()).unwrap_err();
            assert_eq!(
                fail.text,
                "Choose a key path other than the settings file beside the keys."
            );
            args.values.insert(
                "key",
                args::Value::Text(folder.join("k.pem").display().to_string()),
            );
            args.values.insert("fees", args::Value::Text(key));
            assert!(key_paths(&args, &basalt_net::devnet()).is_err());
            args.values.remove("fees");
        }
        for name in ["key", "fees"] {
            args.values.insert(name, args::Value::Text(String::new()));
            let fail = key_paths(&args, &basalt_net::devnet()).unwrap_err();
            assert_eq!(fail.text, format!("Give a file after --{name}."));
            args.values.remove(name);
        }
        std::fs::remove_file(&path).unwrap();
        std::os::unix::fs::symlink(&staging, &path).unwrap();
        assert!(read_settings(&path).is_err());
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn a_key_named_settings_in_another_case_is_refused() {
        let folder = std::env::temp_dir().join(format!("basalt-alias-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let settings = folder.join("settings");
        std::fs::write(&settings, "network=devnet\n").unwrap();
        let alias = folder.join("Settings");
        let mut args = Args {
            command: "assets".into(),
            ..Default::default()
        };
        args.values.insert(
            "key",
            args::Value::Text(folder.join("k.pem").display().to_string()),
        );
        args.values
            .insert("fees", args::Value::Text(alias.display().to_string()));
        if alias.exists() {
            let fail = profile(&args).unwrap_err();
            assert_eq!(
                fail.text,
                "Choose a key path other than the settings file beside the keys."
            );
        }
        assert_eq!(
            std::fs::read_to_string(&settings).unwrap(),
            "network=devnet\n"
        );
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn long_lines_split() {
        assert_eq!(
            fit("The temporary account holds 569,075 lamports, with 569,075 from the fee address now. All return when finished."),
            "The temporary account holds 569,075 lamports, with 569,075 from the fee address now.\nAll return when finished."
        );
        assert_eq!(
            fit("Total cost: up to 923,675 lamports from the fee address, 898,675 of them returned or kept there after the send."),
            "Total cost: up to 923,675 lamports from the fee address,\n898,675 of them returned or kept there after the send."
        );
        let send = "Send 0.25 SOL (250,000,000 lamports) to US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx, now.";
        assert_eq!(fit(send), send);
    }

    #[cfg(unix)]
    #[test]
    fn unwritable_key_folder() {
        use std::os::unix::fs::PermissionsExt;
        let parent = std::env::temp_dir().join(format!("basalt-ro-{}", std::process::id()));
        std::fs::create_dir_all(&parent).unwrap();
        std::fs::set_permissions(&parent, std::fs::Permissions::from_mode(0o500)).unwrap();
        let folder = parent.join(".basalt");
        let reason = basalt_keys::private_directory(&folder, true)
            .unwrap_err()
            .to_string();
        std::fs::set_permissions(&parent, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(!folder.exists());
        std::fs::remove_dir_all(&parent).unwrap();
        assert_eq!(
            cannot_write(&folder, &reason),
            format!(
                "Basalt cannot write its keys in {}: {}.\nRun basalt new --key <file> --fees <file> to choose another place.",
                folder.display(),
                reason.trim_end_matches('.')
            )
        );
        assert!(reason.contains("ermission denied"), "{reason}");
    }

    #[cfg(windows)]
    #[test]
    fn windows_paths() {
        let drive = if std::env::current_dir().unwrap().starts_with(r"C:\") {
            "Z"
        } else {
            "C"
        };
        for root in ["C", drive] {
            let key = PathBuf::from(format!(r"{root}:\Users\x\.basalt\key.pem"));
            assert_eq!(absolute(&key), key);
            let folder = PathBuf::from(format!(r"{root}:\Users\x\.basalt"));
            assert_eq!(absolute(&key).parent(), Some(folder.as_path()));
        }
        assert_eq!(
            absolute(Path::new(r"\\server\share\a\..\k.pem")),
            PathBuf::from(r"\\server\share\k.pem")
        );
        let home = std::env::var("HOME")
            .or_else(|_| std::env::var("USERPROFILE"))
            .unwrap();
        assert_eq!(
            expand(r"~\.basalt\key.pem"),
            Path::new(&home).join(r".basalt\key.pem")
        );
    }
}
