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
    let directory = expand("~/.basalt");
    let env = |name: &str| std::env::var(name).ok();
    let named =
        matches!(args.command.as_str(), "claim" | "reclaim") && args.bytes("wallet").is_some();
    let key = (!named).then(|| {
        expand(
            &chosen(&[args.text("key").map(str::to_string), env("BASALT_KEY")])
                .unwrap_or(format!("{}/key.pem", directory.display())),
        )
    });
    let fees = expand(
        &chosen(&[
            args.text("fees").map(str::to_string),
            env("BASALT_FEES"),
            env(profile.payer_env),
        ])
        .unwrap_or(format!("{}/fees.json", directory.display())),
    );
    let uses_fees = !matches!(args.command.as_str(), "address" | "keygen" | "sign")
        && !(args.command == "plan" && args.number("request").is_some());
    if let Some(key) = &key {
        if uses_fees && real(key) == real(&fees) {
            return refuse("Choose different paths for the wallet key and fee key.");
        }
    }
    let paths = key.iter().chain(uses_fees.then_some(&fees));
    if paths
        .into_iter()
        .any(|path| absolute(path).parent() == Some(directory.as_path()))
    {
        let create = matches!(args.command.as_str(), "new" | "keygen");
        if create {
            let reason = if directory.is_relative() {
                Some("no home folder is set".to_string())
            } else {
                basalt_keys::private_directory(&directory, true)
                    .err()
                    .map(|e| e.to_string())
            };
            if let Some(reason) = reason {
                return refuse(cannot_write(&directory, &reason));
            }
        }
        basalt_keys::private_directory(&directory, false)?;
    }
    Ok((key, fees))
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

/// Whether the last text written ended with a blank line.
pub fn after_blank() -> bool {
    BLANK.load(std::sync::atomic::Ordering::Relaxed)
}

/// Starts or stops the two-space margin of everything printed.
pub fn indent(on: bool) {
    INDENT.store(on, std::sync::atomic::Ordering::Relaxed);
    FRESH.store(true, std::sync::atomic::Ordering::Relaxed);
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
                eprintln!("Details {}", fail.detail.replace("./basalt", "basalt"));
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

/// The settings file beside the wallet key.
pub fn settings_path(args: &Args) -> PathBuf {
    let key = chosen(&[
        args.text("key").map(str::to_string),
        std::env::var("BASALT_KEY").ok(),
    ])
    .unwrap_or("~/.basalt/key.pem".into());
    let key = absolute(&expand(&key));
    key.parent().unwrap_or(&key).join("settings")
}

/// The saved settings; a missing or unreadable file gives none.
pub fn read_settings(path: &Path) -> std::collections::BTreeMap<String, String> {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    text.lines()
        .filter_map(|line| line.split_once('='))
        .filter(|(name, _)| matches!(*name, "network" | "rpc.mainnet" | "rpc.devnet"))
        .map(|(name, value)| (name.to_string(), value.trim().to_string()))
        .collect()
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
    let temporary = path.with_file_name(".settings.tmp");
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create(true).truncate(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options.open(&temporary)?;
    file.write_all(text.as_bytes())?;
    file.sync_all()?;
    std::fs::rename(&temporary, path)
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
    let saved = read_settings(&settings_path(args));
    let name = match network_given(args) {
        Some(name) => name,
        None => saved
            .get("network")
            .filter(|n| matches!(n.as_str(), "mainnet" | "devnet"))
            .cloned()
            .unwrap_or("mainnet".into()),
    };
    let profile = named(&name)?;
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
    eprintln!("Error. {}", fail.text.replace("./basalt", "basalt"));
}

#[cfg(test)]
mod tests {
    use super::*;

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
