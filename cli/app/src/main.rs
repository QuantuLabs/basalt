//! The Basalt wallet client.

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
            basalt_keys::private_directory(&directory, true)?;
        }
        basalt_keys::private_directory(&directory, false)?;
    }
    Ok((key, fees))
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if let Some(options) = session::options(&argv).filter(|_| session::wanted()) {
        std::process::exit(session::run(options));
    }
    if argv.is_empty() || argv == ["--local"] {
        std::process::exit(guide::start(!argv.is_empty()));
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

/// Runs a parsed command as Python's `main` does and returns the exit code.
pub fn run_main(args: Args) -> i32 {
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

/// The network chosen by `--local` or `--devnet`.
pub fn profile(args: &Args) -> Result<Profile, Fail> {
    if args.flag("local") && args.flag("devnet") {
        return refuse("Choose one network with --local or --devnet.");
    }
    Ok(if args.flag("local") {
        basalt_net::local()
    } else {
        basalt_net::devnet()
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
