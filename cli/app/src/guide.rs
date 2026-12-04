//! Easier use on top of the Python command set: guided start and `send AMOUNT ASSET RECIPIENT`.

use crate::args::{Args, Value};
use crate::{expand, run_main};
use std::io::{BufRead, Write};

/// The wallet key path used when nothing is chosen: `BASALT_KEY`, else `~/.basalt/key.pem`.
pub fn default_key() -> std::path::PathBuf {
    match std::env::var("BASALT_KEY") {
        Ok(path) if !path.is_empty() => expand(&path),
        _ => expand("~/.basalt/key.pem"),
    }
}

fn command(name: &str, local: bool) -> Args {
    let mut args = Args {
        command: name.into(),
        ..Args::default()
    };
    if local {
        args.values.insert("local", Value::Flag);
    }
    args
}

/// `basalt` alone: creates the wallet after one confirmation, or shows it with example commands.
pub fn start(local: bool) -> i32 {
    let key = default_key();
    if std::fs::symlink_metadata(&key).is_ok() {
        return show_wallet(local);
    }
    println!("{}", intro(&key));
    if !ask("Create the wallet now? [y/N] ") {
        println!("Nothing was created.");
        return 0;
    }
    let code = run_main(command("new", local));
    if code == 0 {
        println!("{}", backup_line(&key));
    }
    code
}

/// The paragraph shown before a wallet exists.
pub fn intro(key: &std::path::Path) -> String {
    format!(
        "No wallet key yet. Basalt creates a wallet key at {} and a fee key next to it that pays the network fees of your sends. Nothing is sent to the network.",
        key.display()
    )
}

/// The line asking to back up the key file.
pub fn backup_line(key: &std::path::Path) -> String {
    format!(
        "Copy {} to a safe place now: without it, nobody can spend from this wallet.",
        key.display()
    )
}

fn ask(prompt: &str) -> bool {
    print!("{prompt}");
    std::io::stdout().flush().ok();
    let mut line = String::new();
    std::io::stdin().lock().read_line(&mut line).ok();
    matches!(line.trim().to_lowercase().as_str(), "y" | "yes")
}

fn show_wallet(local: bool) -> i32 {
    if let Err(fail) = resume(local) {
        eprintln!("Error. {}", fail.text);
        return 2;
    }
    let code = run_main(command("assets", local));
    if code == 0 {
        println!("{}", examples());
    }
    code
}

/// Returns the deposit of an interrupted send of the default wallet on the default network.
fn resume(local: bool) -> Result<(), crate::Fail> {
    let profile = if local {
        basalt_net::local()
    } else {
        basalt_net::devnet()
    };
    let args = command("assets", local);
    let (Some(key_path), fee_path) = crate::key_paths(&args, &profile)? else {
        return Ok(());
    };
    let (_, key, address) = crate::commands::wallet_key(&key_path, &profile)?;
    let (rpc, program) = basalt_net::open(&profile)?;
    let payer = basalt_keys::read_fee_key(&fee_path)?;
    let wallet = basalt_flow::vault_state(&rpc, &program, &profile.domain, &key, &address)?;
    crate::commands::return_interrupted_deposit(&rpc, &program, &wallet, &payer)?;
    Ok(())
}

/// Three example commands.
pub fn examples() -> &'static str {
    "Receive: basalt address\nSend:    basalt send 0.1 SOL <recipient>\nHelp:    basalt --help"
}

fn amount_like(text: &str) -> bool {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    !text.is_empty() && text != "." && digits(whole) && digits(fraction)
}

fn address_like(text: &str) -> bool {
    text == "fees" || basalt_wire::recipient_address(text).is_ok()
}

/// Rewrites `send AMOUNT [ASSET] RECIPIENT` and `send RECIPIENT AMOUNT ASSET` into the Python form.
pub fn reorder_send(argv: Vec<String>) -> (Vec<String>, bool) {
    let Some(at) = argv.iter().position(|t| t == "send") else {
        return (argv, false);
    };
    if argv[..at].iter().any(|t| !t.starts_with('-')) {
        return (argv, false);
    }
    let words: Vec<&String> = argv[at + 1..]
        .iter()
        .take_while(|t| !t.starts_with('-'))
        .collect();
    let rest = &argv[at + 1 + words.len()..];
    let sol = |t: &str| t.eq_ignore_ascii_case("sol");
    let (recipient, amount, asset) = match words.as_slice() {
        [a, r] if amount_like(a) && address_like(r) && !amount_like(r) => (r, a, None),
        [a, s, r] if amount_like(a) && address_like(r) && (sol(s) || address_like(s)) => {
            (r, a, Some(*s))
        }
        [r, a, s] if address_like(r) && amount_like(a) && (sol(s) || address_like(s)) => {
            (r, a, Some(*s))
        }
        _ => return (argv, false),
    };
    let mut out: Vec<String> = argv[..=at].to_vec();
    out.push(recipient.to_string());
    out.push(amount.to_string());
    if let Some(mint) = asset.filter(|s| !sol(s)) {
        out.push("--token".into());
        out.push(mint.clone());
    }
    out.extend(rest.iter().cloned());
    (out, true)
}

/// Marks a send given in the new order, so its confirmation also shows the total cost.
pub fn mark(args: &mut Args) {
    args.values.insert("guided", Value::Flag);
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: &str = "US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx";
    const M: &str = "So11111111111111111111111111111111111111112";

    fn v(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn reorders_amount_first_sends() {
        assert_eq!(
            reorder_send(v(&["send", "0.5", "SOL", A])),
            (v(&["send", A, "0.5"]), true)
        );
        assert_eq!(
            reorder_send(v(&["send", "10", M, A, "--yes"])),
            (v(&["send", A, "10", "--token", M, "--yes"]), true)
        );
        assert_eq!(
            reorder_send(v(&["--local", "send", "1", A])),
            (v(&["--local", "send", A, "1"]), true)
        );
        assert_eq!(
            reorder_send(v(&["send", A, "2", "sol"])),
            (v(&["send", A, "2"]), true)
        );
        assert_eq!(
            reorder_send(v(&["send", A, "2", M])),
            (v(&["send", A, "2", "--token", M]), true)
        );
        assert_eq!(
            reorder_send(v(&["send", "0.5", "fees"])),
            (v(&["send", "fees", "0.5"]), true)
        );
    }

    #[test]
    fn keeps_python_command_lines() {
        for line in [
            vec!["send", A, "0.5"],
            vec!["send", A, "5", "--token", M],
            vec!["address"],
            vec!["send", "1", "2"],
        ] {
            assert_eq!(reorder_send(v(&line)), (v(&line), false));
        }
    }

    #[test]
    fn texts() {
        assert!(intro(std::path::Path::new("/k.pem")).contains("/k.pem"));
        assert!(backup_line(std::path::Path::new("/k.pem")).starts_with("Copy /k.pem"));
        assert_eq!(examples().lines().count(), 3);
    }
}
