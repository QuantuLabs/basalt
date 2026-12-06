//! Easier use on top of the Python command set: guided start and `send AMOUNT ASSET RECIPIENT`.

use crate::args::{Args, Value};
use crate::{expand, run_main};

/// The wallet key path used when nothing is chosen: `BASALT_KEY`, else the default wallet key, else the wallets folder.
pub fn default_key() -> std::path::PathBuf {
    match std::env::var("BASALT_KEY") {
        Ok(path) if !path.is_empty() => expand(&path),
        _ => crate::default_key("assets").unwrap_or_else(|_| expand("~/.basalt/wallets")),
    }
}

fn command(name: &str, options: &[String]) -> Result<Args, crate::Fail> {
    crate::session::command(&[name.to_string()], options).map_err(|text| crate::Fail {
        text: text.trim().to_string(),
        detail: text,
    })
}

/// `basalt` alone without a terminal: shows the wallet with example commands, or how to create one.
pub fn start(options: Vec<String>) -> i32 {
    let new = match command("new", &options) {
        Ok(args) => args,
        Err(fail) => {
            crate::show_error(&fail);
            return 2;
        }
    };
    if std::fs::symlink_metadata(default_key()).is_ok() {
        return show_wallet(&options);
    }
    println!("{}\n", crate::fit(&intro(&default_key())));
    let note = crate::commands::rpc_note(&new);
    let new = crate::commands::command_text(&new, "new", None, true);
    println!("Run {new} to create your wallet.{note}");
    0
}

/// The paragraph shown before a wallet exists.
pub fn intro(key: &std::path::Path) -> String {
    format!(
        "No wallet key yet. Basalt creates a wallet key at {} and a fee key in ~/.basalt that pays the network fees of your sends. Nothing is sent to the network.",
        key.display()
    )
}

fn show_wallet(options: &[String]) -> i32 {
    let notice = match resume(options) {
        Ok(notice) => notice,
        Err(fail) => {
            eprintln!("Error. {}", fail.text);
            return 2;
        }
    };
    let code = match command("assets", options) {
        Ok(args) => run_main(args),
        Err(fail) => crate::report(Err(fail), false),
    };
    if code == 0 {
        println!("\n{}", examples());
        if let Some(notice) = notice {
            println!("\n{}", crate::fit(&notice));
        }
    }
    code
}

/// Prints one line when an interrupted send of the default wallet left a deposit; sends nothing.
/// Returns why sends are refused on this network, when they are.
fn resume(options: &[String]) -> Result<Option<String>, crate::Fail> {
    let args = command("assets", options)?;
    let profile = crate::profile(&args)?;
    let notice = crate::commands::send_notice(&profile)?;
    let (Some(key_path), fee_path) = crate::key_paths(&args, &profile)? else {
        return Ok(notice);
    };
    if std::fs::symlink_metadata(&fee_path).is_err() || notice.is_some() {
        return Ok(notice);
    }
    let (_, key, address) = crate::commands::wallet_key(&key_path, &profile)?;
    let (rpc, program) = basalt_net::open(&profile)?;
    let wallet = basalt_flow::vault_state(&rpc, &program, &profile.domain, &key, &address)?;
    let lamports = deposit(&rpc, &program, &wallet, &fee_path)?;
    if lamports > 0 {
        let reclaim = crate::commands::command_text(&args, "reclaim", None, true);
        println!(
            "{}\n",
            crate::fit(&(waiting_line(lamports, &reclaim) + crate::commands::rpc_note(&args)))
        );
    }
    Ok(None)
}

/// The waiting deposit of this wallet and fee key; 0 when the fee key file is missing.
pub fn deposit(
    rpc: &basalt_net::Rpc,
    program: &basalt_base::Pubkey,
    wallet: &basalt_flow::Vault,
    fee_path: &std::path::Path,
) -> Result<u64, crate::Fail> {
    if std::fs::symlink_metadata(fee_path).is_err() {
        return Ok(0);
    }
    let payer = basalt_keys::read_fee_key(fee_path)?;
    crate::commands::waiting_deposit(rpc, program, wallet, &payer)
}

/// The line shown when a deposit from an interrupted send is waiting.
pub fn waiting_line(lamports: u64, reclaim: &str) -> String {
    format!(
        "A deposit of {} lamports from an interrupted send is waiting. Run {reclaim} to return it.",
        crate::commands::grouped(lamports)
    )
}

/// Three example commands.
pub fn examples() -> &'static str {
    "Receive: basalt address\nSend:    basalt send 0.1 SOL <recipient>\nHelp:    basalt --help"
}

pub fn amount_like(text: &str) -> bool {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    !text.is_empty() && text != "." && digits(whole) && digits(fraction)
}

fn address_like(text: &str) -> bool {
    text == "fees" || basalt_wire::recipient_address(text).is_ok()
}

const VALUED: [&str; 8] = [
    "--key",
    "--network",
    "--rpc",
    "--fees",
    "--token",
    "--asset",
    "--collection",
    "--priority-fee",
];

/// Rewrites `send AMOUNT [ASSET] RECIPIENT` and `send RECIPIENT AMOUNT ASSET` into the Python form, with options
/// anywhere; refuses two different asset selectors.
pub fn reorder_send(argv: Vec<String>) -> Result<(Vec<String>, bool), String> {
    let mut words: Vec<&String> = Vec::new();
    let mut options: Vec<String> = Vec::new();
    let mut mints: Vec<String> = Vec::new();
    let mut literal = false;
    let mut at = 0;
    while let Some(token) = argv.get(at) {
        at += 1;
        if literal || !token.starts_with('-') || token == "-" {
            words.push(token);
            continue;
        }
        if token == "--" {
            literal = true;
            continue;
        }
        let (name, inline) = match token.split_once('=') {
            Some((name, value)) if token.starts_with("--") => (name, Some(value.to_string())),
            _ => (token.as_str(), None),
        };
        options.push(token.clone());
        let value = match inline {
            Some(value) => Some(value),
            None if VALUED.contains(&name) && argv.get(at).is_some_and(|t| !t.starts_with('-')) => {
                at += 1;
                options.push(argv[at - 1].clone());
                Some(argv[at - 1].clone())
            }
            None => None,
        };
        if let (true, Some(mint)) = (matches!(name, "--token" | "--asset"), value) {
            mints.push(mint);
        }
    }
    if words.first().map(|w| w.as_str()) != Some("send") {
        return Ok((argv, false));
    }
    let sol = |t: &str| t.eq_ignore_ascii_case("sol");
    let conflict = |a: &str, b: &str| Err(format!("Choose one asset: {a} or {b}."));
    if let Some(other) = mints.iter().find(|m| **m != mints[0]) {
        return conflict(&mints[0], other);
    }
    let asset_like = |s: &str| sol(s) || address_like(s);
    let (readings, as_is) = match &words[1..] {
        [a, r] => (
            vec![(amount_like(a) && address_like(r)).then_some((r, a, None))],
            address_like(a) && amount_like(r),
        ),
        [a, s, r] => (
            vec![
                (amount_like(a) && asset_like(s) && address_like(r)).then_some((r, a, Some(*s))),
                (address_like(a) && amount_like(s) && asset_like(r)).then_some((a, s, Some(*r))),
            ],
            false,
        ),
        _ => (vec![], false),
    };
    let mut readings = readings.into_iter().flatten();
    let (recipient, amount, asset) = match (readings.next(), readings.next(), as_is) {
        (Some(reading), None, false) => reading,
        (None, None, _) => return Ok((argv, false)),
        _ => return Err("Write it as: basalt send AMOUNT ASSET RECIPIENT.".into()),
    };
    let mut out = vec![
        "send".to_string(),
        recipient.to_string(),
        amount.to_string(),
    ];
    match (asset, mints.first()) {
        (Some(asset), Some(mint)) if sol(asset) || asset != mint => return conflict(asset, mint),
        (Some(asset), None) if !sol(asset) => {
            out.push("--token".into());
            out.push(asset.to_string());
        }
        _ => {}
    }
    out.extend(options);
    Ok((out, true))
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

    fn ok(items: &[&str]) -> (Vec<String>, bool) {
        reorder_send(v(items)).unwrap()
    }

    #[test]
    fn network_and_endpoint_values_stay_with_their_options() {
        let u = "https://rpc.example";
        let out = |tail: &[&'static str]| -> Vec<&'static str> {
            [&["send", A, "0.001"][..], tail].concat()
        };
        for (lead, tail) in [
            (vec!["--network", "devnet"], vec!["--network", "devnet"]),
            (vec!["--rpc", u], vec!["--rpc", u]),
            (
                vec!["--network", "devnet", "--rpc", u],
                vec!["--network", "devnet", "--rpc", u],
            ),
        ] {
            for words in [vec!["0.001", "SOL", A], vec![A, "0.001", "SOL"]] {
                let mut before = lead.clone();
                before.push("send");
                before.extend(&words);
                before.push("--yes");
                let mut expected = out(&tail);
                expected.push("--yes");
                assert_eq!(ok(&before), (v(&expected), true));
                let mut after = vec!["send"];
                after.extend(&words);
                after.extend(&lead);
                assert_eq!(ok(&after), (v(&out(&tail)), true));
            }
        }
    }

    #[test]
    fn reorders_amount_first_sends() {
        assert_eq!(
            ok(&["send", "0.5", "SOL", A]),
            (v(&["send", A, "0.5"]), true)
        );
        assert_eq!(
            ok(&["send", "10", M, A, "--yes"]),
            (v(&["send", A, "10", "--token", M, "--yes"]), true)
        );
        assert_eq!(
            ok(&["--local", "send", "1", A]),
            (v(&["send", A, "1", "--local"]), true)
        );
        assert_eq!(ok(&["send", A, "2", "sol"]), (v(&["send", A, "2"]), true));
        assert_eq!(
            ok(&["send", A, "2", M]),
            (v(&["send", A, "2", "--token", M]), true)
        );
        assert_eq!(
            ok(&["send", "0.5", "fees"]),
            (v(&["send", "fees", "0.5"]), true)
        );
    }

    #[test]
    fn accepts_common_options_anywhere() {
        let want = v(&["send", A, "0.5", "--key", "k.pem", "--local", "--yes"]);
        for line in [
            vec![
                "--key", "k.pem", "--local", "send", "0.5", "SOL", A, "--yes",
            ],
            vec![
                "send", "--key", "k.pem", "0.5", "--local", "SOL", A, "--yes",
            ],
            vec![
                "send", "0.5", "SOL", "--key", "k.pem", "--local", A, "--yes",
            ],
            vec![
                "--key", "k.pem", "send", A, "--local", "0.5", "--yes", "SOL",
            ],
        ] {
            assert_eq!(ok(&line), (want.clone(), true), "{line:?}");
        }
        assert_eq!(
            ok(&["send", "--fees=f.json", "10", M, A, "--token", M]),
            (v(&["send", A, "10", "--fees=f.json", "--token", M]), true)
        );
    }

    #[test]
    fn refuses_two_assets() {
        const N: &str = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
        let choose = |a: &str, b: &str| Err(format!("Choose one asset: {a} or {b}."));
        assert_eq!(
            reorder_send(v(&["send", "1", "SOL", A, "--token", M])),
            choose("SOL", M)
        );
        assert_eq!(
            reorder_send(v(&["send", A, "1", "sol", "--token", M])),
            choose("sol", M)
        );
        assert_eq!(
            reorder_send(v(&["send", "1", N, A, "--token", M])),
            choose(N, M)
        );
        assert_eq!(
            reorder_send(v(&["send", A, "1", "--token", M, "--token", N])),
            choose(M, N)
        );
        assert_eq!(
            reorder_send(v(&["send", A, "1", "--token", M, "--asset", N])),
            choose(M, N)
        );
        assert_eq!(
            reorder_send(v(&["send", "--token", M, "--", "1", N, A])),
            choose(N, M)
        );
        assert_eq!(
            reorder_send(v(&["send", "--token", M, "--token", N, "--", A, "1"])),
            choose(M, N)
        );
        assert_eq!(
            ok(&["send", "--yes", "--", "1", M, A]),
            (v(&["send", A, "1", "--token", M, "--yes"]), true)
        );
    }

    #[test]
    fn refuses_operands_with_two_readings() {
        const D: &str = "11111111111111111111111111111111";
        let write = Err("Write it as: basalt send AMOUNT ASSET RECIPIENT.".to_string());
        assert_eq!(reorder_send(v(&["send", D, D])), write);
        assert_eq!(reorder_send(v(&["send", D, D, D])), write);
        assert_eq!(reorder_send(v(&["send", "--", D, D])), write);
        assert_eq!(ok(&["send", "5", D]), (v(&["send", D, "5"]), true));
        assert_eq!(ok(&["send", "5", "SOL", D]), (v(&["send", D, "5"]), true));
        assert!(!ok(&["send", D, "5"]).1);
        assert!(!ok(&["send", A, "5"]).1);
    }

    #[test]
    fn texts() {
        assert!(intro(std::path::Path::new("/k.pem")).contains("/k.pem"));
        assert!(waiting_line(1_538_160, "basalt --local reclaim").contains(
            "1,538,160 lamports from an interrupted send is waiting. Run basalt --local reclaim"
        ));
        assert_eq!(examples().lines().count(), 3);
    }
}
