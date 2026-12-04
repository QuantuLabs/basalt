//! The interactive wallet: one screen, numbered actions, each running the same command as the command line.

use crate::args::{parse, Args, Parsed};
use crate::guide::{backup_line, intro, mark, reorder_send};
use crate::{key_paths, run_main, show_error, Fail};
use basalt_assets::TokenEntry;
use std::io::{BufRead, IsTerminal, Write};

const RULE: &str = "──────────────────────────────────────────────────────────────";
const CONTINUE: &str = "Press Enter to continue";
const CLOSE: &str = "Press Enter to close";
const CREATE: &str = "Create it now? [Y/n] ";
const NOTHING: &str = "Nothing was created.";
const RETRY: &str = "r  Retry   q  Quit";
const FUND: &str = "Fund the wallet address, then choose Refresh.";
const WHAT: &str = "What?";
const TO: &str = "To ";
const NOT_ADDRESS: &str = "This is not a Solana address.";
const NOT_AMOUNT: &str = "Type an amount such as 0.5.";
const NOT_CHOICE: &str = "Type one of the numbers shown.";
const MORE: &str = "More";
const CLOSE_TOKEN: &str = "1  Close an empty token account";
const BACKUP: &str = "2  Back up your keys";
const HELP: &str = "3  Command-line help";
const BACK: &str = "Enter  Back";
const PLANS: &str = "Payment plans stay on the command line: basalt plan -h";
const BACKUP_TITLE: &str = "Back up your keys";
const CLOSE_TITLE: &str = "Close an empty token account";
const SEND_TITLE: &str = "Send";
const RECEIVE_TITLE: &str = "Receive";

/// What the screen shows of a wallet.
pub struct Wallet {
    pub address: String,
    pub sol: u64,
    pub tokens: Vec<TokenEntry>,
    pub deposit: u64,
}

/// A menu answer.
#[derive(Debug, PartialEq, Eq)]
pub enum Choice {
    Send,
    Receive,
    Refresh,
    More,
    Reclaim,
    Quit,
    Unknown,
}

/// The menu answer for a typed line; `r` counts only while a deposit is waiting.
pub fn choice(line: &str, deposit: bool) -> Choice {
    match line.trim().to_lowercase().as_str() {
        "1" => Choice::Send,
        "2" => Choice::Receive,
        "3" => Choice::Refresh,
        "4" => Choice::More,
        "r" if deposit => Choice::Reclaim,
        "q" | "quit" | "exit" => Choice::Quit,
        _ => Choice::Unknown,
    }
}

/// The 1-based number typed for a list of `count` items, as an index.
pub fn pick(line: &str, count: usize) -> Option<usize> {
    match line.trim().parse::<usize>() {
        Ok(n) if (1..=count).contains(&n) => Some(n - 1),
        _ => None,
    }
}

/// A Solana address: 32 bytes in base58.
pub fn valid_address(text: &str) -> bool {
    basalt_wire::recipient_address(text.trim()).is_ok()
}

/// A positive decimal amount.
pub fn valid_amount(text: &str) -> bool {
    let text = text.trim();
    crate::guide::amount_like(text) && text.bytes().any(|b| (b'1'..=b'9').contains(&b))
}

/// The session options when the command line holds nothing else: `--local`, `--devnet`, `--key`, `--fees`.
pub fn options(argv: &[String]) -> Option<Vec<String>> {
    let mut at = 0;
    while let Some(word) = argv.get(at) {
        at += match word.as_str() {
            "--local" | "--devnet" => 1,
            "--key" | "--fees" if argv.get(at + 1).is_some() => 2,
            w if w.starts_with("--key=") || w.starts_with("--fees=") => 1,
            _ => return None,
        };
    }
    Some(argv.to_vec())
}

fn test_session() -> bool {
    #[cfg(debug_assertions)]
    if std::env::var_os("BASALT_TEST_SESSION").is_some() {
        return true;
    }
    false
}

/// Whether questions can be asked on standard input.
pub fn terminal_input() -> bool {
    std::io::stdin().is_terminal() || test_session()
}

/// Whether `basalt` without a command starts the session.
pub fn wanted() -> bool {
    (std::io::stdin().is_terminal() && std::io::stdout().is_terminal()) || test_session()
}

/// Whether bold and dim are used.
pub fn styled() -> bool {
    std::io::stdout().is_terminal()
        && std::env::var_os("NO_COLOR").is_none()
        && std::env::var("TERM").map_or(true, |t| t != "dumb")
        && (!cfg!(windows) || std::env::var_os("WT_SESSION").is_some())
}

fn paint(text: &str, code: u8, styled: bool) -> String {
    if styled {
        format!("\x1b[{code}m{text}\x1b[0m")
    } else {
        text.to_string()
    }
}

fn short(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let head: String = chars[..4.min(chars.len())].iter().collect();
    let tail: String = chars[chars.len().saturating_sub(3)..].iter().collect();
    format!("{head}…{tail}")
}

fn nft(token: &TokenEntry) -> bool {
    token.decimals == 0 && token.amount == 1
}

fn sendable(wallet: &Wallet) -> Vec<&TokenEntry> {
    let held = wallet
        .tokens
        .iter()
        .filter(|t| t.associated && t.amount > 0);
    held.collect()
}

fn sol(lamports: u64) -> String {
    basalt_wire::display_amount(lamports, 9)
}

/// The title line of every screen.
pub fn header(local: bool, styled: bool) -> String {
    let right = if local {
        "local"
    } else {
        "devnet · test SOL only"
    };
    let gap = 62 - "Basalt".len() - right.chars().count();
    format!(
        "  {}{}{right}\n  {RULE}\n",
        paint("Basalt", 1, styled),
        " ".repeat(gap)
    )
}

/// The main screen.
pub fn screen(wallet: &Wallet, local: bool, styled: bool) -> String {
    let label = |text: &str| paint(&format!("{text:<10}"), 2, styled);
    let mut out = header(local, styled);
    out += &format!("  {}{}\n\n", label("Address"), wallet.address);
    out += &format!("  {}{}\n", label("SOL"), sol(wallet.sol));
    for token in &wallet.tokens {
        let kind = if nft(token) { "NFT" } else { "Token" };
        let amount = format!("{:<14}", token.ui_amount);
        out += &format!(
            "  {}{amount}{}\n",
            label(kind),
            short(&token.mint.to_string())
        );
    }
    if wallet.sol == 0 && wallet.tokens.is_empty() {
        out += &format!("\n  {FUND}\n");
    }
    out += "\n  1  Send\n  2  Receive\n  3  Refresh\n  4  More\n";
    if wallet.deposit > 0 {
        let amount = crate::commands::grouped(wallet.deposit);
        out += &format!("  r  Return the waiting deposit ({amount} lamports)\n");
    }
    out + "  q  Quit\n"
}

/// The command-line words of a send: SOL when no token is given.
pub fn send_words(token: Option<&TokenEntry>, amount: &str, to: &str) -> Vec<String> {
    let asset = token.map_or("SOL".to_string(), |t| t.mint.to_string());
    vec!["send".into(), amount.into(), asset, to.into()]
}

/// The `Args` the command line builds from these words and the session options.
pub fn command(words: &[String], options: &[String]) -> Result<Args, String> {
    let argv: Vec<String> = words.iter().chain(options).cloned().collect();
    let (argv, guided) = reorder_send(argv)?;
    match parse(&argv) {
        Parsed::Run(mut args) => {
            if guided {
                mark(&mut args);
            }
            Ok(args)
        }
        Parsed::Help(text) => Err(text.to_string()),
        Parsed::Usage(text) => Err(text),
    }
}

fn words(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

struct Session {
    options: Vec<String>,
    local: bool,
    styled: bool,
    ended: bool,
}

impl Session {
    fn read(&mut self, prompt: &str) -> Option<String> {
        print!("{prompt}");
        std::io::stdout().flush().ok();
        let mut line = String::new();
        if self.ended || std::io::stdin().lock().read_line(&mut line).unwrap_or(0) == 0 {
            self.ended = true;
            println!();
            return None;
        }
        Some(line.trim().to_string())
    }

    fn pause(&mut self, text: &str) {
        self.read(&format!("\n{text}"));
    }

    fn title(&self, text: &str) {
        println!("\n{}", paint(text, 1, self.styled));
    }

    fn ask<T>(
        &mut self,
        prompt: &str,
        error: &str,
        check: impl Fn(&str) -> Option<T>,
    ) -> Option<T> {
        for _ in 0..3 {
            let line = self.read(prompt).filter(|l| !l.is_empty())?;
            match check(&line) {
                Some(value) => return Some(value),
                None => println!("{error}"),
            }
        }
        None
    }

    fn run(&mut self, items: &[String]) {
        match command(items, &self.options) {
            Ok(args) => {
                run_main(args);
            }
            Err(text) => eprint!("{text}"),
        }
    }

    fn paths(&self) -> Result<(std::path::PathBuf, std::path::PathBuf), Fail> {
        let args = command(&words(&["assets"]), &self.options).map_err(|t| Fail {
            text: t.trim().to_string(),
            detail: t,
        })?;
        let profile = crate::profile(&args)?;
        let (key, fees) = key_paths(&args, &profile)?;
        Ok((key.unwrap_or_default(), fees))
    }

    fn wallet(&self) -> Result<Wallet, Fail> {
        let (key_path, fee_path) = self.paths()?;
        let profile = if self.local {
            basalt_net::local()
        } else {
            basalt_net::devnet()
        };
        let (_, key, address) = crate::commands::wallet_key(&key_path, &profile)?;
        let (rpc, program) = basalt_net::open(&profile)?;
        let vault = basalt_flow::vault_state(&rpc, &program, &profile.domain, &key, &address)?;
        let balance = basalt_flow::sol_balance(&rpc, &vault)?;
        Ok(Wallet {
            address: address.to_string(),
            sol: balance["spendable_lamports"].as_u64().unwrap_or(0),
            tokens: basalt_assets::list_tokens(&rpc, &vault.address)?,
            deposit: crate::guide::deposit(&rpc, &program, &vault, &fee_path)?,
        })
    }

    fn send(&mut self, wallet: &Wallet) -> Option<()> {
        self.title(SEND_TITLE);
        let tokens = sendable(wallet);
        let token = if tokens.is_empty() {
            None
        } else {
            println!("{WHAT}");
            println!("  1  SOL  {} available", sol(wallet.sol));
            for (at, t) in tokens.iter().enumerate() {
                println!(
                    "  {}  {}  {}",
                    at + 2,
                    t.ui_amount,
                    short(&t.mint.to_string())
                );
            }
            let count = tokens.len() + 1;
            let at = self.ask("> ", NOT_CHOICE, |l| pick(l, count))?;
            (at > 0).then(|| tokens[at - 1])
        };
        let amount = match token {
            Some(t) if nft(t) => "1".to_string(),
            _ => {
                let available = token.map_or(sol(wallet.sol), |t| t.ui_amount.clone());
                let prompt = format!("Amount (up to {available}) ");
                self.ask(&prompt, NOT_AMOUNT, |l| {
                    valid_amount(l).then(|| l.to_string())
                })?
            }
        };
        let to = self.ask(TO, NOT_ADDRESS, |l| valid_address(l).then(|| l.to_string()))?;
        self.run(&send_words(token, &amount, &to));
        Some(())
    }

    fn receive(&self, wallet: &Wallet) {
        self.title(RECEIVE_TITLE);
        println!("{}", wallet.address);
        let network = if self.local {
            "the local network"
        } else {
            "devnet (test SOL only)"
        };
        println!("Send SOL, tokens and NFTs to this address on {network}.");
    }

    fn more(&mut self, wallet: &Wallet) -> Option<()> {
        let empty: Vec<&TokenEntry> = wallet
            .tokens
            .iter()
            .filter(|t| t.associated && t.amount == 0)
            .collect();
        self.title(MORE);
        if !empty.is_empty() {
            println!("{CLOSE_TOKEN}");
        }
        println!("{BACKUP}\n{HELP}\n{BACK}");
        match self.read("> ")?.as_str() {
            "1" if !empty.is_empty() => {
                self.title(CLOSE_TITLE);
                for (at, t) in empty.iter().enumerate() {
                    println!("  {}  {}", at + 1, t.mint);
                }
                let at = self.ask("> ", NOT_CHOICE, |l| pick(l, empty.len()))?;
                self.run(&words(&["close-token", &empty[at].mint.to_string()]));
            }
            "2" => {
                self.title(BACKUP_TITLE);
                match self.paths() {
                    Ok((key, fees)) => println!("{}", backup_line(&key, &fees)),
                    Err(fail) => show_error(&fail),
                }
            }
            "3" => println!("{}{PLANS}", crate::args::help(None)),
            _ => return None,
        }
        Some(())
    }

    fn first_start(&mut self) -> Result<bool, Fail> {
        let (key, fees) = self.paths()?;
        if std::fs::symlink_metadata(&key).is_ok() {
            return Ok(true);
        }
        print!("{}", header(self.local, self.styled));
        println!("{}", intro(&key));
        let answer = self
            .read(CREATE)
            .unwrap_or_else(|| "n".into())
            .to_lowercase();
        if !matches!(answer.as_str(), "" | "y" | "yes") {
            println!("{NOTHING}");
            self.pause(CLOSE);
            return Ok(false);
        }
        if run_main(command(&words(&["new"]), &self.options).map_err(|t| Fail {
            text: t.clone(),
            detail: t,
        })?) != 0
        {
            self.pause(CLOSE);
            return Ok(false);
        }
        println!("{}", backup_line(&key, &fees));
        self.pause(CONTINUE);
        Ok(!self.ended)
    }

    fn first_wallet(&mut self) -> Option<Wallet> {
        loop {
            match self.first_start().and_then(|go| {
                if go {
                    self.wallet().map(Some)
                } else {
                    Ok(None)
                }
            }) {
                Ok(wallet) => return wallet,
                Err(fail) => {
                    show_error(&fail);
                    println!("{RETRY}");
                    if self.read("> ")?.to_lowercase() != "r" {
                        self.pause(CLOSE);
                        return None;
                    }
                }
            }
        }
    }
}

/// Runs the session until Quit or the end of input; returns the exit code.
pub fn run(options: Vec<String>) -> i32 {
    let local = options.iter().any(|o| o == "--local");
    let mut session = Session {
        options,
        local,
        styled: styled(),
        ended: false,
    };
    let Some(mut wallet) = session.first_wallet() else {
        return 0;
    };
    while !session.ended {
        print!("\n{}\n", screen(&wallet, local, session.styled));
        let line = session.read("  > ").unwrap_or_else(|| "q".into());
        match choice(&line, wallet.deposit > 0) {
            Choice::Quit => break,
            Choice::Refresh | Choice::Unknown => {}
            Choice::Send => {
                session.send(&wallet);
                session.pause(CONTINUE);
            }
            Choice::Receive => {
                session.receive(&wallet);
                session.pause(CONTINUE);
            }
            Choice::More => {
                if session.more(&wallet).is_some() {
                    session.pause(CONTINUE);
                }
            }
            Choice::Reclaim => {
                session.run(&words(&["reclaim"]));
                session.pause(CONTINUE);
            }
        }
        match session.wallet() {
            Ok(fresh) => wallet = fresh,
            Err(fail) => show_error(&fail),
        }
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;
    use basalt_base::Pubkey;

    const A: &str = "US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx";
    const M: &str = "So11111111111111111111111111111111111111112";

    fn token(mint: &str, amount: u64, decimals: u8, ui: &str) -> TokenEntry {
        let key = |t: &str| Pubkey(basalt_wire::recipient_address(t).unwrap());
        TokenEntry {
            address: key(A),
            token_program: key(A),
            mint: key(mint),
            associated: true,
            amount,
            decimals,
            ui_amount: ui.into(),
        }
    }

    fn wallet(sol: u64, tokens: Vec<TokenEntry>, deposit: u64) -> Wallet {
        Wallet {
            address: A.into(),
            sol,
            tokens,
            deposit,
        }
    }

    fn parsed(line: &[&str]) -> Args {
        let (argv, guided) = reorder_send(words(line)).unwrap();
        let Parsed::Run(mut args) = parse(&argv) else {
            panic!()
        };
        if guided {
            mark(&mut args);
        }
        args
    }

    #[test]
    fn empty_wallet_screen() {
        let text = screen(&wallet(0, vec![], 0), false, false);
        assert!(
            text.starts_with("  Basalt                                  devnet · test SOL only\n")
        );
        assert_eq!(text.lines().next().unwrap().chars().count(), 64);
        assert!(text.contains(&format!("  Address   {A}\n\n  SOL       0\n\n  {FUND}\n")));
        assert!(!text.contains("  r  "));
        assert!(text.ends_with("  4  More\n  q  Quit\n"));
    }

    #[test]
    fn filled_screen_with_deposit() {
        let tokens = vec![token(M, 20_000_000, 6, "20"), token(A, 1, 0, "1")];
        let text = screen(&wallet(1_250_000_000, tokens, 1_538_160), true, false);
        assert!(text.starts_with(&format!("  Basalt{}local\n", " ".repeat(51))));
        assert!(text.contains("  SOL       1.25\n  Token     20            So11…112\n  NFT       1             US51…LFx\n"));
        assert!(!text.contains(FUND));
        assert!(text.contains("  r  Return the waiting deposit (1,538,160 lamports)\n  q  Quit\n"));
    }

    #[test]
    fn styled_screen() {
        let text = screen(&wallet(0, vec![], 0), false, true);
        assert!(text.starts_with("  \x1b[1mBasalt\x1b[0m"));
        assert!(text.contains("\x1b[2mAddress   \x1b[0m"));
        assert_eq!(text.matches("\x1b[").count(), 6);
    }

    #[test]
    fn menu_and_answers() {
        assert_eq!(choice(" 1 ", false), Choice::Send);
        assert_eq!(choice("4", false), Choice::More);
        assert_eq!(choice("r", false), Choice::Unknown);
        assert_eq!(choice("R", true), Choice::Reclaim);
        for quit in ["q", "Quit", "exit"] {
            assert_eq!(choice(quit, false), Choice::Quit);
        }
        assert_eq!(pick("2", 2), Some(1));
        assert_eq!(pick("3", 2), None);
        assert_eq!(pick("0", 2), None);
        assert!(valid_address(A));
        assert!(!valid_address("US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELF"));
        assert!(!valid_address("0OIl"));
        assert!(valid_amount("0.5") && valid_amount("20"));
        assert!(
            !valid_amount("0")
                && !valid_amount("0.0")
                && !valid_amount("-1")
                && !valid_amount("1,5")
        );
        let opts = words(&["--local", "--key", "k.pem", "--fees=f.json"]);
        assert_eq!(options(&opts), Some(opts.clone()));
        assert_eq!(options(&[]), Some(vec![]));
        assert_eq!(options(&words(&["assets"])), None);
        assert_eq!(options(&words(&["--key"])), None);
    }

    #[test]
    fn actions_build_the_command_line_args() {
        let opts = words(&["--local", "--key", "k.pem"]);
        let built = |w: Vec<String>| command(&w, &opts).unwrap();
        assert_eq!(
            built(send_words(None, "0.5", A)),
            parsed(&["send", "0.5", "SOL", A, "--local", "--key", "k.pem"])
        );
        let usdc = token(M, 20_000_000, 6, "20");
        assert_eq!(
            built(send_words(Some(&usdc), "3", A)),
            parsed(&["send", "3", M, A, "--local", "--key", "k.pem"])
        );
        let nft = token(M, 1, 0, "1");
        assert_eq!(
            built(send_words(Some(&nft), "1", A)),
            parsed(&["send", "1", M, A, "--local", "--key", "k.pem"])
        );
        assert_eq!(
            built(words(&["reclaim"])),
            parsed(&["reclaim", "--local", "--key", "k.pem"])
        );
        assert_eq!(
            built(words(&["close-token", M])),
            parsed(&["close-token", M, "--local", "--key", "k.pem"])
        );
        assert!(built(send_words(None, "0.5", A)).flag("guided"));
        assert!(!built(send_words(None, "0.5", A)).flag("yes"));
    }
}
