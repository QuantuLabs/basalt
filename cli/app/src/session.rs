//! The interactive wallet: one screen, numbered actions, each running the same command as the command line.

use crate::args::{parse, Args, Parsed};
use crate::commands::CHANGED;
use crate::guide::{mark, reorder_send};
use crate::{execute, key_paths, report, show_error, Fail};
use basalt_assets::TokenEntry;
use std::io::{IsTerminal, Write};

const RULE: &str = "──────────────────────────────────────────────────────────────";
const CONTINUE: &str = "  Press Enter to continue";
const CLOSE: &str = "  Press Enter to close";
const NOTHING: &str = "  Nothing was created.";
const UNREAD: &str = "  The network could not be read. Choose 3 to try again.";
const ENV_RPC: &str = "  BASALT_RPC is set: it chooses the endpoint again at the next start.";
const STALE: &str = "  Not refreshed: these balances are from the last successful read.";
const RETRY: &str = "  r  Retry   q  Quit";
const NO_WALLET: &str = "No wallet on this computer yet.";
const READY: &str = "Your wallet is ready.";
const SAFE: &str = "Copy both files to a safe place now. Nobody can restore them for you.";
const FUND_DEVNET: &str = "Send test SOL to the wallet address to start.";
const FUND_LOCAL: &str = "Send SOL to the wallet address to start.";
const FEE_USE: &str = "pays the network fees of your sends";
const ASSET: &str = "  Asset    > ";
const ASSET_HINT: &str = "  Type a number, or paste a token mint or a Core asset address.";
const TO: &str = "  To       > ";
const CANCELLED: &str = "Cancelled. Nothing was sent.";
const NO_TOKEN: &str = "This wallet holds no token with this mint either.";
const OPEN: &str = "Open the folder with both files";
const NOT_OPENED: &str = "  Could not open the folder. It is here:";
const PICK: &str = "  > ";
const NOT_ADDRESS: &str = "  This is not a Solana address.";
const NOT_AMOUNT: &str = "  Type an amount such as 0.5.";
const NOT_CHOICE: &str = "  Type one of the numbers shown.";
const MORE_MINT: &str =
    "  No row has this number. To choose by mint, type more characters of the mint.";
const MORE: &str = "More";
const CLOSE_TOKEN: &str = "Close an empty token account";
const TOP_UP: &str = "Refill the fee key from the wallet";
const HELP: &str = "Command-line help";
const WALLETS: &str = "Wallets";
const NOT_READABLE: &str = "  This wallet key cannot be read.";
const BACK: &str = "  Press Enter to go back";
const PLANS: &str = "Payment plans";
const NOT_CLAIM: &str = "  This is not a claim command printed by basalt plan.";
const PRIORITY: &str = "  Extra price per unit of work in microlamports (0 for none) > ";
/// The most payments the screen asks for in one plan.
pub const PLAN_PAYMENTS: usize = 10;
const BACKUP_TITLE: &str = "Back up your keys";
const IMPORT_TITLE: &str = "Import keys from a backup";
const CREATE_NEW: &str = "Create a new wallet";
const FROM: &str = "  Folder or key file > ";
const FEE_FROM: &str = "  Fee key file (Enter to create a new one) > ";
const NOT_FEE: &str =
    "  This is a wallet key, not a fee key. Give the fee key file, or press Enter to create a new one.";
const CLOSE_TITLE: &str = "Close an empty token account";
const SEND_TITLE: &str = "Send";
const RECEIVE_TITLE: &str = "Receive";
const ENDPOINT: &str = "  Endpoint URL (p for the public one) > ";

/// What the screen shows of a wallet.
pub struct Wallet {
    pub address: String,
    pub sol: u64,
    /// Token accounts with a balance, ordered by mint.
    pub tokens: Vec<TokenEntry>,
    /// Token accounts with a zero balance.
    pub empty: Vec<TokenEntry>,
    /// Token accounts seen when there were more than one listing holds.
    pub over: Option<usize>,
    /// Page of tokens shown on the main screen.
    pub page: usize,
    pub deposit: u64,
    pub fee: Option<Fee>,
    /// The line shown when the fee key file is missing.
    pub no_fee: Option<String>,
    /// True when the last refresh failed and these balances are older.
    pub stale: bool,
    /// Why sends are refused on this network, when they are.
    pub notice: Option<String>,
    /// The network and endpoint these balances were read with.
    pub profile: basalt_net::Profile,
    /// True when the network chosen last has not been read yet: no address is shown.
    pub unread: bool,
    /// True when the wallet key file is encrypted.
    pub encrypted: bool,
}

impl Wallet {
    /// The screen of a network that could not be read: no wallet or fee address.
    pub fn unread(profile: basalt_net::Profile) -> Wallet {
        Wallet {
            address: String::new(),
            sol: 0,
            tokens: vec![],
            empty: vec![],
            over: None,
            page: 0,
            deposit: 0,
            fee: None,
            no_fee: None,
            stale: false,
            notice: None,
            profile,
            unread: true,
            encrypted: false,
        }
    }

    /// Keeps these balances after a failed refresh on the same network; any other network shows none.
    pub fn after_failure(&mut self, now: Result<basalt_net::Profile, Fail>) {
        match now {
            Ok(now) if now == self.profile && !self.unread => self.stale = true,
            Ok(now) => *self = Wallet::unread(now),
            Err(_) => *self = Wallet::unread(self.profile.clone()),
        }
    }
}

/// The Receive text: the address and the network it was read on, and the fee key line when `fee_checked`.
pub fn receive_text(wallet: &Wallet, fee_checked: bool) -> String {
    if wallet.unread {
        return format!("{UNREAD}\n");
    }
    let network = match wallet.profile.name {
        "local" => "the local network",
        "mainnet" => "mainnet",
        _ => "devnet (test SOL only)",
    };
    let mut out = format!(
        "  {}\n\n  Send SOL, tokens and NFTs to this address on {network}.\n",
        wallet.address
    );
    if let Some(fee) = wallet.fee.as_ref().filter(|_| fee_checked) {
        out += &format!("  Network fees are paid by your fee key: {}\n", fee.address);
    }
    out
}

/// The Receive text once the keys in place are read: no address unless the wallet key gives it, no fee line unless the fee key does.
pub fn receive_checked(
    wallet: &Wallet,
    now: Result<String, Fail>,
    fee_now: Option<String>,
) -> Result<String, Fail> {
    if wallet.unread {
        return Ok(receive_text(wallet, false));
    }
    if now? != wallet.address {
        return Ok(format!("  {CHANGED}\n"));
    }
    let fee_checked = wallet
        .fee
        .as_ref()
        .is_some_and(|fee| fee_now.as_deref() == Some(fee.address.as_str()));
    Ok(receive_text(wallet, fee_checked))
}

/// What the screen shows of the fee key.
pub struct Fee {
    pub address: String,
    pub sol: u64,
    /// Lamports still missing for one send; 0 when one send is covered.
    pub missing: u64,
}

/// A menu answer.
#[derive(Debug, PartialEq, Eq)]
pub enum Choice {
    Send,
    Receive,
    Refresh,
    More,
    Wallets,
    Reclaim,
    Next,
    Previous,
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
        "5" => Choice::Wallets,
        "r" if deposit => Choice::Reclaim,
        "n" => Choice::Next,
        "p" => Choice::Previous,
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

/// The 0-based index of a row number shown in `start..end`.
pub fn pick_shown(line: &str, (start, end): (usize, usize)) -> Option<usize> {
    pick(line, end).filter(|at| *at >= start)
}

/// Token lines per page.
pub const PAGE: usize = 10;

/// The index range shown on `page` of `count` items, with the page clamped to the last one.
pub fn page_range(count: usize, page: usize) -> (usize, usize) {
    let last = count.saturating_sub(1) / PAGE;
    let start = page.min(last) * PAGE;
    (start, (start + PAGE).min(count))
}

/// The page line and the next/previous entries for `page` of `count` items; empty for one page.
fn pager(count: usize, page: usize, level: Level) -> String {
    if count <= PAGE {
        return String::new();
    }
    let (start, end) = page_range(count, page);
    let mut out = format!("  Tokens {}–{end} of {count}\n", start + 1);
    if end < count {
        out += &entry("n", "Next tokens", level);
    }
    if start > 0 {
        out += &entry("p", "Previous tokens", level);
    }
    out
}

/// The token whose mint starts with the typed text, among the given tokens.
pub fn by_prefix(tokens: &[TokenEntry], text: &str) -> Result<usize, String> {
    let text = text.trim();
    let found: Vec<usize> = (0..tokens.len())
        .filter(|&at| !text.is_empty() && tokens[at].mint.to_string().starts_with(text))
        .collect();
    match found[..] {
        [at] => Ok(at),
        [] => Err(NOT_CHOICE.into()),
        _ => Err(found.iter().fold(
            format!(
                "  Several tokens start with {}. Type more characters:\n",
                basalt_wire::shown(text)
            ),
            |out, &at| out + &format!("  {}\n", tokens[at].mint),
        )),
    }
}

/// What the Send list answer names.
#[derive(Debug, PartialEq, Eq)]
pub enum Asset {
    Sol,
    /// The index of a held token.
    Token(usize),
    /// A full address that is not the mint of a held token.
    Core(String),
}

/// How a step of the screen ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// Went back to the question or menu before it.
    Back,
    /// An action ran; its result waits for Enter.
    Done,
    /// A setting changed; the main screen follows at once.
    Quiet,
}

/// The Send list entry typed: a shown row number, a mint prefix with a non-digit, a full mint, else a Core asset address.
pub fn token_choice(
    tokens: &[TokenEntry],
    line: &str,
    shown: (usize, usize),
) -> Result<Asset, String> {
    match pick(line, tokens.len() + 1) {
        Some(0) => Ok(Asset::Sol),
        Some(at) if (shown.0..shown.1).contains(&(at - 1)) => Ok(Asset::Token(at - 1)),
        _ if line.trim().bytes().all(|b| b.is_ascii_digit()) => Err(MORE_MINT.into()),
        _ => match by_prefix(tokens, line) {
            Err(text) if text == NOT_CHOICE && valid_address(line) => {
                Ok(Asset::Core(line.trim().to_string()))
            }
            found => found.map(Asset::Token),
        },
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

/// The session options when the command line holds nothing else: `--local`, `--devnet`, `--network`, `--rpc`, `--key`, `--fees`.
pub fn options(argv: &[String]) -> Option<Vec<String>> {
    let mut at = 0;
    while let Some(word) = argv.get(at) {
        at += match word.as_str() {
            "--local" | "--devnet" => 1,
            "--key" | "--fees" | "--network" | "--rpc" if argv.get(at + 1).is_some() => 2,
            w if ["--key=", "--fees=", "--network=", "--rpc="]
                .iter()
                .any(|p| w.starts_with(p)) =>
            {
                1
            }
            _ => return None,
        };
    }
    Some(argv.to_vec())
}

/// Whether a debug build runs a recorded session.
pub fn test_session() -> bool {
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

/// How much styling the terminal gets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    None,
    Basic,
    Full,
}

/// The styling level: none, bold and dim, or bold and dim with 256 colours.
pub fn styled() -> Level {
    let var = |name: &str| std::env::var_os(name).is_some();
    let term = std::env::var("TERM").unwrap_or_default();
    let allowed = std::io::stdout().is_terminal()
        && !var("NO_COLOR")
        && term != "dumb"
        && (!cfg!(windows) || var("WT_SESSION"));
    level(
        allowed,
        term.contains("256color") || var("COLORTERM") || var("WT_SESSION"),
    )
}

/// The level for a terminal where styling is allowed and may announce 256 colours.
pub fn level(allowed: bool, colours: bool) -> Level {
    match (allowed, colours) {
        (false, _) => Level::None,
        (true, false) => Level::Basic,
        (true, true) => Level::Full,
    }
}

pub fn paint(text: &str, code: &str, level: Level) -> String {
    if level > Level::None && !code.is_empty() {
        format!("\x1b[{code}m{text}\x1b[0m")
    } else {
        text.to_string()
    }
}

/// The stone at launch, row by row: its characters without colour, with colour, and the paint of each cell
/// (a digit is a grey, darker as it grows; `e` and `E` are the ember vein; `h` is a pore).
const STONE: [(&str, &str, &str); 6] = [
    ("    ▄▄▄▄▄▄▄▄▄▄", "    ▄▄▄▄▄▄▄▄▄▄", "    0102322232"),
    (
        "  ▄▒▒▒▒░░░▓▓▓▓▓▓▓▄",
        "  ▄▒▒▒▒▒▒▒███████▄",
        "  01112eee33343335",
    ),
    (
        "  ▒▒▒▒ ▒▓░░░▓██▓▓██▄",
        "  ▒▒▒▒▒▒█▒▒▒███████▄",
        "  1212h24eEE44544564",
    ),
    (
        " ▒▒▒▓▒▓▓▓▓█░░░██████",
        " ▒▒▒█▒█████▒▒▒██████",
        " 1213233344EEE555566",
    ),
    (
        "▓▒▒▓ ▓▓ ▓██▓▓░░░███▀",
        "█▒▒█▒██▒█████▒▒▒███▀",
        "3223h23h45544eee5656",
    ),
    (
        "▀▓▓▓▓▓█████████▀▀▀",
        "▀██████████████▀▀▀",
        "233334545456665666",
    ),
];
/// The column where the words beside the stone start.
const BESIDE: usize = 29;

/// A key the user can type, in ember.
pub fn key(text: &str, level: Level) -> String {
    let code = match level {
        Level::Full => "38;5;166",
        _ => "1",
    };
    paint(text, code, level)
}

/// A menu line: its key and its label.
pub fn entry(k: &str, label: &str, level: Level) -> String {
    let pad = " ".repeat(k.len() - k.trim_end().len());
    format!("  {}{pad}  {label}\n", key(k.trim_end(), level))
}

/// One row of the stone at the given colour level.
fn stone_row(row: usize, level: Level) -> String {
    let (plain, coloured, paints) = STONE[row];
    match level {
        Level::None => plain.to_string(),
        Level::Basic => {
            let body = plain.trim_start();
            format!(
                "{}{}",
                " ".repeat(plain.chars().count() - body.chars().count()),
                paint(body, "2", level)
            )
        }
        Level::Full => {
            let mut out = String::new();
            let mut run = String::new();
            let mut last = ' ';
            for (cell, code) in coloured
                .chars()
                .zip(paints.chars().chain(std::iter::repeat(' ')))
            {
                if code != last {
                    out += &paint_cell(&run, last, level);
                    run.clear();
                    last = code;
                }
                run.push(cell);
            }
            out + &paint_cell(&run, last, level)
        }
    }
}

fn paint_cell(run: &str, code: char, level: Level) -> String {
    let colour = match code {
        ' ' => return run.to_string(),
        'e' => 166,
        'E' => 208,
        'h' => 236,
        digit => 247 - digit.to_digit(10).unwrap_or(0),
    };
    paint(run, &format!("38;5;{colour}"), level)
}

/// The launch drawing: a volcanic stone with an ember vein, the name, the network label and the rule.
pub fn banner(right: &str, level: Level) -> String {
    let beside = [
        (2, paint("B A S A L T", "1", level), 11),
        (3, paint("post-quantum wallet", "2", level), 19),
        (5, right.to_string(), right.chars().count()),
    ];
    let mut out = String::new();
    for (row, (plain, _, _)) in STONE.iter().enumerate() {
        let width = 3 + plain.chars().count();
        let mut line = format!("   {}", stone_row(row, level));
        if let Some((_, text, len)) = beside.iter().find(|(at, _, _)| *at == row) {
            let start = if row == 5 {
                64usize.saturating_sub(*len)
            } else {
                BESIDE
            };
            line += &" ".repeat(start.saturating_sub(width).max(1));
            line += text;
        }
        out += &line;
        out.push('\n');
    }
    out + &format!("  {RULE}\n")
}

/// The network label of the title line, with the host of a chosen endpoint.
pub fn network(profile: &basalt_net::Profile) -> String {
    let name = match profile.name {
        "devnet" => "devnet · test SOL only",
        name => name,
    };
    match profile.custom_host() {
        Some(host) => format!("{name} · {host}"),
        None => name.to_string(),
    }
}

/// Short mint labels, longer until no two mints share one.
pub fn short_labels(tokens: &[TokenEntry]) -> Vec<String> {
    let texts: Vec<String> = tokens.iter().map(|t| t.mint.to_string()).collect();
    let mints = texts
        .iter()
        .collect::<std::collections::BTreeSet<_>>()
        .len();
    let longest = texts.iter().map(String::len).min().unwrap_or(0);
    for more in 0.. {
        if 7 + 2 * more >= longest {
            break;
        }
        let labels: Vec<String> = texts
            .iter()
            .map(|t| format!("{}…{}", &t[..4 + more], &t[t.len() - 3 - more..]))
            .collect();
        let distinct: std::collections::BTreeSet<&String> = labels.iter().collect();
        if distinct.len() == mints {
            return labels;
        }
    }
    texts
}

fn units(token: &TokenEntry) -> String {
    basalt_wire::display_amount(token.amount, token.decimals)
}

/// An amount in its column of the wallet rows, never touching the text after it; a number past 40 characters shows its first 37 then `…`.
fn column(amount: &str) -> String {
    let (number, rest) = amount.split_at(amount.find(' ').unwrap_or(amount.len()));
    let shown = if number.chars().count() > 40 {
        format!("{}…{rest}", number.chars().take(37).collect::<String>())
    } else {
        amount.to_string()
    };
    format!("{:<14}", format!("{shown}  "))
}

fn one_unit(token: &TokenEntry) -> bool {
    token.decimals == 0 && token.amount == 1
}

fn sendable(wallet: &Wallet) -> Vec<TokenEntry> {
    let held = wallet
        .tokens
        .iter()
        .filter(|t| t.associated && t.amount > 0);
    held.cloned().collect()
}

fn sol(lamports: u64) -> String {
    basalt_wire::display_amount(lamports, 9)
}

/// A path with `~` for the home directory.
pub fn tilde(path: &std::path::Path) -> String {
    let home = std::env::var_os("HOME")
        .filter(|_| cfg!(unix))
        .map(std::path::PathBuf::from);
    match home.as_deref().and_then(|h| path.strip_prefix(h).ok()) {
        Some(rest) if !rest.as_os_str().is_empty() => {
            format!("~/{}", basalt_base::shown_path(rest))
        }
        _ => basalt_base::shown_path(path),
    }
}

/// The wallet key and fee key paths with what each is for, and the backup line.
pub fn keys_block(key: &str, fees: &str, styled: Level) -> String {
    let long = key.chars().count().max(fees.chars().count()) > 30;
    let width = key.chars().count().max(fees.chars().count()) + 3;
    let row = |label: &str, path: &str, use_: &str| {
        let label = paint(&format!("{label:<13}"), "2", styled);
        if long {
            format!("  {label}{path}\n  {}{use_}\n", " ".repeat(13))
        } else {
            format!("  {label}{path:<width$}{use_}\n")
        }
    };
    row("Wallet key", key, "needed to spend")
        + &row(
            "Fee key",
            fees,
            "pays network fees and returns an interrupted deposit",
        )
        + &format!("  {SAFE}\n")
}

/// The first-start text above the question.
pub fn first_text(folder: &str) -> String {
    format!("  {NO_WALLET}\n  Basalt creates a wallet key and a fee key in {folder}.\n  Nothing is sent to the network.\n")
}

/// The first-start choices under the first-start text.
pub fn first_choices(level: Level) -> String {
    format!(
        "\n{}{}\n  Enter  {CREATE_NEW}\n  q      Quit\n",
        entry("1", CREATE_NEW, level),
        entry("2", "Import a wallet from a backup", level)
    )
}

/// The More → Import text when both key files are in place.
pub fn both_present(key: &std::path::Path, fees: &std::path::Path) -> String {
    let folder = crate::state_folder(key);
    format!(
        "  Both keys are in place: {} and {}.\n  A file is never replaced: move the current ones out of {} first.\n",
        tilde(key),
        tilde(fees),
        tilde(&folder)
    )
}

/// The send choices: SOL, then each token, in the main screen's columns.
pub fn send_list(wallet: &Wallet, tokens: &[TokenEntry], page: usize, level: Level) -> String {
    let label = |text: &str| paint(&format!("{text:<10}"), "2", level);
    let mut out = entry("1", &format!("{}{}", label("SOL"), sol(wallet.sol)), level);
    let (start, end) = page_range(tokens.len(), page);
    let shorts = short_labels(tokens);
    for (at, t) in tokens[start..end].iter().enumerate() {
        let line = format!(
            "{}{}{}",
            label("Token"),
            column(&units(t)),
            shorts[start + at]
        );
        out += &entry(&(start + at + 2).to_string(), &line, level);
    }
    out + &pager(tokens.len(), page, level)
}

/// The title line of every screen.
pub fn header(right: &str, styled: Level) -> String {
    let gap = 62usize
        .saturating_sub("Basalt".len() + right.chars().count())
        .max(2);
    format!(
        "  {}{}{right}\n  {RULE}\n",
        paint("Basalt", "1", styled),
        " ".repeat(gap)
    )
}

/// The main screen.
pub fn screen(wallet: &Wallet, right: &str, styled: Level, first: bool) -> String {
    let label = |text: &str| paint(&format!("{text:<10}"), "2", styled);
    let mut out = if first {
        banner(right, styled)
    } else {
        header(right, styled)
    };
    if wallet.unread {
        out += &format!("{UNREAD}\n\n");
        for (k, label) in [("3", "Refresh"), ("4", "More"), ("5", WALLETS)] {
            out += &entry(k, label, styled);
        }
        return out + &entry("q", "Quit", styled);
    }
    if wallet.stale {
        out += &format!("{STALE}\n");
    }
    out += &format!("  {}{}\n", label("Wallet"), wallet.address);
    if wallet.encrypted {
        out += &format!("  {}encrypted\n", label("Key"));
    }
    out += &format!("  {}{}\n", label("SOL"), sol(wallet.sol));
    let (start, end) = page_range(wallet.tokens.len(), wallet.page);
    let shorts = short_labels(&wallet.tokens);
    for (token, short) in wallet.tokens[start..end].iter().zip(&shorts[start..end]) {
        let amount = column(&crate::commands::token_units(token));
        out += &format!("  {}{amount}{short}\n", label("Token"));
    }
    if wallet.tokens.len() > PAGE {
        out += &format!("  Tokens {}–{end} of {}\n", start + 1, wallet.tokens.len());
    }
    if !wallet.empty.is_empty() {
        out += &format!(
            "  {} empty token accounts   {MORE} → {CLOSE_TOKEN}\n",
            wallet.empty.len()
        );
    }
    if let Some(fee) = &wallet.fee {
        out += &format!("\n  {}{}\n", label("Fee key"), fee.address);
        let amount = column(&sol(fee.sol));
        out += &format!("  {}{amount}{FEE_USE}\n", label("SOL"));
    }
    let mut hints = String::new();
    if let Some(line) = &wallet.no_fee {
        for part in crate::fit(line).lines() {
            hints += &format!("  {part}\n");
        }
    }
    if wallet.sol == 0 && wallet.tokens.is_empty() {
        let fund = if right.starts_with("devnet") {
            FUND_DEVNET
        } else {
            FUND_LOCAL
        };
        hints += &format!("  {fund}\n");
    }
    if let Some(count) = wallet.over {
        for part in crate::fit(&basalt_assets::over_limit_text(count)).lines() {
            hints += &format!("  {part}\n");
        }
    }
    if let Some(notice) = &wallet.notice {
        for part in crate::fit(notice).lines() {
            hints += &format!("  {part}\n");
        }
    }
    if let Some(fee) = wallet.fee.as_ref().filter(|f| f.missing > 0) {
        hints += &format!(
            "  Add at least {} SOL to the fee key before your first send.\n",
            sol(fee.missing)
        );
    }
    if !hints.is_empty() {
        out += &format!("\n{hints}");
    }
    out += "\n";
    for (k, label) in [
        ("1", "Send"),
        ("2", "Receive"),
        ("3", "Refresh"),
        ("4", "More"),
        ("5", WALLETS),
    ] {
        out += &entry(k, label, styled);
    }
    if end < wallet.tokens.len() {
        out += &entry("n", "Next tokens", styled);
    }
    if start > 0 {
        out += &entry("p", "Previous tokens", styled);
    }
    if wallet.deposit > 0 {
        let amount = crate::commands::grouped(wallet.deposit);
        out += &entry(
            "r",
            &format!("Return the waiting deposit ({amount} lamports)"),
            styled,
        );
    }
    out + &entry("q", "Quit", styled)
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
            if guided || words.first().is_some_and(|w| w == "send") {
                mark(&mut args);
            }
            Ok(args)
        }
        Parsed::Help(text) => Err(text.to_string()),
        Parsed::Usage(text) => Err(text),
    }
}

/// The Network screen: both networks, the one in use marked.
pub fn network_text(current: &str, level: Level) -> String {
    let row = |k: &str, name: &str, note: &str, this: bool| {
        let note = match (this, note) {
            (false, note) => note.to_string(),
            (true, "") => "current".to_string(),
            (true, note) => format!("current · {note}"),
        };
        entry(k, &format!("{name:<12}{}", paint(&note, "2", level)), level)
    };
    row("1", "Mainnet", "", current == "mainnet")
        + &row("2", "Devnet", "test SOL only", current == "devnet")
}

/// The network chosen on the Network screen when it differs from the current one.
pub fn network_choice(line: &str, current: &str) -> Option<&'static str> {
    let chosen = match line.trim() {
        "1" => "mainnet",
        "2" => "devnet",
        _ => return None,
    };
    (chosen != current).then_some(chosen)
}

/// The words of a Core asset send.
pub fn asset_words(asset: &str, to: &str) -> Vec<String> {
    words(&["send", to, "--asset", asset])
}

/// Whole lamports for a typed SOL amount; refuses more than 9 decimals.
pub fn lamports(text: &str) -> Result<u64, String> {
    let text = text.trim();
    if !valid_amount(text) {
        return Err(NOT_AMOUNT.into());
    }
    basalt_wire::send_amount(text, 9, false).map_err(|e| match e {
        basalt_base::Error::Refused(t) if t.contains("decimal places") => {
            "  SOL has at most 9 decimal places.".into()
        }
        e => format!("  {e}"),
    })
}

/// The words of a plan of these payments.
pub fn plan_words(payments: &[(String, u64)]) -> Vec<String> {
    let mut out = words(&["plan"]);
    for (to, amount) in payments {
        out.extend(["--pay".to_string(), format!("{to}:{amount}")]);
    }
    out
}

/// A line split into words as a POSIX shell would: quotes and backslashes; none when a quote is open.
pub fn shell_words(line: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut word: Option<String> = None;
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            ' ' | '\t' | '\n' => out.extend(word.take()),
            '\'' => {
                let w = word.get_or_insert_with(String::new);
                loop {
                    match chars.next()? {
                        '\'' => break,
                        c => w.push(c),
                    }
                }
            }
            '"' => {
                let w = word.get_or_insert_with(String::new);
                loop {
                    match chars.next()? {
                        '"' => break,
                        '\\' => match chars.next()? {
                            c @ ('"' | '\\' | '$' | '`') => w.push(c),
                            c => {
                                w.push('\\');
                                w.push(c);
                            }
                        },
                        c => w.push(c),
                    }
                }
            }
            '\\' => {
                let next = chars.next()?;
                word.get_or_insert_with(String::new).push(next);
            }
            c => word.get_or_insert_with(String::new).push(c),
        }
    }
    out.extend(word);
    Some(out)
}

/// The network a set of words names: `--local`, `--devnet` or `--network NAME`.
fn named_network(words: &[String]) -> Option<String> {
    let mut at = 0;
    let mut found = None;
    while let Some(word) = words.get(at) {
        match word.as_str() {
            "--local" => found = Some("local".to_string()),
            "--devnet" => found = Some("devnet".to_string()),
            "--network" => {
                found = words.get(at + 1).cloned();
                at += 1;
            }
            w if w.starts_with("--network=") => found = Some(w["--network=".len()..].to_string()),
            _ => {}
        }
        at += 1;
    }
    found
}

fn has(words: &[String], name: &str) -> bool {
    words
        .iter()
        .any(|w| w == name || w.starts_with(&format!("{name}=")))
}

/// The claim words for a pasted `basalt claim …` line on the session's network, run with the session's endpoint and key files.
pub fn claim_words(line: &str, network: &str, options: &[String]) -> Result<Vec<String>, String> {
    if line.chars().count() > crate::LINE_LIMIT {
        return Err(NOT_CLAIM.into());
    }
    let parts = shell_words(line).ok_or(NOT_CLAIM)?;
    if !matches!(
        parts.first().map(String::as_str),
        Some("basalt" | "./basalt")
    ) {
        return Err(NOT_CLAIM.into());
    }
    let rest = &parts[1..];
    let mut at = 0;
    while let Some(word) = rest.get(at).filter(|w| w.starts_with('-')) {
        let valued = ["--network", "--rpc", "--key", "--fees"].contains(&word.as_str());
        at += 1 + usize::from(valued);
    }
    if rest.get(at).map(String::as_str) != Some("claim") {
        return Err(NOT_CLAIM.into());
    }
    let rest: Vec<String> = rest[..at].iter().chain(&rest[at + 1..]).cloned().collect();
    if let Some(named) = named_network(&rest) {
        if named != network {
            return Err(format!(
                "  This claim is for {} and the wallet screen is on {network}.",
                basalt_wire::shown(&named)
            ));
        }
    }
    let mut data = words(&["claim"]);
    let mut at = 0;
    while let Some(word) = rest.get(at) {
        at += 1;
        let name = word.split('=').next().unwrap_or(word);
        let joined = word.contains('=');
        match name {
            "--request" | "--next" | "--wallet" => {
                data.push(word.clone());
                if !joined {
                    data.push(rest.get(at).ok_or(NOT_CLAIM)?.clone());
                    at += 1;
                }
            }
            "--network" | "--rpc" | "--key" | "--fees" | "--priority-fee" => {
                at += usize::from(!joined)
            }
            "--local" | "--devnet" | "--verbose" | "--yes" => {}
            _ if word.starts_with('-') => return Err(NOT_CLAIM.into()),
            _ => data.push(word.clone()),
        }
    }
    Ok(data.into_iter().chain(options.iter().cloned()).collect())
}

/// The `--wallet` of claim words when it is not the wallet shown.
pub fn other_wallet(items: &[String], shown: &str) -> Option<String> {
    let at = items
        .iter()
        .position(|w| w == "--wallet" || w.starts_with("--wallet="))?;
    let named = match items[at].split_once('=') {
        Some((_, value)) => value.to_string(),
        None => items.get(at + 1)?.clone(),
    };
    (named != shown).then(|| basalt_wire::shown(&named))
}

/// These words with the session's priority fee when they send and do not name one.
pub fn with_priority(items: &[String], priority: Option<u64>) -> Vec<String> {
    let mut out = items.to_vec();
    let sends = matches!(
        items.first().map(String::as_str),
        Some("send" | "plan" | "claim")
    );
    if let Some(price) = priority.filter(|_| sends && !has(items, "--priority-fee")) {
        out.extend(["--priority-fee".to_string(), price.to_string()]);
    }
    out
}

/// The Priority fee entry label.
pub fn priority_label(priority: Option<u64>) -> String {
    format!(
        "Priority fee: {}",
        priority.map_or("none".to_string(), |p| p.to_string())
    )
}

fn more_entries(
    fee: bool,
    close: bool,
    network: Option<&basalt_net::Profile>,
    priority: Option<u64>,
) -> Vec<String> {
    let first = fee
        .then_some(TOP_UP.to_string())
        .into_iter()
        .chain(close.then_some(CLOSE_TOKEN.to_string()))
        .chain([PLANS.to_string()]);
    let switches = network.map(|p| {
        let rpc = p.custom_host().unwrap_or("public".into());
        [
            format!("Network: {}", p.name),
            format!("RPC endpoint: {rpc}"),
        ]
    });
    first
        .into_iter()
        .chain(switches.into_iter().flatten())
        .chain([
            BACKUP_TITLE.to_string(),
            IMPORT_TITLE.to_string(),
            priority_label(priority),
            HELP.to_string(),
        ])
        .collect()
}

/// Whether a wallet file name is 1 to 24 of `a-z A-Z 0-9 - _`, not starting with `-`.
pub fn valid_name(name: &str) -> bool {
    (1..=24).contains(&name.len())
        && !name.starts_with('-')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

/// Whether a name is a Windows device name such as `CON` or `com1`.
pub fn device_name(name: &str) -> bool {
    let name = name.to_ascii_uppercase();
    ["CON", "PRN", "AUX", "NUL"].contains(&name.as_str())
        || (name.len() == 4
            && ["COM", "LPT"].contains(&&name[..3])
            && name.as_bytes()[3].is_ascii_digit())
}

/// The folder of the wallet keys.
pub fn wallets_folder() -> std::path::PathBuf {
    crate::expand("~/.basalt/wallets")
}

/// The wallet keys: each regular `NAME.pem` of `folder`, ordered by the number of `wallet-N` then by name.
pub fn wallet_list(folder: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut found: Vec<(u64, String, std::path::PathBuf)> = std::fs::read_dir(folder)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.file_type().is_ok_and(|t| t.is_file()))
        .filter_map(|e| {
            let file = e.file_name().to_str()?.to_string();
            let (name, suffix) = file.split_at_checked(file.len().checked_sub(4)?)?;
            let name = suffix
                .eq_ignore_ascii_case(".pem")
                .then(|| name.to_string())?;
            let number = name
                .strip_prefix("wallet-")
                .and_then(|n| n.parse().ok())
                .unwrap_or(u64::MAX);
            valid_name(&name).then(|| (number, name, e.path()))
        })
        .collect();
    found.sort();
    found.into_iter().map(|(_, _, path)| path).collect()
}

/// The wallet keys of `wallets` in this Basalt folder, once both folders pass the private-folder check.
pub fn wallets_in(basalt: &std::path::Path) -> Result<Vec<std::path::PathBuf>, Fail> {
    let folder = basalt.join("wallets");
    for path in [basalt, folder.as_path()] {
        basalt_keys::private_directory(path, false)?;
    }
    Ok(wallet_list(&folder))
}

/// The first `wallet-N.pem` of `folder` with no file at it.
pub fn next_wallet(folder: &std::path::Path) -> std::path::PathBuf {
    (1..)
        .map(|n| folder.join(format!("wallet-{n}.pem")))
        .find(|path| std::fs::symlink_metadata(path).is_err())
        .unwrap_or_default()
}

/// The options with `--key` set to this file, or without `--key` for `None`.
pub fn with_key(options: &[String], key: Option<&std::path::Path>) -> Vec<String> {
    let mut kept = Vec::new();
    let mut at = 0;
    while let Some(word) = options.get(at) {
        at += 1;
        match word.as_str() {
            "--key" => at += 1,
            w if w.starts_with("--key=") => {}
            w => kept.push(w.to_string()),
        }
    }
    if let Some(key) = key {
        kept.extend(["--key".to_string(), key.display().to_string()]);
    }
    kept
}

/// One wallet of the Wallets list: number, name and marks, then the address, or the name and why its key cannot be read.
pub fn wallet_row(
    number: usize,
    path: &std::path::Path,
    address: &Result<String, String>,
    (encrypted, current): (bool, bool),
    level: Level,
) -> String {
    let name = path.file_stem().unwrap_or_default().to_string_lossy();
    match address {
        Ok(address) => {
            let sealed = if encrypted { "   encrypted" } else { "" };
            let mark = if current { "   current" } else { "" };
            let indent = " ".repeat(number.to_string().len() + 4);
            entry(&number.to_string(), &format!("{name}{sealed}{mark}"), level)
                + &format!("{indent}{address}\n")
        }
        Err(text) => entry(
            &number.to_string(),
            &format!("{name}  {}", text.lines().next().unwrap_or_default()),
            level,
        ),
    }
}

/// Whether `folder` has a file `NAME.pem`, letter case ignored.
pub fn name_taken(folder: &std::path::Path, name: &str) -> bool {
    let file = format!("{name}.pem");
    std::fs::read_dir(folder)
        .into_iter()
        .flatten()
        .flatten()
        .any(|e| e.file_name().to_string_lossy().eq_ignore_ascii_case(&file))
}

fn words(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

struct Session {
    options: Vec<String>,
    /// The priority fee of this session's sends, plans and claims.
    priority: Option<u64>,
    styled: Level,
    /// Whether questions are read key by key.
    keys: bool,
    /// The rows of the menu on screen, until a question reads them.
    rows: Vec<crate::keys::Row>,
    /// Whether Esc goes back from the menu on screen.
    esc: bool,
    ended: bool,
    changed: bool,
    /// True when the last prompt was answered with an empty line.
    blank: bool,
    /// True when the last prompt was answered with Esc.
    escaped: bool,
    /// The row the next question highlights first.
    start: usize,
    /// The request number the last action was refused for as already used.
    used: Option<u64>,
    /// True when another wallet was chosen since the screen was last read.
    switched: bool,
}

/// The request number a refusal names as already used by an earlier send.
pub fn used_request(text: &str) -> Option<u64> {
    let number = match text.strip_prefix("Request ") {
        Some(rest) if rest.contains(" of this wallet was used ") => rest.split(' ').next(),
        _ => text
            .strip_prefix("The earlier send of this wallet went through (request ")
            .and_then(|rest| rest.split(')').next()),
    };
    number?.parse().ok()
}

/// The question for the address of payment `n` of a plan.
pub fn payment_prompt(n: usize) -> String {
    match n {
        1 => "  Pay 1 to  > ".to_string(),
        n => format!("  Pay {n} to  (Enter to finish) > "),
    }
}

/// The program and arguments that open an absolute folder in the system file manager; `root` is `SystemRoot`.
pub fn opener(
    os: &str,
    folder: &std::path::Path,
    root: Option<std::ffi::OsString>,
) -> Option<(std::path::PathBuf, Vec<std::ffi::OsString>)> {
    let folder = folder.as_os_str().to_owned();
    Some(match os {
        "macos" => ("open".into(), vec!["--".into(), folder]),
        "windows" => (
            basalt_keys::system_file(root, "explorer.exe")?,
            vec![folder],
        ),
        _ => ("xdg-open".into(), vec![folder]),
    })
}

fn open_folder(folder: &std::path::Path) -> bool {
    let folder = crate::absolute(folder);
    if !std::fs::symlink_metadata(&folder).is_ok_and(|info| info.is_dir()) {
        return false;
    }
    let Some((program, args)) = opener(
        std::env::consts::OS,
        &folder,
        std::env::var_os("SystemRoot"),
    ) else {
        return false;
    };
    std::process::Command::new(program)
        .args(args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .is_ok()
}

impl Session {
    fn read(&mut self, prompt: &str) -> Option<String> {
        print!("{prompt}");
        std::io::stdout().flush().ok();
        let line = (!self.ended).then(|| self.line()).flatten();
        let Some(line) = line else {
            self.ended = true;
            println!();
            return None;
        };
        crate::line_read();
        Some(line.trim().to_string())
    }

    fn line(&mut self) -> Option<String> {
        let rows = std::mem::take(&mut self.rows);
        let start = std::mem::take(&mut self.start);
        self.escaped = false;
        #[cfg(unix)]
        if self.keys {
            let esc = self.esc || rows.is_empty();
            let (line, escaped) = crate::keys::ask(rows, start, esc, self.styled)?;
            self.escaped = escaped;
            return Some(line);
        }
        let _ = start;
        drop(rows);
        crate::answer()
    }

    /// Prints a menu; its rows are the ones the next question moves over.
    fn menu(&mut self, text: &str, esc: bool) {
        let first = crate::lines();
        print!("{text}");
        if self.keys {
            self.rows = crate::keys::rows_in(text, first, self.styled);
            self.esc = esc;
        }
    }

    /// The hint under a menu or over a question.
    fn hint(&self) -> &'static str {
        match (self.keys, self.rows.is_empty(), self.esc) {
            (false, _, _) => BACK,
            (true, true, _) => crate::keys::BACK_HINT,
            (true, false, true) => crate::keys::MENU_HINT,
            (true, false, false) => crate::keys::MAIN_HINT,
        }
    }

    /// One answer; an empty line gives `None` and is remembered.
    fn answered(&mut self, prompt: &str) -> Option<String> {
        let line = self.read(prompt)?;
        self.blank = line.is_empty();
        (!self.blank).then_some(line)
    }

    fn pause(&mut self, text: &str) {
        let gap = if crate::after_blank() { "" } else { "\n" };
        self.read(&format!("{gap}{text}"));
    }

    fn title(&self, text: &str) {
        println!("\n  {}\n", paint(text, "1", self.styled));
    }

    fn prompt(&self, label: &str) -> String {
        format!("  {label}{}", key(">", self.styled)) + " "
    }

    fn fail(&self, fail: &Fail) {
        crate::indent(true);
        show_error(fail);
        crate::indent(false);
    }

    /// The key paths, the folder line and the choice to open the folder.
    fn backup(&mut self, key: &std::path::Path, fees: &std::path::Path) {
        let sealed = basalt_keys::read_key(key).is_ok_and(|pem| {
            basalt_keys::is_encrypted(&pem) && basalt_keys::public_key(&pem).is_ok()
        });
        let shown = tilde(key) + if sealed { "   encrypted" } else { "" };
        print!("{}", keys_block(&shown, &tilde(fees), self.styled));
        let folder = crate::state_folder(key);
        let label = paint(&format!("{:<9}", "Folder"), "2", self.styled);
        println!("\n  {label}{}", folder.display());
        if crate::absolute(fees).parent() != Some(&crate::absolute(&folder)) {
            println!(
                "  The fee key is in {}",
                fees.parent().unwrap_or(fees).display()
            );
        }
        print!("\n{}", entry("o    ", OPEN, self.styled));
        println!("{CONTINUE}");
        let choice = self.read(&self.prompt(""));
        if choice.is_some_and(|c| c.eq_ignore_ascii_case("o")) && !open_folder(&folder) {
            println!("{NOT_OPENED} {}", folder.display());
            self.pause(CONTINUE);
        }
    }

    fn ask<T>(
        &mut self,
        prompt: &str,
        error: &str,
        check: impl Fn(&str) -> Option<T>,
    ) -> Option<T> {
        self.ask_with(prompt, |l| check(l).ok_or_else(|| error.to_string()))
    }

    /// One checked answer; `None` after an empty line, three wrong answers or the end of input.
    fn ask_with<T>(
        &mut self,
        prompt: &str,
        check: impl Fn(&str) -> Result<T, String>,
    ) -> Option<T> {
        let rows = std::mem::take(&mut self.rows);
        for _ in 0..3 {
            self.rows = rows.clone();
            let line = self.answered(&prompt.replace('>', &key(">", self.styled)))?;
            match check(&line) {
                Ok(value) => return Some(value),
                Err(error) => println!("{error}"),
            }
        }
        None
    }

    /// The line that says how to go back from a question.
    fn back(&self) {
        println!("{}", self.hint());
    }

    /// A choice among `count` numbered entries.
    fn pick_entry(&mut self, count: usize) -> Option<usize> {
        self.ask("  > ", NOT_CHOICE, |l| pick(l, count))
    }

    /// Runs an action on the wallet and fee key shown; a different loaded key refreshes the screen.
    fn act(&mut self, items: &[String], wallet: &Wallet) {
        let options = self.options.clone();
        self.act_with(items, &options, wallet);
    }

    /// Runs these words with these options and the session's priority fee.
    fn act_with(&mut self, items: &[String], options: &[String], wallet: &Wallet) {
        let items = with_priority(items, self.priority);
        match command(&items, options) {
            Ok(mut args) => {
                println!();
                let fee = wallet.fee.as_ref().map(|f| f.address.clone());
                args.expect = Some((wallet.address.clone(), fee));
                let verbose = args.flag("verbose");
                crate::indent(true);
                let result = execute(args);
                self.changed = matches!(&result, Err(f) if f.text == CHANGED);
                self.used = result.as_ref().err().and_then(|f| used_request(&f.text));
                let no_asset = matches!(&result, Err(f) if f.text.contains(" is not a Metaplex Core asset on "));
                match result {
                    Err(f) if f.text == "Cancelled." || f.text == CANCELLED => {
                        println!("{CANCELLED}")
                    }
                    result => {
                        report(result, verbose);
                    }
                }
                if no_asset {
                    println!("{NO_TOKEN}");
                }
                crate::indent(false);
            }
            Err(text) => {
                crate::indent(true);
                eprint!("{text}");
                crate::indent(false);
            }
        }
    }

    fn paths(&self, verb: &str) -> Result<(std::path::PathBuf, std::path::PathBuf), Fail> {
        let args = command(&words(&[verb]), &self.options).map_err(|t| Fail {
            text: t.trim().to_string(),
            detail: t,
        })?;
        let profile = crate::profile(&args)?;
        let (key, fees) = key_paths(&args, &profile)?;
        Ok((key.unwrap_or_default(), fees))
    }

    fn args(&self) -> Result<Args, Fail> {
        command(&words(&["assets"]), &self.options).map_err(|t| Fail {
            text: t.trim().to_string(),
            detail: t,
        })
    }

    fn profile(&self) -> Result<basalt_net::Profile, Fail> {
        crate::profile(&self.args()?)
    }

    fn label(&self) -> String {
        self.profile().map_or("".into(), |p| network(&p))
    }

    /// Keeps the session options except the network and endpoint choices, then adds these words.
    fn choose(&mut self, add: &[&str]) {
        let mut kept = Vec::new();
        let mut at = 0;
        while let Some(word) = self.options.get(at) {
            at += 1;
            match word.as_str() {
                "--devnet" => {}
                "--network" | "--rpc" => at += 1,
                w if w.starts_with("--network=") || w.starts_with("--rpc=") => {}
                w => kept.push(w.to_string()),
            }
        }
        kept.extend(words(add));
        self.options = kept;
        basalt_net::forget();
    }

    /// Saves one setting beside the keys; says why when it cannot.
    fn save(&self, name: &str, value: Option<&str>) -> bool {
        let saved = self.args().map(|args| {
            let path = crate::settings_checked(&args).map_err(|f| f.text)?;
            let mut settings = crate::read_settings(&path).map_err(|f| f.text)?;
            crate::settings_replaceable(&path).map_err(|f| f.text)?;
            match value {
                Some(value) => settings.insert(name.into(), value.into()),
                None => settings.remove(name),
            };
            crate::write_settings(&path, &settings).map_err(|e| e.to_string())
        });
        match saved {
            Ok(Ok(())) => true,
            Ok(Err(reason)) => {
                println!("  The setting could not be saved: {reason}");
                false
            }
            Err(fail) => {
                self.fail(&fail);
                false
            }
        }
    }

    /// Uses this endpoint for the rest of the session, over `BASALT_RPC` when it is set.
    fn keep_endpoint(&mut self, network: &str, url: &str) {
        match crate::chosen(&[std::env::var("BASALT_RPC").ok()]) {
            Some(_) => {
                self.choose(&["--network", network, "--rpc", url]);
                println!("{ENV_RPC}");
                self.pause(CONTINUE);
            }
            None => self.choose(&["--network", network]),
        }
    }

    /// Lists both networks; saves and switches to the other one when it is chosen; whether it switched.
    fn switch_network(&mut self) -> bool {
        let Ok(profile) = self.profile() else {
            return false;
        };
        self.title("Network");
        self.menu(&network_text(profile.name, self.styled), true);
        self.start = usize::from(profile.name == "devnet");
        println!("\n{}", self.hint());
        let Some(chosen) = self.pick_entry(2) else {
            return false;
        };
        let Some(other) = network_choice(&(chosen + 1).to_string(), profile.name) else {
            return false;
        };
        if !self.save("network", Some(other)) {
            return false;
        }
        self.choose(&["--network", other]);
        println!("  Now on {other}. Each network has its own wallet address.");
        true
    }

    /// Asks for an endpoint of the current network, checks it and saves it.
    fn choose_endpoint(&mut self) -> Step {
        let Ok(profile) = self.profile() else {
            return Step::Done;
        };
        let name = format!("rpc.{}", profile.name);
        self.back();
        let Some(url) = self.answered(&ENDPOINT.replace('>', &key(">", self.styled))) else {
            return Step::Back;
        };
        if url.eq_ignore_ascii_case("p") {
            if self.save(&name, None) {
                let Ok(base) = crate::named(profile.name) else {
                    return Step::Quiet;
                };
                self.keep_endpoint(profile.name, &base.endpoint.unwrap_or_default());
            }
            return Step::Quiet;
        }
        let checked = crate::named(profile.name).and_then(|base| {
            let chosen = base.with_endpoint(&url)?;
            basalt_net::verify_genesis(&basalt_net::connect(&chosen), &chosen)?;
            Ok(())
        });
        match checked {
            Ok(()) => {
                if self.save(&name, Some(&url)) {
                    self.keep_endpoint(profile.name, &url);
                }
                Step::Quiet
            }
            Err(fail) => {
                self.fail(&fail);
                Step::Done
            }
        }
    }

    fn wallet(&self, page: usize) -> Result<Wallet, Fail> {
        let (key_path, fee_path) = self.paths("assets")?;
        let profile = self.profile()?;
        let (pem, key, address) = crate::commands::wallet_key(&key_path, &profile)?;
        let encrypted = basalt_keys::is_encrypted(&pem);
        let (rpc, program) = basalt_net::open(&profile)?;
        let notice = crate::commands::send_notice(&profile)?;
        let vault = basalt_flow::vault_state(&rpc, &program, &profile.domain, &key, &address)?;
        let balance = basalt_flow::sol_balance(&rpc, &vault)?;
        let fee = if std::fs::symlink_metadata(&fee_path).is_ok() {
            let payer = basalt_keys::read_fee_key(&fee_path)?;
            let budget = basalt_flow::fee_budget(&rpc, &crate::commands::fee_pubkey(&payer))?;
            let get = |name: &str| budget[name].as_u64().unwrap_or(0);
            let missing = if get("sends") == 0 {
                get("minimum").saturating_sub(get("fee_balance"))
            } else {
                0
            };
            Some(Fee {
                address: crate::commands::fee_pubkey(&payer).to_string(),
                sol: get("fee_balance"),
                missing,
            })
        } else {
            None
        };
        let mut listing = basalt_assets::list_tokens(&rpc, &vault.address)?;
        let (start, end) = page_range(listing.tokens.len(), page);
        let page = start / PAGE;
        basalt_assets::describe_listing(&rpc, &mut listing.tokens[start..end])?;
        let no_fee = fee
            .is_none()
            .then(|| crate::commands::no_fee_line(&fee_path));
        Ok(Wallet {
            fee,
            no_fee,
            stale: false,
            notice,
            profile,
            unread: false,
            encrypted,
            address: address.to_string(),
            sol: balance["spendable_lamports"].as_u64().unwrap_or(0),
            tokens: listing.tokens,
            empty: listing.empty,
            over: listing.over,
            page,
            deposit: crate::guide::deposit(&rpc, &program, &vault, &fee_path)?,
        })
    }

    /// Send; whether it ended with a result to read.
    fn send(&mut self, wallet: &Wallet) -> bool {
        self.title(SEND_TITLE);
        if wallet.unread {
            println!("{UNREAD}");
            return true;
        }
        let mut tokens = sendable(wallet);
        while !self.ended {
            let token = match self.choose_token(wallet, &mut tokens) {
                None => return false,
                Some(Asset::Sol) => None,
                Some(Asset::Token(at)) => Some(&tokens[at]),
                Some(Asset::Core(asset)) => {
                    println!("  Core asset {asset}");
                    if let Some(to) =
                        self.ask(TO, NOT_ADDRESS, |l| valid_address(l).then(|| l.to_string()))
                    {
                        self.act(&asset_words(&asset, &to), wallet);
                        return true;
                    }
                    continue;
                }
            };
            if let Some(t) = token {
                println!("  Token    {}", t.mint);
            }
            while !self.ended {
                let amount = match token {
                    Some(t) if one_unit(t) => "1".to_string(),
                    _ => {
                        let available = token.map_or(sol(wallet.sol), units);
                        let prompt = format!("  Amount   (up to {available}) > ");
                        match self.ask(&prompt, NOT_AMOUNT, |l| {
                            valid_amount(l).then(|| l.to_string())
                        }) {
                            Some(amount) => amount,
                            None => break,
                        }
                    }
                };
                if let Some(to) =
                    self.ask(TO, NOT_ADDRESS, |l| valid_address(l).then(|| l.to_string()))
                {
                    self.act(&send_words(token, &amount, &to), wallet);
                    return true;
                }
                if token.is_some_and(one_unit) {
                    break;
                }
            }
        }
        false
    }

    /// Reads the wallet until its request number is past `request`, at most as often as a read behind the network;
    /// later reads of this process are then not served from an earlier slot.
    fn catch_up(&self, address: &str, request: u64) {
        let (Ok(profile), Ok(address)) = (self.profile(), address.parse()) else {
            return;
        };
        let Ok((rpc, _)) = basalt_net::open(&profile) else {
            return;
        };
        for left in (0..=basalt_net::BEHIND_READS).rev() {
            let read = if left == basalt_net::BEHIND_READS {
                basalt_net::read_account_at
            } else {
                basalt_net::read_account_fresh_at
            };
            if let Ok((Some(account), Some(at))) = read(&rpc, &address) {
                let nonce = account
                    .data
                    .get(72..80)
                    .map(|word| u64::from_le_bytes(word.try_into().unwrap()));
                if nonce.is_some_and(|nonce| nonce > request) {
                    rpc.confirmed_in(at);
                    return;
                }
            }
            if left > 0 {
                std::thread::sleep(basalt_net::BEHIND_PAUSE);
            }
        }
    }

    /// Mint facts for one page of tokens, read from the network.
    fn describe(&self, tokens: &mut [TokenEntry]) -> Result<(), Fail> {
        let profile = self.profile()?;
        let (rpc, _) = basalt_net::open(&profile)?;
        Ok(basalt_assets::describe(&rpc, tokens)?)
    }

    /// The Send list, paged: 1 for SOL, a token number, a mint prefix or a Core asset address.
    fn choose_token(&mut self, wallet: &Wallet, tokens: &mut [TokenEntry]) -> Option<Asset> {
        let mut page = 0;
        for _ in 0..3 + 2 * tokens.len().div_ceil(PAGE) {
            let (start, end) = page_range(tokens.len(), page);
            if let Err(fail) = self.describe(&mut tokens[start..end]) {
                self.fail(&fail);
                return None;
            }
            self.menu(&send_list(wallet, tokens, page, self.styled), true);
            println!("\n{ASSET_HINT}\n\n{}", self.hint());
            let line = self.answered(&ASSET.replace('>', &key(">", self.styled)))?;
            match line.trim().to_lowercase().as_str() {
                "n" if end < tokens.len() => page += 1,
                "p" if start > 0 => page -= 1,
                _ => match token_choice(tokens, &line, (start, end)) {
                    Ok(Asset::Token(at)) => {
                        self.describe(std::slice::from_mut(&mut tokens[at])).ok()?;
                        return Some(Asset::Token(at));
                    }
                    Ok(asset) => return Some(asset),
                    Err(text) => println!("{text}"),
                },
            }
        }
        None
    }

    fn receive(&self, wallet: &Wallet) {
        self.title(RECEIVE_TITLE);
        let (now, fee_now) = match self.paths("assets") {
            Err(fail) => (Err(fail), None),
            Ok((key, fees)) => (
                crate::commands::wallet_key(&key, &wallet.profile).map(|(_, _, a)| a.to_string()),
                basalt_keys::read_fee_key(&fees)
                    .ok()
                    .map(|payer| crate::commands::fee_pubkey(&payer).to_string()),
            ),
        };
        match receive_checked(wallet, now, fee_now) {
            Ok(text) => print!("{text}"),
            Err(fail) => self.fail(&fail),
        }
    }

    /// The More menu, shown again after a step back.
    fn more(&mut self, wallet: &Wallet) -> Step {
        let empty: Vec<&TokenEntry> = wallet.empty.iter().filter(|t| t.associated).collect();
        while !self.ended {
            let step = self.more_once(wallet, &empty);
            if step != Step::Back {
                return step;
            }
        }
        Step::Back
    }

    fn more_once(&mut self, wallet: &Wallet, empty: &[&TokenEntry]) -> Step {
        self.title(MORE);
        let profile = self.profile().ok().filter(|p| p.name != "local");
        let entries = more_entries(
            wallet.fee.is_some(),
            !empty.is_empty(),
            profile.as_ref(),
            self.priority,
        );
        let text: String = entries
            .iter()
            .enumerate()
            .map(|(at, label)| entry(&(at + 1).to_string(), label, self.styled))
            .collect();
        self.menu(&text, true);
        println!("\n{}", self.hint());
        let Some(at) = self.pick_entry(entries.len()) else {
            return Step::Quiet;
        };
        match entries[at].as_str() {
            TOP_UP => {
                self.title(TOP_UP);
                self.back();
                let prompt = format!("  Amount   (up to {}) > ", sol(wallet.sol));
                let Some(amount) = self.ask(&prompt, NOT_AMOUNT, |l| {
                    valid_amount(l).then(|| l.to_string())
                }) else {
                    return Step::Back;
                };
                self.act(&words(&["send", "fees", &amount]), wallet);
            }
            PLANS => return self.plans(wallet),
            label if label.starts_with("Priority fee: ") => {
                self.title("Priority fee");
                self.back();
                let price = self.ask_with(PRIORITY, |l| {
                    basalt_wire::uint64(l).map_err(|e| format!("  {e}"))
                });
                let Some(price) = price else {
                    return Step::Back;
                };
                self.priority = (price > 0).then_some(price);
                return Step::Quiet;
            }
            label if label.starts_with("Network: ") => {
                return match self.switch_network() {
                    true => Step::Quiet,
                    false => Step::Back,
                };
            }
            label if label.starts_with("RPC endpoint: ") => {
                self.title("RPC endpoint");
                return self.choose_endpoint();
            }
            CLOSE_TOKEN => {
                self.title(CLOSE_TITLE);
                let mut page = 0;
                let mut wrong = 0;
                let at = loop {
                    let (start, end) = page_range(empty.len(), page);
                    let mut text = String::new();
                    for (at, t) in empty[start..end].iter().enumerate() {
                        let number = (start + at + 1).to_string();
                        text += &entry(&number, &t.mint.to_string(), self.styled);
                    }
                    self.menu(&(text + &pager(empty.len(), page, self.styled)), true);
                    println!("\n{}", self.hint());
                    let Some(line) = self.answered(&PICK.replace('>', &key(">", self.styled)))
                    else {
                        return Step::Back;
                    };
                    match line.trim().to_lowercase().as_str() {
                        "n" if end < empty.len() => page += 1,
                        "p" if start > 0 => page -= 1,
                        _ => match pick_shown(&line, (start, end)) {
                            Some(at) => break at,
                            None if wrong == 2 => return Step::Back,
                            None => {
                                wrong += 1;
                                println!("{NOT_CHOICE}");
                            }
                        },
                    }
                };
                self.act(
                    &words(&["close-token", &empty[at].mint.to_string()]),
                    wallet,
                );
            }
            BACKUP_TITLE => {
                self.title(BACKUP_TITLE);
                match self.paths("assets") {
                    Ok((key, fees)) => {
                        self.backup(&key, &fees);
                        return Step::Back;
                    }
                    Err(fail) => self.fail(&fail),
                }
            }
            IMPORT_TITLE => {
                self.title(IMPORT_TITLE);
                match self.paths("assets") {
                    Ok((key, fees)) if std::fs::symlink_metadata(&fees).is_ok() => {
                        print!("{}", both_present(&key, &fees));
                    }
                    Ok(_) => {
                        self.back();
                        let Some(line) = self.answered(&FROM.replace('>', &key(">", self.styled)))
                        else {
                            return Step::Back;
                        };
                        self.import(&line, None);
                    }
                    Err(fail) => self.fail(&fail),
                }
            }
            _ => {
                print!("{}", crate::args::help(None));
                self.pause(CONTINUE);
                return Step::Back;
            }
        }
        Step::Done
    }

    /// Uses this wallet key for the rest of the session.
    fn select(&mut self, key: &std::path::Path) {
        self.options = with_key(&self.options, Some(key));
        self.switched = true;
    }

    /// The Wallets list; `more` adds the create and import entries and lets Enter go back.
    /// `Ok(true)` after a wallet was created or imported, `Ok(false)` after one was chosen, else the exit code.
    fn wallets(&mut self, more: bool) -> Result<bool, i32> {
        'list: loop {
            let profile = self.profile().map_err(|_| 0)?;
            let current = self.paths("assets").ok().map(|(key, _)| key);
            let list = match wallets_in(&crate::expand("~/.basalt")) {
                Ok(list) => list,
                Err(fail) => {
                    self.fail(&fail);
                    if more {
                        self.pause(CONTINUE);
                    }
                    return Err(1);
                }
            };
            self.title(WALLETS);
            let mut text = String::new();
            let mut readable = Vec::new();
            let mut sealed = Vec::new();
            let mut publics = Vec::new();
            for (at, path) in list.iter().enumerate() {
                let key = crate::commands::wallet_key(path, &profile);
                let encrypted = key
                    .as_ref()
                    .is_ok_and(|(pem, _, _)| basalt_keys::is_encrypted(pem));
                publics.push(key.as_ref().ok().map(|(_, k, _)| *k));
                let address = key.map(|(_, _, a)| a.to_string()).map_err(|f| f.text);
                readable.push(address.is_ok());
                sealed.push(encrypted);
                let here = current.as_ref().is_some_and(|c| crate::same_entry(c, path));
                text += &wallet_row(at + 1, path, &address, (encrypted, here), self.styled);
            }
            let plain: Vec<usize> = (0..list.len())
                .filter(|&at| readable[at] && !sealed[at])
                .collect();
            let locked: Vec<usize> = (0..list.len()).filter(|&at| sealed[at]).collect();
            if more {
                text += &format!(
                    "\n{}{}",
                    entry("n", "Create a new wallet", self.styled),
                    entry("i", "Import a wallet key from a backup", self.styled)
                );
                text += &entry("r", "Rename a wallet", self.styled);
                if !plain.is_empty() {
                    text += &entry("e", "Encrypt a wallet key", self.styled);
                }
                if !locked.is_empty() {
                    text += &entry("d", "Decrypt a wallet key", self.styled);
                }
            }
            if !more && !readable.contains(&true) {
                print!("{text}");
                self.pause(CLOSE);
                return Err(1);
            }
            loop {
                self.menu(&text, more);
                self.start = list
                    .iter()
                    .position(|p| current.as_ref().is_some_and(|c| crate::same_entry(c, p)))
                    .unwrap_or(0);
                if more || self.keys {
                    println!("\n{}", self.hint());
                }
                let chosen = self.ask_with(PICK, |l| match l.to_lowercase().as_str() {
                    "n" | "i" | "r" if more => Ok(l.to_lowercase()),
                    "e" if more && !plain.is_empty() => Ok("e".to_string()),
                    "d" if more && !locked.is_empty() => Ok("d".to_string()),
                    l if !more && choice(l, false) == Choice::Quit => Ok("q".to_string()),
                    _ => match pick(l, list.len()) {
                        Some(at) if readable[at] => Ok(at.to_string()),
                        Some(_) => Err(NOT_READABLE.to_string()),
                        None => Err(NOT_CHOICE.to_string()),
                    },
                });
                let Some(chosen) = chosen else {
                    if more || self.ended {
                        return Err(0);
                    }
                    continue;
                };
                if chosen == "q" {
                    return Err(0);
                }
                if chosen == "r" {
                    self.rename(&list, &publics, current.as_deref());
                    continue 'list;
                }
                if chosen == "e" || chosen == "d" {
                    let encrypt = chosen == "e";
                    self.change_key(&list, if encrypt { &plain } else { &locked }, encrypt);
                    continue 'list;
                }
                let Ok(at) = chosen.parse::<usize>() else {
                    return self.add_wallet(chosen == "n").map(|_| true).ok_or(0);
                };
                self.select(&list[at]);
                return Ok(false);
            }
        }
    }

    /// Encrypts, or decrypts when `encrypt` is false, one of these wallet keys, asking which when several can be.
    fn change_key(&mut self, list: &[std::path::PathBuf], candidates: &[usize], encrypt: bool) {
        self.title(if encrypt {
            "Encrypt a wallet key"
        } else {
            "Decrypt a wallet key"
        });
        let at = if candidates.len() == 1 {
            candidates[0]
        } else {
            let prompt = "  Wallet number > ";
            let Some(at) = self.ask(prompt, NOT_CHOICE, |l| {
                pick(l, list.len()).filter(|at| candidates.contains(at))
            }) else {
                return;
            };
            println!();
            at
        };
        let Ok(profile) = self.profile() else {
            return;
        };
        crate::indent(true);
        let result = if encrypt {
            crate::commands::encrypt(&list[at], &profile)
        } else {
            crate::commands::decrypt(&list[at], &profile)
        };
        match result {
            Err(f) if f.text == "Cancelled." => println!("Cancelled. Nothing was changed."),
            Err(f) => show_error(&f),
            Ok(_) => {}
        }
        crate::indent(false);
    }

    /// Renames one of these wallet keys, asking which when there are several; the session follows the current one.
    fn rename(
        &mut self,
        list: &[std::path::PathBuf],
        publics: &[Option<[u8; 32]>],
        current: Option<&std::path::Path>,
    ) {
        self.title("Rename a wallet");
        let at = if list.len() == 1 {
            0
        } else {
            let Some(at) = self.ask("  Wallet number > ", NOT_CHOICE, |l| pick(l, list.len()))
            else {
                return;
            };
            at
        };
        let old = &list[at];
        let folder = old.parent().unwrap_or(std::path::Path::new("."));
        let Some(name) = self.ask_with("  New name > ", |l| {
            if !valid_name(l) || device_name(l) {
                Err("  Use 1 to 24 letters, digits, - or _.".to_string())
            } else if name_taken(folder, l) {
                Err("  A wallet already has this name.".to_string())
            } else {
                Ok(l.to_string())
            }
        }) else {
            return;
        };
        let new = folder.join(format!("{name}.pem"));
        match self.move_wallet(old, &new, publics[at], current) {
            Ok(()) => println!("\n  Renamed. The key file is {}", tilde(&new)),
            Err(fail) => self.fail(&fail),
        }
    }

    /// Moves a wallet key file to `new`; the session uses `new` when the key moved is the current one.
    fn move_wallet(
        &mut self,
        old: &std::path::Path,
        new: &std::path::Path,
        shown: Option<[u8; 32]>,
        current: Option<&std::path::Path>,
    ) -> Result<(), Fail> {
        let here = current.is_some_and(|c| crate::same_entry(c, old));
        crate::commands::rename_key(old, new, shown)?;
        if here {
            self.select(new);
        }
        Ok(())
    }

    /// Asks whether a new key is encrypted and its password: `Some(None)` for no, `None` when cancelled.
    fn new_key_password(&mut self) -> Option<Option<zeroize::Zeroizing<String>>> {
        let answer = self.read(&self.prompt("Encrypt its key with a password? [Y/n] "))?;
        if !encrypts(&answer, self.escaped)? {
            return Some(None);
        }
        println!();
        crate::indent(true);
        let password = crate::password::new_password();
        crate::indent(false);
        match password {
            Ok(Some(password)) => Some(Some(password)),
            Ok(None) => None,
            Err(fail) => {
                self.fail(&fail);
                None
            }
        }
    }

    /// Creates a wallet key, or imports one when `create` is false, at the next `wallet-N.pem` and uses it; whether it is in place, `None` when no key file is given.
    fn add_wallet(&mut self, create: bool) -> Option<bool> {
        let path = next_wallet(&wallets_folder());
        let before = self.options.clone();
        self.options = with_key(&self.options, Some(&path));
        let done = if create {
            println!();
            let Some(password) = self.new_key_password() else {
                self.options = before;
                return Some(false);
            };
            let made = self.paths("new").and_then(|(key, _)| {
                crate::commands::create_key_with(&key, password.as_ref().map(|p| p.as_bytes()))?;
                let profile = self.profile()?;
                crate::commands::wallet_key(&key, &profile).map(|(_, _, a)| a)
            });
            match made {
                Ok(address) => {
                    println!(
                        "\n  {}{address}",
                        paint(&format!("{:<13}", "Wallet"), "2", self.styled)
                    );
                    println!(
                        "  {}{}{}",
                        paint(&format!("{:<13}", "Wallet key"), "2", self.styled),
                        tilde(&path),
                        if password.is_some() {
                            "   encrypted"
                        } else {
                            ""
                        }
                    );
                    println!(
                        "  Copy this file to a safe place now. Nobody can restore it for you."
                    );
                    true
                }
                Err(fail) => {
                    self.fail(&fail);
                    false
                }
            }
        } else {
            self.back();
            let Some(line) = self.answered(&"  Key file > ".replace('>', &key(">", self.styled)))
            else {
                self.options = before;
                return None;
            };
            self.import(&line, None) && std::fs::symlink_metadata(&path).is_ok()
        };
        self.options = before;
        if done {
            self.select(&path);
        }
        Some(done)
    }

    /// The Payment plans menu, shown again after a step back.
    fn plans(&mut self, wallet: &Wallet) -> Step {
        while !self.ended {
            self.title(PLANS);
            let text = [
                ("1", "Install a plan"),
                ("2", "Pay the next payment of a plan"),
                ("3", "Cancel the plan"),
            ]
            .map(|(k, label)| entry(k, label, self.styled))
            .concat();
            self.menu(&text, true);
            println!("\n{}", self.hint());
            match self.pick_entry(3) {
                None => return Step::Back,
                Some(0) => {
                    self.title("Install a plan");
                    self.back();
                    if let Some(payments) = self.payments() {
                        self.act(&plan_words(&payments), wallet);
                        return Step::Done;
                    }
                }
                Some(1) => {
                    self.title("Pay the next payment of a plan");
                    self.back();
                    let network = self.profile().map(|p| p.name).unwrap_or_default();
                    let options = self.options.clone();
                    let prompt = "  Paste the claim command > ";
                    if let Some(items) =
                        self.ask_with(prompt, |l| claim_words(l, network, &options))
                    {
                        if let Some(other) = other_wallet(&items, &wallet.address) {
                            println!("  This payment comes from another wallet: {other}.");
                        }
                        self.act_with(&items, &[], wallet);
                        return Step::Done;
                    }
                }
                Some(_) => {
                    self.act(&words(&["plan", "--cancel"]), wallet);
                    return Step::Done;
                }
            }
        }
        Step::Back
    }

    /// Asks the payments of a plan one by one; Enter after the first ends the list, Enter at an amount asks
    /// its address again; `None` goes back to the Payment plans menu.
    fn payments(&mut self) -> Option<Vec<(String, u64)>> {
        let mut out: Vec<(String, u64)> = Vec::new();
        let mut to: Option<String> = None;
        while !self.ended && out.len() < PLAN_PAYMENTS {
            match to.take() {
                None => {
                    let prompt = payment_prompt(out.len() + 1);
                    match self.ask(&prompt, NOT_ADDRESS, |l| {
                        valid_address(l).then(|| l.to_string())
                    }) {
                        Some(address) => to = Some(address),
                        None if self.escaped && !out.is_empty() => {
                            let (address, _) = out.pop()?;
                            println!("  Payment {}: {address}", out.len() + 1);
                            to = Some(address);
                        }
                        None if self.blank && !self.ended && !out.is_empty() => return Some(out),
                        None => return None,
                    }
                }
                Some(address) => {
                    if let Some(amount) = self.ask_with("  Amount    > ", lamports) {
                        out.push((address, amount));
                    }
                }
            }
        }
        (!self.ended).then_some(out)
    }

    /// Runs `import PATH` on a typed or dragged path, with `fee_for` for the fee key beside that wallet key; whether it succeeded.
    fn import(&mut self, line: &str, fee_for: Option<&std::path::Path>) -> bool {
        let path = match crate::import::clean_path(line, cfg!(windows)) {
            Ok(path) => path,
            Err(fail) => {
                self.fail(&fail);
                return false;
            }
        };
        let options = match fee_for {
            Some(key) => {
                let sources = crate::import::sources(std::slice::from_ref(&path));
                if sources.is_ok_and(|(wallet, fee)| wallet.is_some() && fee.is_none()) {
                    println!("\n{NOT_FEE}");
                    return false;
                }
                with_key(&self.options, Some(key))
            }
            None => self.options.clone(),
        };
        match command(&words(&["import", &path.display().to_string()]), &options) {
            Ok(args) => {
                println!();
                let verbose = args.flag("verbose");
                crate::indent(true);
                let result = execute(args);
                let done = result.is_ok();
                report(result, verbose);
                crate::indent(false);
                done
            }
            Err(text) => {
                crate::indent(true);
                eprint!("{text}");
                crate::indent(false);
                false
            }
        }
    }

    /// First start, choice 2: imports the keys; whether the wallet key is now in place.
    fn import_first(&mut self) -> Result<bool, Fail> {
        let Some(line) = self.read(&FROM.replace('>', &key(">", self.styled))) else {
            return Ok(false);
        };
        if line.is_empty() || !self.import(&line, None) {
            return Ok(false);
        }
        let (wallet_key, fees) = self.paths("assets")?;
        if std::fs::symlink_metadata(&wallet_key).is_err() {
            return Ok(false);
        }
        let fee_in_place = || basalt_keys::read_fee_key(&fees);
        for _ in 0..3 {
            if fee_in_place().is_ok() {
                break;
            }
            println!();
            let Some(line) = self.read(&FEE_FROM.replace('>', &key(">", self.styled))) else {
                return Ok(false);
            };
            if self.escaped {
                return Ok(false);
            }
            if line.is_empty() {
                let payer = crate::commands::fresh_fee_key()?;
                basalt_keys::save_key(&fees, basalt_keys::fee_key_json(&payer).as_bytes())?;
                break;
            }
            self.import(&line, Some(&wallet_key));
        }
        if let Err(e) = fee_in_place() {
            if std::fs::symlink_metadata(&fees).is_ok() {
                println!();
                self.fail(&Fail::from(e));
            } else {
                println!("\n{}", crate::import::missing_fee(&fees));
            }
            return Ok(false);
        }
        println!();
        self.backup(&wallet_key, &fees);
        Ok(true)
    }

    fn first_start(&mut self) -> Result<bool, Fail> {
        let (key, _) = self.paths("assets")?;
        if std::fs::symlink_metadata(&key).is_ok() {
            return Ok(true);
        }
        print!("{}", banner(&self.label(), self.styled));
        let folder = tilde(&crate::state_folder(&key));
        loop {
            print!("{}", first_text(&folder));
            self.menu(&first_choices(self.styled), false);
            if self.keys {
                println!("\n{}", self.hint());
            }
            let answer = self
                .read(&self.prompt(""))
                .unwrap_or_else(|| "q".into())
                .to_lowercase();
            match answer.as_str() {
                "" | "1" | "y" | "yes" => break,
                "q" | "n" | "no" => {
                    println!("{NOTHING}");
                    self.pause(CLOSE);
                    return Ok(false);
                }
                "2" => {
                    if self.import_first()? || std::fs::symlink_metadata(&key).is_ok() {
                        return Ok(!self.ended);
                    }
                    if self.ended {
                        return Ok(false);
                    }
                }
                _ => println!("{NOT_CHOICE}"),
            }
            println!();
        }
        println!();
        let Some(password) = self.new_key_password() else {
            self.pause(CLOSE);
            return Ok(false);
        };
        let (key, fees) = self.paths("new")?;
        if std::fs::symlink_metadata(&fees).is_err() {
            let payer = crate::commands::fresh_fee_key()?;
            basalt_keys::save_key(&fees, basalt_keys::fee_key_json(&payer).as_bytes())?;
        }
        crate::commands::create_key_with(&key, password.as_ref().map(|p| p.as_bytes()))?;
        println!("\n  {READY}\n");
        self.backup(&key, &fees);
        Ok(!self.ended)
    }

    fn first_wallet(&mut self) -> Option<Wallet> {
        loop {
            match self.first_start().and_then(|go| {
                if go {
                    self.wallet(0).map(Some)
                } else {
                    Ok(None)
                }
            }) {
                Ok(wallet) => return wallet,
                Err(fail) => {
                    self.fail(&fail);
                    println!("{RETRY}");
                    if self.read(PICK)?.to_lowercase() != "r" {
                        self.pause(CLOSE);
                        return None;
                    }
                }
            }
        }
    }
}

/// Runs the session until Quit or the end of input; returns the exit code.
static BUSY_SHOWN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The line shown once while a busy endpoint is waited for.
pub fn busy_line(level: Level) -> String {
    format!(
        "  {}",
        paint("The network is busy. Still trying…", "2", level)
    )
}

fn busy_notice() {
    if !BUSY_SHOWN.swap(true, std::sync::atomic::Ordering::Relaxed) {
        println!("{}", busy_line(styled()));
    }
}

pub fn run(options: Vec<String>) -> i32 {
    basalt_net::on_long_wait(busy_notice);
    let level = styled();
    let mut session = Session {
        options,
        styled: level,
        keys: crate::keys::wanted(level),
        rows: vec![],
        esc: false,
        ended: false,
        changed: false,
        blank: false,
        escaped: false,
        start: 0,
        used: None,
        priority: None,
        switched: false,
    };
    let keyed = session
        .options
        .iter()
        .any(|w| w == "--key" || w.starts_with("--key="))
        || crate::chosen(&[std::env::var("BASALT_KEY").ok()]).is_some();
    if !keyed {
        if let Err(fail) = crate::default_key("assets") {
            if wallets_in(&crate::expand("~/.basalt")).map_or(true, |l| l.len() < 2) {
                session.fail(&fail);
                return 1;
            }
            if let Err(fail) = session.profile() {
                session.fail(&fail);
                return 1;
            }
            if let Err(code) = session.wallets(false) {
                return code;
            }
            session.switched = false;
        }
    }
    let first = session
        .paths("assets")
        .is_ok_and(|(key, _)| std::fs::symlink_metadata(key).is_ok());
    let Some(mut wallet) = session.first_wallet() else {
        return 0;
    };
    let mut banner = first;
    let mut page = 0;
    while !session.ended {
        BUSY_SHOWN.store(false, std::sync::atomic::Ordering::Relaxed);
        let shown = screen(
            &wallet,
            &network(&wallet.profile),
            session.styled,
            std::mem::take(&mut banner),
        );
        session.menu(&format!("\n{shown}\n"), false);
        if session.keys {
            println!("{}", session.hint());
        }
        let line = session
            .read(&session.prompt(""))
            .unwrap_or_else(|| "q".into());
        match choice(&line, wallet.deposit > 0) {
            Choice::Quit => break,
            Choice::Refresh | Choice::Unknown => {}
            Choice::Next => page = wallet.page + 1,
            Choice::Previous => page = wallet.page.saturating_sub(1),
            Choice::Send => {
                if session.send(&wallet) && !std::mem::take(&mut session.changed) {
                    session.pause(CONTINUE);
                }
            }
            Choice::Receive => {
                session.receive(&wallet);
                session.pause(CONTINUE);
            }
            Choice::More => {
                if session.more(&wallet) == Step::Done && !std::mem::take(&mut session.changed) {
                    session.pause(CONTINUE);
                }
            }
            Choice::Wallets => {
                if session.wallets(true) == Ok(true) {
                    session.pause(CONTINUE);
                }
            }
            Choice::Reclaim => {
                session.act(&words(&["reclaim"]), &wallet);
                if !std::mem::take(&mut session.changed) {
                    session.pause(CONTINUE);
                }
            }
        }
        if let Some(request) = session.used.take() {
            session.catch_up(&wallet.address, request);
        }
        match session.wallet(page) {
            Ok(fresh) => {
                page = fresh.page;
                wallet = fresh;
            }
            Err(fail) => {
                session.fail(&fail);
                if std::mem::take(&mut session.switched) {
                    wallet = Wallet::unread(wallet.profile.clone());
                } else {
                    wallet.after_failure(session.profile());
                }
            }
        }
        session.switched = false;
    }
    0
}

/// Whether the answer to the encryption question is yes; `None` for Esc, which goes back.
fn encrypts(answer: &str, escaped: bool) -> Option<bool> {
    (!escaped).then(|| !matches!(answer.to_lowercase().as_str(), "n" | "no"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use basalt_base::Pubkey;

    const A: &str = "US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx";
    const M: &str = "So11111111111111111111111111111111111111112";

    fn token(mint: &str, amount: u64, decimals: u8, scaled: bool) -> TokenEntry {
        let key = |t: &str| Pubkey(basalt_wire::recipient_address(t).unwrap());
        TokenEntry {
            address: key(A),
            token_program: key(A),
            mint: key(mint),
            associated: true,
            amount,
            decimals,
            scaled,
            unread: false,
        }
    }

    fn wallet(sol: u64, tokens: Vec<TokenEntry>, deposit: u64) -> Wallet {
        Wallet {
            address: A.into(),
            sol,
            tokens,
            empty: vec![],
            over: None,
            page: 0,
            deposit,
            fee: None,
            no_fee: None,
            notice: None,
            stale: false,
            profile: basalt_net::devnet(),
            unread: false,
            encrypted: false,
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
    fn receive_shows_only_what_the_keys_in_place_give() {
        let mut shown = wallet(5, vec![], 0);
        shown.fee = Some(Fee {
            address: M.into(),
            sol: 1,
            missing: 0,
        });
        let unreadable = Fail {
            text: "No wallet key.".into(),
            detail: String::new(),
        };
        let e = receive_checked(&shown, Err(unreadable), Some(M.into())).unwrap_err();
        assert_eq!(e.text, "No wallet key.");
        let text = receive_checked(&shown, Ok(A.into()), None).unwrap();
        assert!(text.contains(A) && !text.contains(M), "{text}");
        let text = receive_checked(&shown, Ok(A.into()), Some(M.into())).unwrap();
        assert!(text.contains(A) && text.contains(M), "{text}");
    }

    #[test]
    fn switched_network_hides_addresses_until_read() {
        let mut shown = wallet(5, vec![], 0);
        shown.fee = Some(Fee {
            address: M.into(),
            sol: 1,
            missing: 0,
        });
        assert!(receive_text(&shown, true).contains("on devnet (test SOL only)"));
        shown.after_failure(Ok(basalt_net::devnet()));
        assert!(shown.stale && !shown.unread && receive_text(&shown, true).contains(A));
        shown.after_failure(Ok(basalt_net::mainnet()));
        assert!(shown.unread && shown.profile == basalt_net::mainnet());
        let text = receive_text(&shown, true)
            + &screen(&shown, &network(&shown.profile), Level::None, false);
        assert!(!text.contains(A) && !text.contains(M), "{text}");
        assert!(text.contains(UNREAD) && !text.contains("Receive"), "{text}");
        shown.after_failure(Ok(basalt_net::mainnet()));
        assert!(shown.unread);
    }

    #[test]
    fn send_with_network_from_options() {
        const R: &str = "US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx";
        let options = words(&["--network", "devnet", "--rpc", "https://rpc.example"]);
        let args = command(&send_words(None, "0.001", R), &options).unwrap();
        assert_eq!(args.text("network"), Some("devnet"));
        assert_eq!(args.text("rpc"), Some("https://rpc.example"));
        assert_eq!(args.text("recipient"), Some(R));
    }

    #[test]
    fn empty_wallet_screen() {
        let text = screen(
            &wallet(0, vec![], 0),
            "devnet · test SOL only",
            Level::None,
            false,
        );
        assert!(
            text.starts_with("  Basalt                                  devnet · test SOL only\n")
        );
        assert_eq!(text.lines().next().unwrap().chars().count(), 64);
        assert!(text.contains(&format!(
            "  Wallet    {A}\n  SOL       0\n\n  {FUND_DEVNET}\n\n  1"
        )));
        assert!(!text.contains("  r  "));
        assert!(text.ends_with("  4  More\n  5  Wallets\n  q  Quit\n"));
    }

    #[test]
    fn a_row_number_off_the_page_is_refused() {
        assert_eq!(pick_shown("11", (0, 10)), None);
        assert_eq!(pick_shown("10", (0, 10)), Some(9));
        assert_eq!(pick_shown("3", (10, 11)), None);
        assert_eq!(pick_shown("11", (10, 11)), Some(10));
    }

    #[test]
    fn a_long_amount_keeps_its_gap() {
        assert_eq!(column("1"), "1             ");
        assert_eq!(column("1234567890123"), "1234567890123  ");
        assert_eq!(column("250000000.123456768"), "250000000.123456768  ");
        let long = "1".repeat(40);
        assert_eq!(column(&long), format!("{long}  "));
        assert_eq!(column(&"2".repeat(41)), format!("{}…  ", "2".repeat(37)));
        assert_eq!(
            column(&format!("{} (unscaled)", "2".repeat(41))),
            format!("{}… (unscaled)  ", "2".repeat(37))
        );
        assert_eq!(
            column(&format!("{} base units, mint not readable", "2".repeat(41))),
            format!("{}… base units, mint not readable  ", "2".repeat(37))
        );
    }

    #[test]
    fn pages_and_prefixes() {
        assert_eq!(page_range(0, 0), (0, 0));
        assert_eq!(page_range(10, 1), (0, 10));
        assert_eq!(page_range(25, 1), (10, 20));
        assert_eq!(page_range(25, 2), (20, 25));
        assert_eq!(page_range(25, 9), (20, 25));
        let tokens: Vec<TokenEntry> = (0..25).map(|_| token(M, 1, 0, false)).collect();
        let mut w = wallet(0, tokens, 0);
        w.page = 1;
        let text = screen(&w, "local", Level::None, false);
        assert!(text.contains("  Tokens 11–20 of 25\n"));
        assert!(text.contains("  n  Next tokens\n  p  Previous tokens\n"));
        w.page = 2;
        assert!(!screen(&w, "local", Level::None, false).contains("Next tokens"));
        w.empty = vec![token(A, 0, 0, false); 4];
        assert!(screen(&w, "local", Level::None, false)
            .contains("  4 empty token accounts   More → Close an empty token account\n"));
        let list = vec![token(M, 1, 0, false), token(A, 1, 0, false)];
        assert_eq!(by_prefix(&list, "US51"), Ok(1));
        assert_eq!(by_prefix(&list, M), Ok(0));
        let twice = vec![token(M, 1, 0, false), token(M, 2, 0, false)];
        assert_eq!(
            by_prefix(&twice, "So1"),
            Err(format!(
                "  Several tokens start with So1. Type more characters:\n  {M}\n  {M}\n"
            ))
        );
        let near = "So11111111111111111111111111111111111111113";
        let pair = vec![token(M, 1, 0, false), token(near, 1, 0, false)];
        assert_eq!(short_labels(&pair), ["So11…112", "So11…113"]);
        let close = vec![
            token(M, 1, 0, false),
            token("So11111111111111111111111111111111111112112", 1, 0, false),
        ];
        assert_eq!(short_labels(&close), ["So111…1112", "So111…2112"]);
        let mut pages = vec![token(A, 1, 0, false); PAGE + 1];
        pages[0] = close[0].clone();
        pages[PAGE] = close[1].clone();
        w.tokens = pages.clone();
        w.page = 0;
        assert!(screen(&w, "local", Level::None, false).contains("So111…1112"));
        w.page = 1;
        assert!(screen(&w, "local", Level::None, false).contains("So111…2112"));
        assert!(send_list(&w, &pages, 1, Level::None).contains("So111…2112"));
        w.tokens.clear();
        w.over = Some(20_001);
        let shown = screen(&w, "local", Level::None, false);
        assert!(
            shown.contains("can list (20001+)")
                && shown.contains("Send")
                && shown.contains("Receive")
        );
        assert!(!shown.contains(UNREAD));
        assert_eq!(by_prefix(&list, "zz"), Err(NOT_CHOICE.into()));
        let usdc = "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU";
        let rows = vec![
            token(usdc, 1, 0, false),
            token(M, 1, 0, false),
            token(A, 1, 0, false),
        ];
        assert_eq!(token_choice(&rows, "4", (0, 3)), Ok(Asset::Token(2)));
        assert_eq!(token_choice(&rows, "1", (0, 3)), Ok(Asset::Sol));
        assert_eq!(token_choice(&rows, "5", (0, 3)), Err(MORE_MINT.into()));
        assert_eq!(token_choice(&rows, "4z", (0, 3)), Ok(Asset::Token(0)));
        assert_eq!(token_choice(&rows, M, (0, 3)), Ok(Asset::Token(1)));
        let core = "2Z8oHviEbrqDD5kg2sW8h8kYceqdVTnrrPL6Lk2nBfRG";
        assert_eq!(
            token_choice(&rows, &format!(" {core} "), (0, 3)),
            Ok(Asset::Core(core.into()))
        );
        assert_eq!(
            token_choice(&[], core, (0, 0)),
            Ok(Asset::Core(core.into()))
        );
        assert_eq!(token_choice(&rows, "2Z8o", (0, 3)), Err(NOT_CHOICE.into()));
        assert_eq!(choice("n", false), Choice::Next);
        assert_eq!(choice("p", false), Choice::Previous);
    }

    #[test]
    fn filled_screen_with_deposit() {
        let tokens = vec![token(M, 20_000_000, 6, false), token(A, 1, 0, false)];
        let text = screen(
            &wallet(1_250_000_000, tokens, 1_538_160),
            "local",
            Level::None,
            false,
        );
        assert!(text.starts_with(&format!("  Basalt{}local\n", " ".repeat(51))));
        assert!(text.contains("  SOL       1.25\n  Token     20            So11…112\n  Token     1             US51…LFx\n"));
        assert!(!text.contains(FUND_LOCAL) && !text.contains("Fee key"));
        assert!(text.contains("  r  Return the waiting deposit (1,538,160 lamports)\n  q  Quit\n"));
    }

    #[test]
    fn actions_stay_on_the_wallet_shown() {
        let dir = std::env::temp_dir().join(format!("basalt-bound-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (a, b, fees) = (dir.join("a.pem"), dir.join("b.pem"), dir.join("fees.json"));
        crate::commands::create_key(&a).unwrap();
        crate::commands::create_key(&b).unwrap();
        let payer = crate::commands::fresh_fee_key().unwrap();
        basalt_keys::save_key(&fees, basalt_keys::fee_key_json(&payer).as_bytes()).unwrap();
        let options = vec![
            "--local".to_string(),
            format!("--key={}", a.display()),
            format!("--fees={}", fees.display()),
        ];
        let mut session = Session {
            options,
            styled: Level::None,
            keys: false,
            rows: vec![],
            esc: false,
            ended: false,
            changed: false,
            blank: false,
            escaped: false,
            start: 0,
            used: None,
            priority: None,
            switched: false,
        };
        let (_, _, address) = crate::commands::wallet_key(&a, &basalt_net::local()).unwrap();
        let mut shown = wallet(0, vec![], 0);
        shown.address = address.to_string();
        shown.fee = Some(Fee {
            address: crate::commands::fee_pubkey(&payer).to_string(),
            sol: 0,
            missing: 0,
        });
        let (pa, pb) = (std::fs::read(&a).unwrap(), std::fs::read(&b).unwrap());
        std::fs::write(&a, &pb).unwrap();
        session.act(&send_words(None, "1", A), &shown);
        assert!(session.changed);
        std::fs::write(&a, &pa).unwrap();
        session.select(&b);
        session.act(&send_words(None, "1", A), &shown);
        assert!(session.changed);
        session.options = with_key(&session.options, Some(&a));
        let (_, _, other) = crate::commands::wallet_key(&b, &basalt_net::local()).unwrap();
        let fee = crate::commands::fee_pubkey(&payer);
        let same = crate::commands::same_as_shown;
        assert_eq!(
            same(Some(&shown.address), &other).unwrap_err().text,
            CHANGED
        );
        assert!(same(Some(&shown.address), &address).is_ok());
        assert_eq!(same(Some(A), &fee).unwrap_err().text, CHANGED);
        assert!(same(Some(&fee.to_string()), &fee).is_ok() && same(None, &fee).is_ok());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn stale_screen_and_computed_amounts() {
        let mut w = wallet(0, vec![token(M, 100, 2, true), token(A, 1, 0, false)], 0);
        w.stale = true;
        let text = screen(&w, "local", Level::None, false);
        assert!(text.contains(&format!("{RULE}\n{STALE}\n  Wallet    ")));
        assert!(text
            .contains("  Token     1 (unscaled)  So11…112\n  Token     1             US51…LFx\n"));
        assert_eq!(units(&w.tokens[0]), "1");
        assert!(one_unit(&w.tokens[1]) && !one_unit(&w.tokens[0]));
        w.stale = false;
        assert!(!screen(&w, "local", Level::None, false).contains(STALE));
    }

    #[test]
    fn styled_screen() {
        let text = screen(
            &wallet(0, vec![], 0),
            "devnet · test SOL only",
            Level::Basic,
            false,
        );
        assert!(text.starts_with("  \x1b[1mBasalt\x1b[0m"));
        assert!(text.contains("\x1b[2mWallet    \x1b[0m"));
        assert_eq!(text.matches("\x1b[").count(), 18);
        assert_eq!(entry("1", "Send", Level::None), "  1  Send\n");
        assert_eq!(
            entry("1", "Send", Level::Basic),
            "  \x1b[1m1\x1b[0m  Send\n"
        );
        assert_eq!(
            entry("q", "Quit", Level::Full),
            "  \x1b[38;5;166mq\x1b[0m  Quit\n"
        );
        assert_eq!(entry("o    ", "Open", Level::None), "  o      Open\n");
    }

    #[test]
    fn fee_block_and_hints() {
        let mut w = wallet(0, vec![], 0);
        w.fee = Some(Fee {
            address: M.into(),
            sol: 2_000_000,
            missing: 1_500_000,
        });
        let text = screen(&w, "local", Level::None, false);
        assert!(text.contains(&format!(
            "  SOL       0\n\n  Fee key   {M}\n  SOL       0.002         {FEE_USE}\n\n  {FUND_LOCAL}\n  Add at least 0.0015 SOL to the fee key before your first send.\n\n  1  Send\n"
        )));
        w.sol = 1;
        w.fee.as_mut().unwrap().missing = 0;
        let text = screen(&w, "local", Level::None, false);
        assert!(text.contains(&format!("{FEE_USE}\n\n  1  Send\n")));
    }

    #[test]
    fn wallet_list_order_rows_and_options() {
        for good in ["a", "wallet-2", "main", "Savings_1", &"x".repeat(24)] {
            assert!(valid_name(good), "{good}");
        }
        for bad in ["", "-a", "a.b", "a/b", "a\\b", "..", "é", &"x".repeat(25)] {
            assert!(!valid_name(bad), "{bad}");
        }
        let dir = std::env::temp_dir().join(format!("basalt-wallets-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("wallet-3.pem")).unwrap();
        for file in [
            "wallet-10.pem",
            "b.pem",
            "wallet-2.pem",
            "a.pem",
            "-x.pem",
            "c.txt",
            "pending-A",
            "a.b.pem",
            "d.PEM",
        ] {
            std::fs::write(dir.join(file), "").unwrap();
        }
        let names: Vec<String> = wallet_list(&dir)
            .iter()
            .map(|p| p.file_name().unwrap().to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            names,
            ["wallet-2.pem", "wallet-10.pem", "a.pem", "b.pem", "d.PEM"]
        );
        assert_eq!(next_wallet(&dir), dir.join("wallet-1.pem"));
        std::fs::write(dir.join("wallet-1.pem"), "").unwrap();
        assert_eq!(next_wallet(&dir), dir.join("wallet-4.pem"));
        assert!(wallet_list(&dir.join("none")).is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
        let w = std::path::Path::new("/h/.basalt/wallets/wallet-2.pem");
        let opts = words(&["--local", "--key", "k.pem", "--fees=f.json"]);
        assert_eq!(
            with_key(&opts, Some(w)),
            words(&[
                "--local",
                "--fees=f.json",
                "--key",
                "/h/.basalt/wallets/wallet-2.pem"
            ])
        );
        assert_eq!(
            with_key(&words(&["--key=k.pem", "--devnet"]), Some(w)),
            words(&["--devnet", "--key", "/h/.basalt/wallets/wallet-2.pem"])
        );
        assert_eq!(
            wallet_row(2, w, &Ok(A.into()), (false, true), Level::None),
            format!("  2  wallet-2   current\n     {A}\n")
        );
        assert_eq!(
            wallet_row(12, w, &Ok(A.into()), (true, true), Level::None),
            format!("  12  wallet-2   encrypted   current\n      {A}\n")
        );
        assert_eq!(
            wallet_row(2, w, &Ok(A.into()), (false, false), Level::None),
            format!("  2  wallet-2\n     {A}\n")
        );
        assert_eq!(
            wallet_row(
                1,
                w,
                &Err("Could not open k.pem.\nmore".into()),
                (false, false),
                Level::None
            ),
            "  1  wallet-2  Could not open k.pem.\n"
        );
        let rows = wallet_row(2, w, &Ok(A.into()), (true, false), Level::Basic);
        let found = crate::keys::rows_in(&rows, 0, Level::Basic);
        assert_eq!((found.len(), found[0].answer.as_str()), (1, "2"));
        let mut shown = wallet(0, vec![], 0);
        let text = screen(&shown, "devnet", Level::None, false);
        assert!(text.contains(&format!("  Wallet    {A}\n")));
        assert!(!text.contains("  Key       encrypted\n"));
        shown.encrypted = true;
        let text = screen(&shown, "devnet", Level::None, false);
        assert!(text.contains(&format!("  Wallet    {A}\n  Key       encrypted\n")));
        assert!(text.contains("  4  More\n  5  Wallets\n"));
        assert_eq!(choice("5", false), Choice::Wallets);
    }

    #[test]
    fn a_wallet_is_renamed() {
        let dir = std::env::temp_dir().join(format!("basalt-rename-{}", std::process::id()));
        std::fs::remove_dir_all(&dir).ok();
        basalt_keys::private_directory(&dir, true).unwrap();
        let (one, two) = (dir.join("wallet-1.pem"), dir.join("wallet-2.pem"));
        let k1 = Some(crate::commands::create_key(&one).unwrap());
        let k2 = Some(crate::commands::create_key(&two).unwrap());
        let pem = std::fs::read(&one).unwrap();
        let mut session = Session {
            options: with_key(&[], Some(&one)),
            styled: Level::None,
            keys: false,
            rows: vec![],
            esc: false,
            ended: false,
            changed: false,
            blank: false,
            escaped: false,
            start: 0,
            used: None,
            priority: None,
            switched: false,
        };
        assert!(valid_name("dons") && !valid_name("a b") && !valid_name(&"x".repeat(25)));
        assert!(name_taken(&dir, "WALLET-2") && !name_taken(&dir, "dons"));
        let dons = dir.join("dons.pem");
        assert!(device_name("nul") && device_name("Com1") && !device_name("com10"));
        let fail = session
            .move_wallet(&one, &dons, k2, Some(&one))
            .unwrap_err();
        assert_eq!(fail.text, crate::commands::CHANGED);
        session.move_wallet(&one, &dons, k1, Some(&one)).unwrap();
        assert_eq!(std::fs::read(&dons).unwrap(), pem);
        assert!(std::fs::symlink_metadata(&one).is_err());
        assert!(std::fs::symlink_metadata(dir.join(".wallet-1.pem.lock")).is_ok());
        assert_eq!(session.options, with_key(&[], Some(&dons)));
        let other = dir.join("other.pem");
        std::fs::write(dir.join(".other.pem.pending"), b"").unwrap();
        let fail = session.move_wallet(&two, &other, k2, None).unwrap_err();
        assert!(fail.text.starts_with(basalt_keys::INTERRUPTED));
        std::fs::remove_file(dir.join(".other.pem.pending")).unwrap();
        session.move_wallet(&two, &other, k2, Some(&dons)).unwrap();
        assert_eq!(session.options, with_key(&[], Some(&dons)));
        std::fs::write(dir.join(".dons.pem.pending"), b"").unwrap();
        let fail = session
            .move_wallet(&dons, &dir.join("kept.pem"), k1, Some(&dons))
            .unwrap_err();
        assert!(fail.text.starts_with(basalt_keys::INTERRUPTED));
        assert!(std::fs::symlink_metadata(&dons).is_ok());
        assert!(std::fs::symlink_metadata(dir.join("kept.pem")).is_err());
        assert!(basalt_keys::move_key(&other, &dons).is_err());
        assert!(std::fs::symlink_metadata(&other).is_ok());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_dot_file_is_never_a_wallet() {
        let folder = std::env::temp_dir().join(format!("basalt-dots-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        for name in ["wallet-1.pem", ".wallet-1.pem.pending", ".hidden.pem"] {
            std::fs::write(folder.join(name), b"").unwrap();
        }
        assert_eq!(wallet_list(&folder), vec![folder.join("wallet-1.pem")]);
        std::fs::remove_dir_all(&folder).ok();
    }

    #[test]
    fn keys_and_more() {
        assert_eq!(
            keys_block("~/.basalt/key.pem", "~/.basalt/fees.json", Level::None),
            format!("  Wallet key   ~/.basalt/key.pem     needed to spend\n  Fee key      ~/.basalt/fees.json   pays network fees and returns an interrupted deposit\n  {SAFE}\n")
        );
        #[cfg(unix)]
        {
            let home = std::path::PathBuf::from(std::env::var_os("HOME").unwrap());
            assert_eq!(tilde(&home.join(".basalt/key.pem")), "~/.basalt/key.pem");
            assert_eq!(tilde(std::path::Path::new("/k.pem")), "/k.pem");
        }
        let long = keys_block(
            "/Users/someone/.basalt/key.pem",
            "/Users/someone/.basalt/fees.json",
            Level::None,
        );
        assert!(long.starts_with("  Wallet key   /Users/someone/.basalt/key.pem\n               needed to spend\n  Fee key      /Users/someone/.basalt/fees.json\n               pays network"));
        let none = "Priority fee: none";
        #[cfg(unix)]
        {
            let home = std::path::PathBuf::from(std::env::var_os("HOME").unwrap());
            let (k, f) = (
                home.join(".basalt/wallets/wallet-1.pem"),
                home.join(".basalt/fees.json"),
            );
            assert_eq!(both_present(&k, &f), "  Both keys are in place: ~/.basalt/wallets/wallet-1.pem and ~/.basalt/fees.json.\n  A file is never replaced: move the current ones out of ~/.basalt first.\n");
        }
        assert_eq!(
            more_entries(false, true, None, None),
            vec![CLOSE_TOKEN, PLANS, BACKUP_TITLE, IMPORT_TITLE, none, HELP]
        );
        assert_eq!(
            more_entries(false, false, None, Some(5)),
            vec![PLANS, BACKUP_TITLE, IMPORT_TITLE, "Priority fee: 5", HELP]
        );
        assert_eq!(
            more_entries(true, true, None, None),
            vec![
                TOP_UP,
                CLOSE_TOKEN,
                PLANS,
                BACKUP_TITLE,
                IMPORT_TITLE,
                none,
                HELP
            ]
        );
        let custom = basalt_net::mainnet()
            .with_endpoint("https://rpc.example.com/?api-key=k")
            .unwrap();
        assert_eq!(
            more_entries(false, false, Some(&custom), None),
            vec![
                PLANS,
                "Network: mainnet",
                "RPC endpoint: rpc.example.com",
                BACKUP_TITLE,
                IMPORT_TITLE,
                "Priority fee: none",
                HELP
            ]
        );
        assert_eq!(network(&custom), "mainnet · rpc.example.com");
        assert_eq!(network(&basalt_net::devnet()), "devnet · test SOL only");
        let text = screen(&wallet(0, vec![], 0), "mainnet", Level::None, false);
        assert!(
            text.contains(FUND_LOCAL)
                && text.starts_with(&format!("  Basalt{}mainnet\n", " ".repeat(49)))
        );
        let mut absent = wallet(0, vec![], 0);
        absent.notice = Some(basalt_net::MAINNET_ABSENT.into());
        assert!(screen(&absent, "mainnet", Level::None, false).contains(basalt_net::MAINNET_ABSENT));
    }

    #[test]
    fn a_used_request_is_read_from_its_refusal() {
        assert_eq!(
            used_request("Request 8 of this wallet was used by an earlier attempt or another transaction. Check the balances before sending again."),
            Some(8)
        );
        assert_eq!(
            used_request("The earlier send of this wallet went through (request 7). Check the balances before sending again."),
            Some(7)
        );
        assert_eq!(used_request("Request 7 of this wallet was used while this send was in flight: it most likely completed."), Some(7));
        assert_eq!(used_request("Cancelled."), None);
        assert_eq!(encrypts("", false), Some(true));
        assert_eq!(encrypts("N", false), Some(false));
        assert_eq!(encrypts("", true), None);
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
        let usdc = token(M, 20_000_000, 6, false);
        assert_eq!(
            built(send_words(Some(&usdc), "3", A)),
            parsed(&["send", "3", M, A, "--local", "--key", "k.pem"])
        );
        let nft = token(M, 1, 0, false);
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
        let core = "2Z8oHviEbrqDD5kg2sW8h8kYceqdVTnrrPL6Lk2nBfRG";
        let asset = built(asset_words(core, A));
        assert!(asset.flag("guided") && asset.text("amount").is_none());
        assert_eq!(asset.text("recipient"), Some(A));
        assert!(asset.bytes("asset").is_some() && asset.bytes("collection").is_none());
        let fees = built(words(&["send", "fees", "0.01"]));
        assert!(fees.flag("guided") && fees.text("recipient") == Some("fees"));
        assert_eq!(fees.text("amount"), Some("0.01"));
        assert!(!built(send_words(None, "0.5", A)).flag("yes"));
    }

    #[test]
    fn banner_levels() {
        let text = banner("devnet · test SOL only", Level::None);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            lines[..6],
            [
                "       ▄▄▄▄▄▄▄▄▄▄",
                "     ▄▒▒▒▒░░░▓▓▓▓▓▓▓▄",
                "     ▒▒▒▒ ▒▓░░░▓██▓▓██▄      B A S A L T",
                "    ▒▒▒▓▒▓▓▓▓█░░░██████      post-quantum wallet",
                "   ▓▒▒▓ ▓▓ ▓██▓▓░░░███▀",
                "   ▀▓▓▓▓▓█████████▀▀▀                     devnet · test SOL only",
            ]
        );
        assert_eq!(
            lines[5].chars().count(),
            header("devnet · test SOL only", Level::None)
                .lines()
                .next()
                .unwrap()
                .chars()
                .count()
        );
        for (plain, coloured, paints) in STONE {
            assert_eq!(plain.chars().count(), coloured.chars().count());
            assert_eq!(plain.chars().count(), paints.chars().count());
        }
        let basic = banner("local", Level::Basic);
        assert!(basic.starts_with("       \x1b[2m▄▄▄▄▄▄▄▄▄▄\x1b[0m\n"));
        assert!(basic.contains("\x1b[1mB A S A L T\x1b[0m"));
        let full = banner("local", Level::Full);
        assert!(full.contains("\x1b[38;5;166m▒▒▒\x1b[0m"));
        assert!(full.contains("\x1b[38;5;208m▒▒▒\x1b[0m"));
        assert!(full.contains("\x1b[38;5;236m▒\x1b[0m"));
        assert!(full.contains("\x1b[2mpost-quantum wallet\x1b[0m"));
        assert!(full.ends_with(&format!("  {RULE}\n")));
        assert_eq!(level(false, true), Level::None);
        assert_eq!(level(true, false), Level::Basic);
        assert_eq!(level(true, true), Level::Full);
    }

    #[test]
    fn opener_per_system() {
        let dir = std::path::Path::new("/a b/.basalt");
        let arg = || std::ffi::OsString::from("/a b/.basalt");
        assert_eq!(
            opener("macos", dir, None),
            Some(("open".into(), vec!["--".into(), arg()]))
        );
        let root = if cfg!(windows) {
            "C:\\Windows"
        } else {
            "/Windows"
        };
        assert_eq!(
            opener("windows", dir, Some(root.into())),
            Some((std::path::Path::new(root).join("explorer.exe"), vec![arg()]))
        );
        assert_eq!(opener("windows", dir, Some("Windows".into())), None);
        assert_eq!(opener("windows", dir, None), None);
        assert_eq!(
            opener("linux", dir, None),
            Some(("xdg-open".into(), vec![arg()]))
        );
    }

    #[test]
    fn first_start_and_send_list() {
        let text = first_text("~/.basalt");
        assert_eq!(text, "  No wallet on this computer yet.\n  Basalt creates a wallet key and a fee key in ~/.basalt.\n  Nothing is sent to the network.\n");
        assert_eq!(first_choices(Level::None), "\n  1  Create a new wallet\n  2  Import a wallet from a backup\n\n  Enter  Create a new wallet\n  q      Quit\n");
        assert!(text.lines().all(|l| l.chars().count() <= 78));
        let w = wallet(1_945_125, vec![token(M, 1, 0, false)], 0);
        assert_eq!(
            send_list(&w, &w.tokens, 0, Level::None),
            "  1  SOL       0.001945125\n  2  Token     1             So11…112\n"
        );
    }

    #[test]
    fn network_screen() {
        assert_eq!(
            network_text("mainnet", Level::None),
            "  1  Mainnet     current\n  2  Devnet      test SOL only\n"
        );
        assert_eq!(
            network_text("devnet", Level::None),
            "  1  Mainnet     \n  2  Devnet      current · test SOL only\n"
        );
        assert!(network_text("mainnet", Level::Basic).contains("\x1b[2mcurrent\x1b[0m"));
        assert_eq!(network_choice("2", "mainnet"), Some("devnet"));
        assert_eq!(network_choice(" 1 ", "devnet"), Some("mainnet"));
        for (line, current) in [
            ("1", "mainnet"),
            ("2", "devnet"),
            ("", "mainnet"),
            ("3", "devnet"),
        ] {
            assert_eq!(network_choice(line, current), None);
        }
    }

    #[test]
    fn review_rows_follow_the_cost() {
        use serde_json::json;
        let map = |v: serde_json::Value| v.as_object().unwrap().clone();
        let own = vec![
            ("Send", format!("10 of token {M}")),
            ("To", A.to_string()),
            ("Receives", "9.9 (the token charges 0.1)".to_string()),
            (
                "Account",
                "0.0015748 SOL for the recipient's new token account".to_string(),
            ),
        ];
        let cost = map(
            json!({"fees": 15000, "receipt_refund": 1122680, "receipt_top_up": 1122680,
            "fee_balance": 4500000}),
        );
        let rows = crate::commands::review_rows(&own, &cost, "");
        let labels: Vec<&str> = rows.iter().map(|r| r.0).collect();
        assert_eq!(
            labels,
            ["Send", "To", "Receives", "Fees", "Deposit", "Account", "Paid by"]
        );
        let text = crate::commands::review_text("mainnet", &rows, Level::None);
        assert_eq!(
            text,
            format!("Review{}mainnet\n\nSend       10 of token {M}\nTo         {A}\nReceives   9.9 (the token charges 0.1)\nFees       0.000015 SOL\nDeposit    0.00112268 SOL, returned when the send is finished\nAccount    0.0015748 SOL for the recipient's new token account\nPaid by    the fee key, which holds 0.0045 SOL\n", " ".repeat(49))
        );
        let cost = map(
            json!({"fees": 15000, "retry_fees": 10000, "priority_max": 2000,
            "receipt_refund": 1000, "receipt_top_up": 400, "vault_rent": 900, "vault_top_up": 900,
            "fee_balance": 1, "fee_address": "F"}),
        );
        let rows = crate::commands::review_rows(&own[..2], &cost, "");
        let text = crate::commands::review_text("devnet · test SOL only", &rows, Level::None);
        assert!(
            text.contains("Fees       0.000015 SOL, up to 0.00001 more if a step is sent again\n"),
            "{text}"
        );
        assert!(text.contains("Priority   up to 0.000002 SOL"));
        assert!(
            text.contains("Paid by    the fee key F, which holds"),
            "{text}"
        );
        assert!(text.contains("Deposit    0.000001 SOL, returned when the send is finished; 0.0000004 SOL of\n           it from the fee key now\n"), "{text}");
        assert!(text.contains("Wallet     0.0000009 SOL stays in the wallet, opened by this send;"));
        assert!(!text.contains("Receives") && !text.contains("lamports"));
        assert!(text.lines().all(|l| l.chars().count() <= 78), "{text}");
    }

    #[test]
    fn fee_key_entry_follows_the_fee_key() {
        assert!(!more_entries(false, false, None, None).contains(&TOP_UP.to_string()));
        assert_eq!(more_entries(true, false, None, None)[0], TOP_UP);
    }

    #[test]
    fn plan_words_from_typed_payments() {
        assert_eq!(payment_prompt(1), "  Pay 1 to  > ");
        assert_eq!(payment_prompt(2), "  Pay 2 to  (Enter to finish) > ");
        assert_eq!(lamports("0.001"), Ok(1_000_000));
        assert_eq!(lamports("2"), Ok(2_000_000_000));
        assert_eq!(
            lamports("0.0000000011"),
            Err("  SOL has at most 9 decimal places.".into())
        );
        assert_eq!(lamports("0"), Err(NOT_AMOUNT.into()));
        assert_eq!(lamports("abc"), Err(NOT_AMOUNT.into()));
        let typed = vec![(A.to_string(), 1_000_000), (M.to_string(), 2_500_000)];
        let items = plan_words(&typed);
        assert_eq!(
            items,
            words(&[
                "plan",
                "--pay",
                &format!("{A}:1000000"),
                "--pay",
                &format!("{M}:2500000")
            ])
        );
        let args = command(&items, &words(&["--local"])).unwrap();
        assert_eq!(args.payments().len(), 2);
        assert!(!args.flag("guided"));
        assert!(command(&words(&["plan", "--cancel"]), &[])
            .unwrap()
            .flag("cancel"));
    }

    #[test]
    fn pasted_claim_lines() {
        let next = "8970cf18d92aff7fc3e55cc14c0aa5b9874da3bc263437e3830541ff9247baf9";
        let tail = format!("{A} 1000000 --request 4 --next {next} --wallet {M}");
        let opts = words(&["--network", "devnet", "--rpc", "https://rpc.example"]);
        let want = |extra: &[&str]| {
            let mut w = words(&["claim"]);
            w.extend(words(extra));
            w.extend(shell_words(&tail).unwrap());
            w
        };
        let line = format!("basalt --network devnet claim {tail}");
        let mut expected = want(&[]);
        expected.extend(opts.clone());
        assert_eq!(claim_words(&line, "devnet", &opts), Ok(expected.clone()));
        assert_eq!(
            claim_words(
                &format!("./basalt --network devnet claim {tail}"),
                "devnet",
                &opts
            ),
            Ok(expected)
        );
        let fees = format!("basalt --network devnet claim --fees '/a b/fees.json' {tail}");
        let mut expected = want(&[]);
        expected.extend(opts.clone());
        assert_eq!(claim_words(&fees, "devnet", &opts), Ok(expected));
        let mine = words(&["--fees", "mine.json"]);
        let got = claim_words(&fees, "devnet", &mine).unwrap();
        assert!(
            got.contains(&"mine.json".to_string()) && !got.contains(&"/a b/fees.json".to_string())
        );
        let pushed = format!("basalt claim --yes --priority-fee 9 --rpc=https://x.example {tail}");
        let mut expected = want(&[]);
        expected.extend(opts.clone());
        assert_eq!(claim_words(&pushed, "devnet", &opts), Ok(expected));
        assert_eq!(
            claim_words(&format!("basalt claim --other {tail}"), "devnet", &opts),
            Err(NOT_CLAIM.into())
        );
        let local = format!("basalt --local claim {tail}");
        assert_eq!(
            claim_words(&local, "devnet", &opts),
            Err("  This claim is for local and the wallet screen is on devnet.".into())
        );
        assert_eq!(
            claim_words(
                &format!("basalt --network mainnet claim {tail}"),
                "devnet",
                &opts
            ),
            Err("  This claim is for mainnet and the wallet screen is on devnet.".into())
        );
        assert_eq!(
            claim_words(
                &format!("basalt --network 'x\u{1b}[2J' claim {tail}"),
                "devnet",
                &opts
            ),
            Err("  This claim is for x?[2J and the wallet screen is on devnet.".into())
        );
        let items = claim_words(&format!("basalt claim {tail}"), "devnet", &opts).unwrap();
        assert_eq!(other_wallet(&items, M), None);
        assert_eq!(other_wallet(&items, A), Some(M.to_string()));
        let long = format!("basalt --network devnet claim {tail} {}", "a".repeat(4096));
        assert_eq!(claim_words(&long, "devnet", &opts), Err(NOT_CLAIM.into()));
        let parsed = command(
            &claim_words(&local, "local", &words(&["--local"])).unwrap(),
            &[],
        )
        .unwrap();
        assert_eq!(parsed.number("request"), Some(4));
        assert_eq!(parsed.text("recipient"), None);
        assert!(parsed.bytes("recipient").is_some() && parsed.flag("local"));
        for bad in [
            format!("basalt send {tail}"),
            format!("basalt-x claim {tail}"),
            format!("claim {tail}"),
            "basalt --network devnet claim 'open".to_string(),
            String::new(),
        ] {
            assert_eq!(
                claim_words(&bad, "devnet", &opts),
                Err(NOT_CLAIM.into()),
                "{bad}"
            );
        }
        assert_eq!(
            shell_words(r#"a "b c" d\ e 'f"g'"#),
            Some(words(&["a", "b c", "d e", "f\"g"]))
        );
    }

    #[test]
    fn priority_carried_into_sends_plans_and_claims() {
        for verb in ["send", "plan", "claim"] {
            let got = with_priority(&words(&[verb, "x"]), Some(7));
            assert_eq!(got, words(&[verb, "x", "--priority-fee", "7"]));
            assert_eq!(
                with_priority(&words(&[verb, "x"]), None),
                words(&[verb, "x"])
            );
        }
        assert_eq!(
            with_priority(&words(&["reclaim"]), Some(7)),
            words(&["reclaim"])
        );
        assert_eq!(
            with_priority(&words(&["close-token", M]), Some(7)),
            words(&["close-token", M])
        );
        let given = words(&["claim", "--priority-fee", "1"]);
        assert_eq!(with_priority(&given, Some(7)), given);
        let args = command(
            &with_priority(&send_words(None, "0.5", A), Some(9)),
            &words(&["--local"]),
        )
        .unwrap();
        assert_eq!(args.number("priority_fee"), Some(9));
        assert_eq!(priority_label(None), "Priority fee: none");
        assert_eq!(priority_label(Some(250)), "Priority fee: 250");
    }
}
