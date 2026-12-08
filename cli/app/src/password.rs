//! Passwords of encrypted wallet keys: hidden entry, the rule for a new one, its strength and six generated words.

use crate::session::terminal_input;
use crate::{refuse, Fail};
use basalt_base::Error;
use std::io::{IsTerminal, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use zeroize::Zeroizing;

/// The refusal when a password cannot be asked.
pub const NO_TERMINAL: &str =
    "This wallet key is encrypted. Use a terminal, or pass --password-stdin.";
/// The message when the two entries of a new password differ.
pub const DIFFER: &str = "The two entries differ.";
/// The two hint lines over a new-password field.
pub const HINT: &str = "8 characters or more, with a capital, a digit and a symbol.\nOr type g to get six random words. Nothing shows as you type.";
/// The refusal when the typing of a password cannot be hidden.
pub const SHOWN: &str =
    "Could not hide your typing. Use another terminal, or pass --password-stdin.";
/// The longest password, in UTF-8 bytes.
pub const LONGEST: usize = 1024;

static STDIN: AtomicBool = AtomicBool::new(false);

/// Takes passwords from the first line of standard input (`--password-stdin`).
pub fn from_stdin(on: bool) {
    STDIN.store(on, Ordering::Relaxed);
}

/// Whether `--password-stdin` was given.
pub fn stdin_given() -> bool {
    STDIN.load(Ordering::Relaxed)
}

/// Refuses when no password can be read: no `--password-stdin` and no terminal.
pub fn askable() -> Result<(), Fail> {
    if stdin_given() {
        if std::io::stdin().is_terminal() {
            return refuse("--password-stdin reads a password from a pipe, not a terminal.");
        }
        return Ok(());
    }
    if terminal_input() {
        Ok(())
    } else {
        refuse(NO_TERMINAL)
    }
}

/// What a hidden field read.
#[cfg_attr(not(unix), allow(dead_code))]
pub enum Entry {
    Text(Zeroizing<String>),
    Cancel,
    End,
    Shown,
    Long,
}

fn stdin_line() -> Option<Zeroizing<String>> {
    let line = Zeroizing::new(crate::answer()?);
    let text = line.strip_suffix('\n').unwrap_or(&line);
    Some(Zeroizing::new(
        text.strip_suffix('\r').unwrap_or(text).to_string(),
    ))
}

/// The password line of `--password-stdin`, refused when it is not UTF-8, holds a control character or is too long.
fn stdin_password() -> Result<Zeroizing<String>, Fail> {
    let line = stdin_line().unwrap_or_default();
    if line.len() > LONGEST || line.chars().any(|c| c.is_control() || c == '\u{FFFD}') {
        return refuse("This password cannot be used.");
    }
    Ok(line)
}

/// Reads one hidden field after `prompt`; `meter` shows the `Strength` line under it.
pub fn hidden(prompt: &str, meter: bool) -> Entry {
    let meter = meter && std::io::stdout().is_terminal();
    let keyed = cfg!(unix) && std::io::stdin().is_terminal();
    if keyed && meter {
        print!("\n");
        raw_write("\x1b[1A");
    }
    #[cfg(unix)]
    if keyed {
        if let Some(entry) = keyed_entry(prompt, meter) {
            print!("{}", if meter { "\n\n" } else { "\n" });
            return entry;
        }
        return Entry::Shown;
    }
    #[cfg(windows)]
    let echo_off = std::io::stdin().is_terminal() && console::echo(false);
    #[cfg(windows)]
    if std::io::stdin().is_terminal() && !echo_off {
        return Entry::Shown;
    }
    #[cfg(windows)]
    if echo_off {
        console::flush();
    }
    print!("{prompt}");
    std::io::stdout().flush().ok();
    let line = stdin_line();
    #[cfg(windows)]
    if echo_off {
        console::flush();
        console::echo(true);
        print!("\n");
    }
    crate::line_read();
    let Some(line) = line else {
        return Entry::End;
    };
    if meter && !line.is_empty() && line.as_str() != "g" {
        println!("{}", strength_line(&line, crate::session::styled()));
    }
    Entry::Text(line)
}

fn raw_write(text: &str) {
    let mut out = std::io::stdout();
    out.write_all(text.as_bytes()).ok();
    out.flush().ok();
}

#[cfg(unix)]
fn keyed_entry(prompt: &str, meter: bool) -> Option<Entry> {
    crate::keys::raw(|| {
        // SAFETY: tcflush on standard input has no memory preconditions.
        unsafe { libc::tcflush(0, libc::TCIFLUSH) };
        print!("{prompt}");
        std::io::stdout().flush().ok();
        let entry = typed_entry(meter);
        // SAFETY: as above.
        unsafe { libc::tcflush(0, libc::TCIFLUSH) };
        entry
    })
}

#[cfg(unix)]
fn typed_entry(meter: bool) -> Entry {
    use crate::keys::byte;
    {
        let mut typed = Zeroizing::new(String::with_capacity(LONGEST));
        let mut utf8 = Zeroizing::new(Vec::with_capacity(4));
        let mut over = false;
        loop {
            let Some(Some(b)) = byte(-1) else {
                return Entry::End;
            };
            match b {
                b'\r' | b'\n' => return entered(typed, over),
                0x1b => match byte(80) {
                    Some(Some(b'[' | b'O')) => loop {
                        match byte(80) {
                            Some(Some(0x40..=0x7e)) | Some(None) => break,
                            None => return Entry::End,
                            _ => {}
                        }
                    },
                    Some(None) => return Entry::Cancel,
                    None => return Entry::End,
                    _ => {}
                },
                0x04 if typed.is_empty() => return Entry::End,
                0x7f | 0x08 => {
                    utf8.clear();
                    typed.pop();
                    over &= !typed.is_empty();
                }
                0x15 => {
                    over = false;
                    typed.clear();
                    utf8.clear();
                }
                0..=0x1f => {}
                _ => {
                    utf8.push(b);
                    match std::str::from_utf8(&utf8) {
                        Ok(c) => {
                            if typed.len() + c.len() <= LONGEST {
                                typed.push_str(c);
                            } else {
                                over = true;
                            }
                            utf8.clear();
                        }
                        Err(e) if e.error_len().is_some() => utf8.clear(),
                        Err(_) => {}
                    }
                }
            }
            if meter {
                let line = if over || typed.is_empty() || typed.as_str() == "g" {
                    String::new()
                } else {
                    strength_line(&typed, crate::session::styled())
                };
                raw_write(&format!(
                    "\x1b7\x1b[1B\r{}{line}\x1b[K\x1b8",
                    crate::margin()
                ));
            }
        }
    }
}

/// The entry at Enter: refused as too long when typing went past the longest password.
#[cfg_attr(not(unix), allow(dead_code))]
fn entered(typed: Zeroizing<String>, over: bool) -> Entry {
    if over {
        Entry::Long
    } else {
        Entry::Text(typed)
    }
}

#[cfg(windows)]
mod console {
    use std::sync::atomic::{AtomicU32, Ordering};

    type Handle = *mut std::ffi::c_void;
    const STD_INPUT_HANDLE: u32 = -10i32 as u32;
    const ENABLE_ECHO_INPUT: u32 = 0x4;
    extern "system" {
        fn GetStdHandle(which: u32) -> Handle;
        fn GetConsoleMode(handle: Handle, mode: *mut u32) -> i32;
        fn SetConsoleMode(handle: Handle, mode: u32) -> i32;
        fn SetConsoleCtrlHandler(handler: Option<extern "system" fn(u32) -> i32>, add: i32) -> i32;
        fn FlushConsoleInputBuffer(handle: Handle) -> i32;
        fn GetConsoleScreenBufferInfo(handle: Handle, info: *mut [i16; 11]) -> i32;
    }

    /// Drops what is waiting in the console input.
    pub fn flush() {
        // SAFETY: a standard handle and no buffers.
        unsafe { FlushConsoleInputBuffer(GetStdHandle(STD_INPUT_HANDLE)) };
    }

    /// The width of the console window in columns.
    pub fn width() -> Option<usize> {
        const STD_OUTPUT_HANDLE: u32 = -11i32 as u32;
        let mut info = [0i16; 11];
        // SAFETY: a standard handle and a local buffer of the structure's 22 bytes.
        let read =
            unsafe { GetConsoleScreenBufferInfo(GetStdHandle(STD_OUTPUT_HANDLE), &mut info) };
        let columns = (info[7] as i32 - info[5] as i32 + 1) as usize;
        (read != 0 && columns > 0).then_some(columns)
    }

    static SAVED: AtomicU32 = AtomicU32::new(0);

    extern "system" fn restore(_: u32) -> i32 {
        // SAFETY: a standard handle and a mode read before this handler was added.
        unsafe { SetConsoleMode(GetStdHandle(STD_INPUT_HANDLE), SAVED.load(Ordering::SeqCst)) };
        0
    }

    /// Turns the console echo off, or back on; false when the console mode cannot be read or set.
    pub fn echo(on: bool) -> bool {
        // SAFETY: a standard handle, a local mode and a handler that lives for the whole program.
        unsafe {
            let handle = GetStdHandle(STD_INPUT_HANDLE);
            if on {
                let done = SetConsoleMode(handle, SAVED.load(Ordering::SeqCst)) != 0;
                SetConsoleCtrlHandler(Some(restore), 0);
                return done;
            }
            let mut mode = 0u32;
            if GetConsoleMode(handle, &mut mode) == 0 {
                return false;
            }
            SAVED.store(mode, Ordering::SeqCst);
            SetConsoleCtrlHandler(Some(restore), 1);
            if SetConsoleMode(handle, mode & !ENABLE_ECHO_INPUT) == 0 {
                SetConsoleCtrlHandler(Some(restore), 0);
                return false;
            }
            true
        }
    }
}

const EXTRA: &str = "password passwort qwerty azerty basalt solana wallet crypto bitcoin admin welcome letmein dragon monkey master login iloveyou sunshine princess football baseball superman batman trustno";
const WORDS: &str = include_str!("words.txt");
const ROWS: [&str; 9] = [
    "0123456789",
    "abcdefghijklmnopqrstuvwxyz",
    "qwertyuiop",
    "asdfghjkl",
    "zxcvbnm",
    "azertyuiop",
    "qsdfghjklm",
    "wxcvbn",
    "!@#$%^&*()",
];

fn known() -> &'static (std::collections::HashSet<&'static str>, usize) {
    static SET: std::sync::OnceLock<(std::collections::HashSet<&'static str>, usize)> =
        std::sync::OnceLock::new();
    SET.get_or_init(|| {
        let set: std::collections::HashSet<&'static str> = WORDS
            .lines()
            .chain(EXTRA.split(' '))
            .filter(|w| w.chars().count() >= 4)
            .collect();
        let longest = set.iter().map(|w| w.len()).max().unwrap_or(0);
        (set, longest)
    })
}

fn substituted(c: char) -> Option<char> {
    Some(match c {
        '0' => 'o',
        '1' => 'l',
        '3' => 'e',
        '4' => 'a',
        '5' => 's',
        '7' => 't',
        '@' => 'a',
        '$' => 's',
        '!' => 'i',
        _ => return None,
    })
}

fn sequence(chars: &[char], at: usize) -> usize {
    let lower = |i: usize| chars[i].to_ascii_lowercase();
    let mut best = 0;
    for row in ROWS {
        let place = |c: char| row.find(c);
        for step in [1isize, -1] {
            let mut len = 1;
            while at + len < chars.len() {
                match (place(lower(at + len - 1)), place(lower(at + len))) {
                    (Some(a), Some(b)) if b as isize - a as isize == step => len += 1,
                    _ => break,
                }
            }
            best = best.max(len);
        }
    }
    best
}

/// The strength estimate of a password in bits, and the reason shown when it is weak.
pub fn estimate(password: &str) -> (f64, &'static str) {
    let chars: Vec<char> = password.chars().collect();
    let pool: u32 = [
        chars.iter().any(char::is_ascii_lowercase) as u32 * 26,
        chars.iter().any(char::is_ascii_uppercase) as u32 * 26,
        chars.iter().any(char::is_ascii_digit) as u32 * 10,
        chars.iter().any(|c| !c.is_ascii_alphanumeric()) as u32 * 33,
    ]
    .iter()
    .sum();
    let per = (pool.max(1) as f64).log2();
    let t: Vec<char> = chars
        .iter()
        .map(|&c| substituted(c).unwrap_or_else(|| c.to_lowercase().next().unwrap_or(c)))
        .collect();
    if let Some(unit) = (1..=8.min(chars.len() / 2))
        .find(|&n| chars.iter().enumerate().all(|(i, c)| *c == chars[i % n]))
    {
        let bits = estimate(&chars[..unit].iter().collect::<String>()).0;
        return (
            bits + (chars.len() / unit) as f64,
            "dates and sequences are guessed first",
        );
    }
    let (known, longest) = known();
    let longest = *longest;
    let (mut bits, mut word, mut pattern) = (0.0, false, false);
    let mut at = 0;
    while at < chars.len() {
        let found = (4..=longest.min(chars.len() - at))
            .rev()
            .find(|&n| known.contains(t[at..at + n].iter().collect::<String>().as_str()));
        if let Some(n) = found {
            let part = &chars[at..at + n];
            bits += 13.0
                + part.iter().any(char::is_ascii_uppercase) as u8 as f64
                + part.iter().any(|&c| substituted(c).is_some()) as u8 as f64;
            word = true;
            at += n;
            continue;
        }
        if chars.len() - at >= 4 {
            let year: String = chars[at..at + 4].iter().collect();
            if year.chars().all(|c| c.is_ascii_digit())
                && (1900..=2099).contains(&year.parse::<u32>().unwrap_or(0))
            {
                bits += 8.0;
                pattern = true;
                at += 4;
                continue;
            }
        }
        let run = sequence(&chars, at);
        if run >= 3 {
            bits += 5.0 + (run - 3) as f64;
            pattern = true;
            at += run;
            continue;
        }
        let same = chars[at..].iter().take_while(|&&c| c == chars[at]).count();
        if same >= 3 {
            bits += per + 1.0;
            pattern = true;
            at += same;
            continue;
        }
        let letters = t[at..].iter().take_while(|c| c.is_alphabetic()).count();
        if letters >= 4 && chars[at..at + letters].iter().any(|c| c.is_alphabetic()) {
            let part = &chars[at..at + letters];
            bits += 18.0
                + part.iter().any(char::is_ascii_uppercase) as u8 as f64
                + part.iter().any(|&c| substituted(c).is_some()) as u8 as f64;
            word = true;
            at += letters;
            continue;
        }
        bits += per;
        at += 1;
    }
    let reason = if word {
        "common words are guessed first"
    } else if pattern {
        "dates and sequences are guessed first"
    } else {
        "add characters"
    };
    (bits, reason)
}

fn level(bits: f64) -> &'static str {
    if bits < 40.0 {
        "weak"
    } else if bits < 60.0 {
        "good"
    } else {
        "strong"
    }
}

/// The `Strength` line of a new password at the given styling level.
pub fn strength_line(password: &str, styled: crate::session::Level) -> String {
    let bits = estimate(password).0;
    let filled = ((bits / 6.0) as usize).clamp(1, 10);
    let cells = "█".repeat(filled);
    format!(
        "Strength   {}{}  {}",
        if bits < 40.0 {
            crate::session::key(&cells, styled)
        } else {
            crate::session::paint(&cells, "1", styled)
        },
        "░".repeat(10 - filled),
        level(bits)
    )
}

/// Why a new password is refused, or `None` when it may be used.
pub fn refusal(password: &str) -> Option<String> {
    if password.len() > LONGEST {
        return Some("This password is too long.".into());
    }
    if password.chars().count() < 8 {
        return Some("Use 8 characters or more.".into());
    }
    let classes = password.chars().any(|c| c.is_ascii_uppercase())
        && password.chars().any(|c| c.is_ascii_digit())
        && password
            .chars()
            .any(|c| !c.is_ascii_alphanumeric() && c != ' ');
    if !classes || password.chars().any(char::is_control) {
        return Some("A password needs a capital letter, a digit and a symbol.".into());
    }
    let (bits, reason) = estimate(password);
    (bits < 40.0).then(|| format!("This password is weak: {reason}."))
}

/// Six words drawn uniformly from the word list, joined by spaces.
pub fn six_words() -> Result<Zeroizing<String>, Error> {
    let list: Vec<&str> = WORDS.lines().collect();
    let limit = (u16::MAX as usize + 1) / list.len() * list.len();
    let mut words = Vec::new();
    while words.len() < 6 {
        let two = basalt_keys::random::<2>()?;
        let value = u16::from_le_bytes(*two) as usize;
        if value < limit {
            words.push(list[value % list.len()]);
        }
    }
    Ok(Zeroizing::new(words.join(" ")))
}

/// Asks a new password with its hints, `None` when cancelled; from standard input the one line must follow the rule.
pub fn new_password() -> Result<Option<Zeroizing<String>>, Fail> {
    askable()?;
    if stdin_given() {
        let line = stdin_password()?;
        if let Some(text) = refusal(&line) {
            return refuse(text);
        }
        return Ok(Some(line));
    }
    println!("{HINT}");
    println!();
    loop {
        let first = match shown(hidden("Password > ", true))? {
            Entry::Text(text) if !text.is_empty() => text,
            Entry::Long => {
                println!("This password is too long.");
                continue;
            }
            Entry::End => return Err(Error::Invalid(crate::commands::STOPPED.into()).into()),
            _ => return Ok(None),
        };
        let words = first.as_str() == "g";
        let first = if words {
            let chosen = match shown_words()? {
                None => continue,
                Some(Entry::Text(words)) => words,
                Some(Entry::End) => {
                    return Err(Error::Invalid(crate::commands::STOPPED.into()).into())
                }
                Some(_) => return Ok(None),
            };
            match again(shown(hidden("Password > ", false))?, &chosen) {
                Again::Same => {}
                Again::Differ => {
                    println!("{DIFFER}");
                    continue;
                }
                Again::Cancel => return Ok(None),
                Again::End => return Err(Error::Invalid(crate::commands::STOPPED.into()).into()),
            }
            chosen
        } else {
            if let Some(text) = refusal(&first) {
                println!("{text}");
                continue;
            }
            first
        };
        match again(shown(hidden("Again    > ", false))?, &first) {
            Again::Same => return Ok(Some(first)),
            Again::Differ => println!("{DIFFER}"),
            Again::Cancel => return Ok(None),
            Again::End => return Err(Error::Invalid(crate::commands::STOPPED.into()).into()),
        }
    }
}

/// How a second entry of a new password ended.
#[derive(Debug, PartialEq)]
enum Again {
    Same,
    Differ,
    Cancel,
    End,
}

fn again(entry: Entry, first: &str) -> Again {
    match entry {
        Entry::Text(text) if text.as_str() == first => Again::Same,
        Entry::Text(_) | Entry::Shown | Entry::Long => Again::Differ,
        Entry::Cancel => Again::Cancel,
        Entry::End => Again::End,
    }
}

fn shown(entry: Entry) -> Result<Entry, Fail> {
    match entry {
        Entry::Shown => refuse(SHOWN),
        entry => Ok(entry),
    }
}

/// Shows six words until Enter, typed hidden, then erases them: the words, or how the entry ended; `None` without a terminal.
fn shown_words() -> Result<Option<Entry>, Fail> {
    if !std::io::stdin().is_terminal() || !std::io::stdout().is_terminal() {
        println!("Six words need a terminal.");
        return Ok(None);
    }
    let words = six_words()?;
    let shown = Zeroizing::new(format!("  {}", words.as_str()));
    let press = "Press Enter when they are written down ";
    println!();
    let lines = [
        "Write these six words down, in this order.",
        "",
        shown.as_str(),
        "",
    ];
    for line in lines {
        println!("{line}");
    }
    let entry = hidden(press, false);
    let width = terminal_width().max(1);
    let rows: usize = lines
        .iter()
        .chain([&press])
        .map(|l| {
            (crate::margin().len() + l.chars().count())
                .div_ceil(width)
                .max(1)
        })
        .sum();
    raw_write(&format!("\x1b[{rows}A\r\x1b[J"));
    Ok(Some(match self::shown(entry)? {
        Entry::Text(_) | Entry::Long => Entry::Text(words),
        entry => entry,
    }))
}

#[cfg(unix)]
fn terminal_width() -> usize {
    // SAFETY: winsize is plain data filled by the call.
    let mut size: libc::winsize = unsafe { std::mem::zeroed() };
    let read = unsafe { libc::ioctl(1, libc::TIOCGWINSZ as _, &mut size) } == 0;
    if read && size.ws_col > 0 {
        size.ws_col.into()
    } else {
        80
    }
}

#[cfg(windows)]
fn terminal_width() -> usize {
    console::width().unwrap_or(80)
}

/// How opening an encrypted key ended.
pub enum Opened {
    Key(Zeroizing<Vec<u8>>),
    Cancelled,
    Wrong,
}

/// Opens an encrypted key file: from standard input once, or asked up to three times after `prompt`.
pub fn open(sealed: &[u8], prompt: &str) -> Result<Opened, Fail> {
    basalt_keys::public_key(sealed)?;
    askable()?;
    let tries = if stdin_given() { 1 } else { 3 };
    for _ in 0..tries {
        let password = if stdin_given() {
            stdin_password()?
        } else {
            match shown(hidden(prompt, false))? {
                Entry::Text(text) if !text.is_empty() => text,
                Entry::Long => Zeroizing::new(String::new()),
                Entry::End => return Err(Error::Invalid(crate::commands::STOPPED.into()).into()),
                _ => return Ok(Opened::Cancelled),
            }
        };
        if password.is_empty() && stdin_given() {
            return Ok(Opened::Cancelled);
        }
        if !password.is_empty() && password.len() <= LONGEST {
            match basalt_keys::decrypt_key(sealed, password.as_bytes()) {
                Ok(plain) => return Ok(Opened::Key(plain)),
                Err(Error::Invalid(text)) if text == basalt_keys::WRONG_PASSWORD => {}
                Err(error) => return Err(error.into()),
            }
        }
        if !stdin_given() {
            println!("{}", basalt_keys::WRONG_PASSWORD);
        }
    }
    Ok(Opened::Wrong)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_estimate_finds_words_dates_and_sequences() {
        for weak in ["Basalt26!", "Password1!", "Solana2026!"] {
            assert_eq!(level(estimate(weak).0), "weak", "{weak}");
        }
        assert_eq!(level(estimate("kQ7#vX2m").0), "good");
        assert_eq!(level(estimate("kQ7#vX2m!R").0), "strong");
        assert_eq!(level(estimate("AaA#234?9").0), "good");
        for weak in [
            "Password!@#1",
            "0000#1111A",
            "Qwer-Asdf-Zxcv1",
            "AAAA#AAAA1",
            "A2#A2#A2#",
            "A2#A2#A2#A2#",
            "!@#$%^&*1A",
        ] {
            assert_eq!(level(estimate(weak).0), "weak", "{weak}");
        }
        for weak in ["Marseille13!", "Tr0ub4dor&3"] {
            assert_eq!(level(estimate(weak).0), "weak", "{weak}");
            assert_eq!(estimate(weak).1, "common words are guessed first");
        }
        assert_eq!(estimate("Marseille").0, 19.0);
        assert_eq!(estimate("Basalt26!").1, "common words are guessed first");
        assert_eq!(
            estimate("abc#1999").1,
            "dates and sequences are guessed first"
        );
        assert_eq!(estimate("kQ7#").1, "add characters");
        assert_eq!(estimate("2026").0, 8.0);
        assert_eq!(estimate("qwer").0, 6.0);
        assert_eq!(estimate("4321").0, 6.0);
        assert_eq!(estimate("zzzz").0, 26f64.log2() + 4.0);
        assert_eq!(estimate("zzz").0, 26f64.log2() + 3.0);
        assert_eq!(estimate("zzz#").0, 2.0 * 59f64.log2() + 1.0);
        assert_eq!(estimate("B@salt").0, 15.0);
        let none = crate::session::Level::None;
        assert_eq!(
            strength_line("kQ7#vX2m", none),
            "Strength   ████████░░  good"
        );
        assert_eq!(strength_line("a", none), "Strength   █░░░░░░░░░  weak");
        let full = crate::session::Level::Full;
        assert!(strength_line("a", full).starts_with("Strength   \x1b[38;5;166m█\x1b[0m"));
        assert!(strength_line("kQ7#vX2m", full).starts_with("Strength   \x1b[1m█"));
    }

    #[test]
    fn the_rule_messages() {
        let refused = |p: &str| refusal(p).unwrap_or_default();
        assert_eq!(refused("kQ7#vX2"), "Use 8 characters or more.");
        assert_eq!(
            refused("kq7#vx2mab"),
            "A password needs a capital letter, a digit and a symbol."
        );
        assert_eq!(
            refused("kQ7 vX2mab"),
            "A password needs a capital letter, a digit and a symbol."
        );
        assert_eq!(
            refused("Basalt26!"),
            "This password is weak: common words are guessed first."
        );
        assert_eq!(
            refused("Zx#%1999"),
            "This password is weak: dates and sequences are guessed first."
        );
        assert_eq!(refused(&"kQ7#".repeat(257)), "This password is too long.");
        assert_eq!(refusal("kQ7#vX2m"), None);
    }

    #[test]
    fn esc_or_the_end_at_a_second_entry_never_says_they_differ() {
        let text = |t: &str| Entry::Text(Zeroizing::new(t.into()));
        assert_eq!(again(text("kQ7#vX2m"), "kQ7#vX2m"), Again::Same);
        assert_eq!(again(text("other"), "kQ7#vX2m"), Again::Differ);
        assert_eq!(again(Entry::Cancel, "kQ7#vX2m"), Again::Cancel);
        assert_eq!(again(Entry::End, "kQ7#vX2m"), Again::End);
    }

    #[test]
    fn typing_past_the_longest_password_is_refused_at_enter() {
        let typed = || Zeroizing::new(String::from("kQ7#vX2m"));
        assert!(matches!(entered(typed(), true), Entry::Long));
        assert!(matches!(entered(typed(), false), Entry::Text(t) if t.as_str() == "kQ7#vX2m"));
        assert_eq!(again(Entry::Long, "kQ7#vX2m"), Again::Differ);
    }

    #[test]
    fn six_words_come_from_the_list() {
        let words = six_words().unwrap();
        assert_eq!(words.split(' ').count(), 6);
        assert!(words.split(' ').all(|w| WORDS.lines().any(|l| l == w)));
        assert_eq!(WORDS.lines().count(), 7776);
    }
}
