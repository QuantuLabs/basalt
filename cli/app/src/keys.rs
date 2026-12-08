//! Questions of the screen read key by key on a styled terminal: the arrows move over the rows of a menu.

#[cfg(any(unix, test))]
use crate::session::paint;
use crate::session::{key, test_session, Level};

/// The hint under a menu.
pub const MENU_HINT: &str = "  ↑↓ choose · Enter select · Esc back";
/// The hint under the main screen.
pub const MAIN_HINT: &str = "  ↑↓ choose · Enter select";
/// The hint over a question without rows.
pub const BACK_HINT: &str = "  Esc to go back";

/// Whether questions are read key by key: a styled Unix terminal on both ends, outside a recorded session.
pub fn wanted(level: Level) -> bool {
    use std::io::IsTerminal;
    cfg!(unix)
        && level > Level::None
        && std::io::stdin().is_terminal()
        && std::io::stdout().is_terminal()
        && !test_session()
}

#[cfg(any(unix, test))]
/// What one question read.
#[derive(Debug, PartialEq, Eq)]
pub enum Read {
    Line(String),
    Row(usize),
    Back,
    End,
}

/// A menu row on screen: its line number, the answer it stands for and its text.
#[cfg_attr(not(unix), allow(dead_code))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub line: usize,
    pub answer: String,
    pub text: String,
}

/// The menu rows of this text, its first line numbered `first`: the lines that start with a key.
pub fn rows_in(text: &str, first: usize, level: Level) -> Vec<Row> {
    let shown = key("\u{1}", level);
    let Some((open, close)) = shown.split_once('\u{1}') else {
        return vec![];
    };
    let row = |at: usize, line: &str| {
        let rest = line.strip_prefix("  ")?.strip_prefix(open)?;
        let (answer, after) = rest.split_once(close)?;
        let fits = (1..=3).contains(&answer.chars().count())
            && answer.chars().all(|c| c.is_ascii_alphanumeric())
            && after.starts_with(' ');
        fits.then(|| Row {
            line: first + at,
            answer: answer.to_string(),
            text: line.to_string(),
        })
    };
    text.split('\n')
        .enumerate()
        .filter_map(|(at, line)| row(at, line))
        .collect()
}

#[cfg(any(unix, test))]
fn plain(text: &str) -> String {
    let mut out = String::new();
    let mut skip = false;
    for c in text.chars() {
        match (skip, c) {
            (_, '\x1b') => skip = true,
            (true, 'm') => skip = false,
            (true, _) => {}
            (false, c) => out.push(c),
        }
    }
    out
}

#[cfg(any(unix, test))]
enum Esc {
    No,
    Lead,
    Sequence,
}

#[cfg(any(unix, test))]
/// One question while its keys arrive; `out` is what to write to the terminal next.
pub struct Keys {
    rows: Vec<Row>,
    now: usize,
    height: usize,
    esc_back: bool,
    level: Level,
    at: usize,
    typed: String,
    long: bool,
    utf8: Vec<u8>,
    esc: Esc,
    pub out: String,
}

#[cfg(any(unix, test))]
impl Keys {
    /// A question on line `now` of a terminal `height` lines high, its first row highlighted.
    pub fn new(rows: Vec<Row>, now: usize, height: usize, esc_back: bool, level: Level) -> Keys {
        let mut keys = Keys {
            rows,
            now,
            height,
            esc_back,
            level,
            at: 0,
            typed: String::new(),
            long: false,
            utf8: vec![],
            esc: Esc::No,
            out: String::new(),
        };
        keys.draw(0, true);
        keys
    }

    /// The answer a row stands for.
    pub fn answer(&self, row: usize) -> String {
        self.rows
            .get(row)
            .map_or(String::new(), |r| r.answer.clone())
    }

    fn draw(&mut self, at: usize, lit: bool) {
        let Some(row) = self.rows.get(at) else {
            return;
        };
        let up = self.now.saturating_sub(row.line);
        if up == 0 || up >= self.height {
            return;
        }
        let text = if lit {
            let body = plain(&row.text);
            format!(
                "{} {}",
                paint("›", "1", self.level),
                paint(body.trim_start(), "1", self.level)
            )
        } else {
            row.text.clone()
        };
        self.out += &format!("\x1b7\x1b[{up}A\r{text}\x1b[K\x1b8");
    }

    fn go(&mut self, to: usize) {
        if to != self.at && to < self.rows.len() {
            self.draw(self.at, false);
            self.at = to;
            self.draw(to, true);
        }
    }

    /// Whether an Esc waits for the bytes of a key sequence.
    pub fn escaping(&self) -> bool {
        !matches!(self.esc, Esc::No)
    }

    /// No byte followed an Esc in time: a lone Esc goes back where it may.
    pub fn lone(&mut self) -> Option<Read> {
        let lead = matches!(self.esc, Esc::Lead);
        self.esc = Esc::No;
        let read = (lead && self.esc_back).then_some(Read::Back);
        self.done(read)
    }

    /// One byte typed; the answer once the question is answered, the highlighted row then shown plain.
    pub fn feed(&mut self, byte: u8) -> Option<Read> {
        let read = self.key(byte);
        self.done(read)
    }

    /// Moves the highlight to this row.
    pub fn start(&mut self, at: usize) {
        self.go(at);
    }

    fn done(&mut self, read: Option<Read>) -> Option<Read> {
        if read.is_some() {
            self.draw(self.at, false);
        }
        read
    }

    fn key(&mut self, byte: u8) -> Option<Read> {
        match self.esc {
            Esc::Lead => {
                self.esc = match byte {
                    b'[' | b'O' => Esc::Sequence,
                    _ => Esc::No,
                };
                return None;
            }
            Esc::Sequence => {
                if (0x40..=0x7e).contains(&byte) {
                    self.esc = Esc::No;
                    match byte {
                        b'A' if self.typed.is_empty() && !self.long => {
                            self.go(self.at.saturating_sub(1))
                        }
                        b'B' if self.typed.is_empty() && !self.long => self.go(self.at + 1),
                        _ => {}
                    }
                }
                return None;
            }
            Esc::No => {}
        }
        match byte {
            0x1b => self.esc = Esc::Lead,
            b'\r' | b'\n' => return Some(self.enter()),
            0x04 if self.typed.is_empty() && !self.long => return Some(Read::End),
            0x7f | 0x08 if !self.long => {
                self.utf8.clear();
                if self.typed.pop().is_some() {
                    self.out += "\x08 \x08";
                }
            }
            0x15 => {
                for _ in self.typed.chars() {
                    self.out += "\x08 \x08";
                }
                self.typed.clear();
                self.long = false;
            }
            0..=0x1f | 0x7f => {}
            _ => {
                self.utf8.push(byte);
                match std::str::from_utf8(&self.utf8) {
                    Ok(c) => {
                        if self.long || self.typed.chars().count() >= crate::LINE_LIMIT {
                            self.long = true;
                        } else {
                            self.out += c;
                            self.typed += c;
                        }
                        self.utf8.clear();
                    }
                    Err(e) if e.error_len().is_some() => self.utf8.clear(),
                    Err(_) => {}
                }
            }
        }
        None
    }

    fn enter(&mut self) -> Read {
        if self.long {
            Read::Line("\u{FFFD}".into())
        } else if !self.typed.is_empty() {
            Read::Line(std::mem::take(&mut self.typed))
        } else if !self.rows.is_empty() {
            Read::Row(self.at)
        } else {
            Read::Line(String::new())
        }
    }
}

#[cfg(unix)]
static mut SAVED: std::mem::MaybeUninit<libc::termios> = std::mem::MaybeUninit::uninit();
#[cfg(unix)]
static PREVIOUS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[cfg(unix)]
extern "C" fn stopped(signal: libc::c_int) {
    // SAFETY: SAVED is written before this handler is installed; tcsetattr, signal and raise are async-signal-safe.
    unsafe {
        libc::tcsetattr(0, libc::TCSANOW, std::ptr::addr_of!(SAVED).cast());
        let previous = PREVIOUS.load(std::sync::atomic::Ordering::SeqCst);
        if previous == libc::SIG_DFL {
            libc::signal(signal, libc::SIG_DFL);
            libc::raise(signal);
        } else {
            let handler: extern "C" fn(libc::c_int) = std::mem::transmute(previous);
            handler(signal);
        }
    }
}

/// The next byte typed: `Some(None)` when none came within `wait` milliseconds (-1: no limit), `None` at the end.
#[cfg(unix)]
pub fn byte(wait: i32) -> Option<Option<u8>> {
    let mut poll = libc::pollfd {
        fd: 0,
        events: libc::POLLIN,
        revents: 0,
    };
    loop {
        // SAFETY: one pollfd that lives through the call.
        match unsafe { libc::poll(&mut poll, 1, wait) } {
            0 => return Some(None),
            n if n > 0 => break,
            _ if std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted => {}
            _ => return None,
        }
    }
    let mut one = 0u8;
    loop {
        // SAFETY: reads at most one byte into a local.
        match unsafe { libc::read(0, (&mut one as *mut u8).cast(), 1) } {
            1 => return Some(Some(one)),
            n if n < 0
                && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted => {}
            _ => return None,
        }
    }
}

#[cfg(unix)]
fn height() -> usize {
    // SAFETY: winsize is plain data filled by the call.
    let mut size: libc::winsize = unsafe { std::mem::zeroed() };
    let read = unsafe { libc::ioctl(1, libc::TIOCGWINSZ as _, &mut size) } == 0;
    if read && size.ws_row > 0 {
        size.ws_row.into()
    } else {
        24
    }
}

/// Runs `body` with the terminal keys read one by one and not echoed, Ctrl+C putting the settings back;
/// `None` when the settings cannot be changed.
#[cfg(unix)]
pub fn raw<T>(body: impl FnOnce() -> T) -> Option<T> {
    let mut saved = std::mem::MaybeUninit::<libc::termios>::zeroed();
    // SAFETY: tcgetattr fills the termios on success.
    let saved = (unsafe { libc::tcgetattr(0, saved.as_mut_ptr()) } == 0)
        .then(|| unsafe { saved.assume_init() })?;
    let mut raw = saved;
    raw.c_lflag &= !(libc::ICANON | libc::ECHO);
    raw.c_cc[libc::VMIN] = 1;
    raw.c_cc[libc::VTIME] = 0;
    // SAFETY: SAVED is written before the handler that reads it is installed.
    let previous = unsafe {
        std::ptr::addr_of_mut!(SAVED).write(std::mem::MaybeUninit::new(saved));
        PREVIOUS.store(libc::SIG_DFL, std::sync::atomic::Ordering::SeqCst);
        let previous = libc::signal(libc::SIGINT, libc::SIG_IGN);
        if previous != libc::SIG_IGN && previous != libc::SIG_ERR {
            PREVIOUS.store(previous, std::sync::atomic::Ordering::SeqCst);
            libc::signal(
                libc::SIGINT,
                stopped as extern "C" fn(libc::c_int) as libc::sighandler_t,
            );
        }
        previous
    };
    let restore = || {
        // SAFETY: puts back the settings and handler read above.
        unsafe {
            libc::tcsetattr(0, libc::TCSANOW, &saved);
            if previous != libc::SIG_ERR {
                libc::signal(libc::SIGINT, previous);
            }
        }
    };
    // SAFETY: raw is a copy of the current settings.
    if unsafe { libc::tcsetattr(0, libc::TCSANOW, &raw) } != 0 {
        restore();
        return None;
    }
    let out = body();
    restore();
    Some(out)
}

/// Reads one answer key by key with these rows on screen, the highlight on row `start`; whether it was Esc;
/// the terminal settings are back when it returns.
#[cfg(unix)]
pub fn ask(rows: Vec<Row>, start: usize, esc_back: bool, level: Level) -> Option<(String, bool)> {
    use std::io::Write;
    let mut keys = Keys::new(rows, crate::lines(), height(), esc_back, level);
    keys.start(start);
    let read = raw(|| {
        let mut out = std::io::stdout();
        let read = loop {
            out.write_all(std::mem::take(&mut keys.out).as_bytes()).ok();
            out.flush().ok();
            let wait = if keys.escaping() { 80 } else { -1 };
            let read = match byte(wait) {
                Some(Some(b)) => keys.feed(b),
                Some(None) => keys.lone(),
                None => Some(Read::End),
            };
            if let Some(read) = read {
                break read;
            }
        };
        out.write_all(keys.out.as_bytes()).ok();
        read
    });
    let Some(read) = read else {
        return crate::answer().map(|l| (l, false));
    };
    if read != Read::End {
        print!("\n");
    }
    match read {
        Read::Line(line) => Some((line, false)),
        Read::Row(at) => Some((keys.answer(at), false)),
        Read::Back => Some((String::new(), true)),
        Read::End => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn menu(count: usize) -> Vec<Row> {
        (0..count)
            .map(|at| Row {
                line: 10 + at,
                answer: (at + 1).to_string(),
                text: format!("  {}  Row", at + 1),
            })
            .collect()
    }

    /// The answer and the text written for these bytes on a menu of `rows` rows, the prompt on line 14.
    fn press(bytes: &[u8], rows: usize, esc_back: bool) -> (Option<Read>, String) {
        let mut keys = Keys::new(menu(rows), 14, 24, esc_back, Level::Basic);
        keys.out.clear();
        for b in bytes {
            if let Some(read) = keys.feed(*b) {
                return (Some(read), keys.out);
            }
        }
        (keys.escaping().then(|| keys.lone()).flatten(), keys.out)
    }

    #[test]
    fn arrows_move_and_enter_chooses() {
        assert_eq!(press(b"\r", 3, true).0, Some(Read::Row(0)));
        assert_eq!(press(b"\x1b[B\x1b[B\r", 3, true).0, Some(Read::Row(2)));
        assert_eq!(press(b"\x1bOB\r", 3, true).0, Some(Read::Row(1)));
        assert_eq!(
            press(b"\x1b[B\x1b[B\x1b[B\x1b[B\r", 3, true).0,
            Some(Read::Row(2))
        );
        assert_eq!(press(b"\x1b[A\x1b[A\r", 3, true).0, Some(Read::Row(0)));
        assert_eq!(press(b"\x1b[B\x1b[A\r", 3, true).0, Some(Read::Row(0)));
        assert_eq!(press(b"\x1b[C\x1b[1;5D\r", 3, true).0, Some(Read::Row(0)));
    }

    #[test]
    fn highlight_rewrites_only_the_rows_it_leaves_and_reaches() {
        let (_, out) = press(b"\x1b[B", 3, true);
        assert_eq!(
            out,
            "\x1b7\x1b[4A\r  1  Row\x1b[K\x1b8\x1b7\x1b[3A\r\x1b[1m›\x1b[0m \x1b[1m2  Row\x1b[0m\x1b[K\x1b8"
        );
        assert_eq!(press(b"\x1b[A", 3, true).1, "");
        let first = Keys::new(menu(2), 14, 24, true, Level::Basic).out;
        assert_eq!(
            first,
            "\x1b7\x1b[4A\r\x1b[1m›\x1b[0m \x1b[1m1  Row\x1b[0m\x1b[K\x1b8"
        );
        assert_eq!(Keys::new(menu(2), 40, 24, true, Level::Basic).out, "");
    }

    #[test]
    fn typing_backspace_and_clear() {
        assert_eq!(
            press(b"12\r", 3, true),
            (
                Some(Read::Line("12".into())),
                "12\x1b7\x1b[4A\r  1  Row\x1b[K\x1b8".into()
            )
        );
        assert_eq!(
            press(b"ab\x7fc\r", 3, true),
            (
                Some(Read::Line("ac".into())),
                "ab\x08 \x08c\x1b7\x1b[4A\r  1  Row\x1b[K\x1b8".into()
            )
        );
        assert_eq!(press(b"ab\x15\r", 3, true).0, Some(Read::Row(0)));
        assert_eq!(
            press(b"ab\x15\r", 0, true).0,
            Some(Read::Line(String::new()))
        );
        assert_eq!(
            press("é\r".as_bytes(), 0, true).0,
            Some(Read::Line("é".into()))
        );
        assert_eq!(press(b"q\n", 0, true).0, Some(Read::Line("q".into())));
    }

    #[test]
    fn esc_alone_and_end_of_input() {
        assert_eq!(press(b"\x1b", 3, true).0, Some(Read::Back));
        assert_eq!(press(b"\x1b", 0, true).0, Some(Read::Back));
        assert_eq!(press(b"\x1b", 3, false).0, None);
        assert_eq!(press(b"\x1b[B", 3, true).0, None);
        assert_eq!(press(b"\r", 0, true).0, Some(Read::Line(String::new())));
        assert_eq!(press(b"\x04", 3, true).0, Some(Read::End));
        assert_eq!(press(b"a\x04\r", 3, true).0, Some(Read::Line("a".into())));
    }

    #[test]
    fn esc_and_enter_on_an_empty_line_differ() {
        assert_eq!(press(b"\x1b", 0, true).0, Some(Read::Back));
        assert_eq!(press(b"\r", 0, true).0, Some(Read::Line(String::new())));
    }

    #[test]
    fn arrows_do_nothing_while_typed_and_the_row_is_plain_at_the_end() {
        assert_eq!(
            press(b"1\x1b[B\r", 3, true),
            (
                Some(Read::Line("1".into())),
                "1\x1b7\x1b[4A\r  1  Row\x1b[K\x1b8".into()
            )
        );
        let (read, out) = press(b"\x1b[B\r", 3, true);
        assert_eq!(read, Some(Read::Row(1)));
        assert!(out.ends_with("\x1b7\x1b[3A\r  2  Row\x1b[K\x1b8"));
        let mut keys = Keys::new(menu(2), 14, 24, true, Level::Basic);
        keys.start(1);
        assert_eq!(keys.feed(b'\r'), Some(Read::Row(1)));
    }

    #[test]
    fn an_over_long_line_reads_as_one_invalid_character() {
        let long = "a".repeat(crate::LINE_LIMIT);
        assert_eq!(
            press(format!("{long}\r").as_bytes(), 0, true).0,
            Some(Read::Line(long.clone()))
        );
        let (read, out) = press(format!("{long}bc\x7f\r").as_bytes(), 0, true);
        assert_eq!(read, Some(Read::Line("\u{FFFD}".into())));
        assert_eq!(out, long);
    }

    #[test]
    fn rows_are_the_lines_that_start_with_a_key() {
        let text = format!(
            "\n{}{}  Tokens 1–5 of 9\n\n  Enter  Back\n",
            crate::session::entry("1", "Send", Level::Full),
            crate::session::entry("n", "Next tokens", Level::Full)
        );
        let rows = rows_in(&text, 7, Level::Full);
        let got: Vec<(usize, &str)> = rows.iter().map(|r| (r.line, r.answer.as_str())).collect();
        assert_eq!(got, vec![(8, "1"), (9, "n")]);
        assert!(rows_in(
            &crate::session::header("local", Level::Basic),
            0,
            Level::Basic
        )
        .is_empty());
    }
}
