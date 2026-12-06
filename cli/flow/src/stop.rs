//! The text printed when the command is stopped (Ctrl-C) during a send.

use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::OnceLock;

static TEXT: AtomicPtr<Vec<u8>> = AtomicPtr::new(std::ptr::null_mut());
static PAID: AtomicPtr<Vec<u8>> = AtomicPtr::new(std::ptr::null_mut());
static STAGES: [AtomicPtr<Vec<u8>>; 2] = [
    AtomicPtr::new(std::ptr::null_mut()),
    AtomicPtr::new(std::ptr::null_mut()),
];
static SHAPE: OnceLock<fn(&str) -> String> = OnceLock::new();

/// Sets how the command line shapes a stop text (its reclaim command); first call wins.
pub fn shape_with(shape: fn(&str) -> String) {
    let _ = SHAPE.set(shape);
}

fn shaped(text: &str) -> *mut Vec<u8> {
    let text = SHAPE.get().map_or(text.to_string(), |shape| shape(text));
    Box::into_raw(Box::new(format!("Error. {text}").into_bytes()))
}

/// From now on, a stop prints `Error. {text}` and ends the command with exit code 2.
pub fn on_stop(text: &str) {
    TEXT.swap(shaped(text), Ordering::SeqCst);
    install(true);
}

/// The texts a stop prints once the first step, then the last step, starts to leave.
pub fn stages(first: &str, last: &str) {
    STAGES[0].swap(shaped(first), Ordering::SeqCst);
    STAGES[1].swap(shaped(last), Ordering::SeqCst);
}

/// From now on, a stop prints the text of this stage: 0 for the first step, 1 for the last.
pub fn leaving(stage: usize) {
    let text = STAGES[stage].load(Ordering::SeqCst);
    if !text.is_null() {
        TEXT.swap(text, Ordering::SeqCst);
    }
}

/// The text a stop prints now, without its `Error. ` prefix.
pub fn text() -> Option<String> {
    let [text, paid] = [TEXT.load(Ordering::SeqCst), PAID.load(Ordering::SeqCst)];
    // SAFETY: the texts are leaked once set and never freed.
    let part = |part: *mut Vec<u8>| {
        unsafe { part.as_ref() }.map(|bytes| String::from_utf8_lossy(bytes).into_owned())
    };
    let text = part(text)?;
    Some(
        text.strip_prefix("Error. ").unwrap_or(&text).to_string() + &part(paid).unwrap_or_default(),
    )
}

/// A stop also names the signatures of earlier attempts that paid a fee.
pub fn paid(signatures: &[String]) {
    let bytes =
        Box::new(format!(" Earlier attempts paid a fee: {}.", signatures.join(" ")).into_bytes());
    PAID.swap(Box::into_raw(bytes), Ordering::SeqCst);
}

/// A stop ends the command as it does by default.
pub fn clear() {
    install(false);
    for slot in [&TEXT, &PAID, &STAGES[0], &STAGES[1]] {
        slot.swap(std::ptr::null_mut(), Ordering::SeqCst);
    }
}

fn stopped() -> ! {
    let parts = [TEXT.load(Ordering::SeqCst), PAID.load(Ordering::SeqCst)];
    #[cfg(unix)]
    {
        extern "C" {
            fn write(fd: i32, buf: *const u8, count: usize) -> isize;
            fn _exit(code: i32) -> !;
        }
        // SAFETY: the texts are leaked once set and never freed; write and _exit are async-signal-safe.
        unsafe {
            if !parts[0].is_null() {
                for part in parts.into_iter().filter(|part| !part.is_null()) {
                    write(2, (*part).as_ptr(), (*part).len());
                }
                write(2, b"\n".as_ptr(), 1);
            }
            _exit(2)
        }
    }
    #[cfg(windows)]
    {
        use std::io::Write;
        if !parts[0].is_null() {
            for part in parts.into_iter().filter(|part| !part.is_null()) {
                // SAFETY: the texts are leaked once set and never freed.
                let _ = std::io::stderr().write_all(unsafe { &*part });
            }
            let _ = std::io::stderr().write_all(b"\n");
        }
        std::process::exit(2)
    }
}

#[cfg(unix)]
fn install(on: bool) {
    const SIGINT: i32 = 2;
    extern "C" fn handler(_: i32) {
        stopped()
    }
    extern "C" {
        fn signal(signum: i32, handler: usize) -> usize;
    }
    let action = if on {
        handler as extern "C" fn(i32) as usize
    } else {
        0
    };
    // SAFETY: the handler only writes a leaked buffer and exits.
    unsafe {
        signal(SIGINT, action);
    }
}

#[cfg(windows)]
fn install(on: bool) {
    unsafe extern "system" fn handler(_: u32) -> i32 {
        stopped()
    }
    extern "system" {
        fn SetConsoleCtrlHandler(
            handler: Option<unsafe extern "system" fn(u32) -> i32>,
            add: i32,
        ) -> i32;
    }
    // SAFETY: registers or removes a handler that writes a leaked buffer and exits.
    unsafe {
        SetConsoleCtrlHandler(Some(handler), on as i32);
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn a_stop_prints_the_text_and_the_fees_paid() {
        if std::env::var_os("BASALT_STOP_CHILD").is_some() {
            on_stop("Stopped. Nothing was sent.");
            stages(
                "Stopped. The send did not leave.",
                "Stopped. The send may still go through.",
            );
            leaving(1);
            paid(&["A".into(), "B".into()]);
            extern "C" {
                fn raise(signum: i32) -> i32;
            }
            // SAFETY: raises SIGINT in this process, handled by the stop handler.
            unsafe { raise(2) };
            unreachable!();
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "stop::tests::a_stop_prints_the_text_and_the_fees_paid",
                "--test-threads=1",
            ])
            .env("BASALT_STOP_CHILD", "1")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out.stderr).ends_with(
            "Error. Stopped. The send may still go through. Earlier attempts paid a fee: A B.\n"
        ));
    }
}
