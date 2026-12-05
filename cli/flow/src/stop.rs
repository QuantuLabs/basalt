//! The text printed when the command is stopped (Ctrl-C) during a send.

use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::OnceLock;

static TEXT: AtomicPtr<Vec<u8>> = AtomicPtr::new(std::ptr::null_mut());
static SHAPE: OnceLock<fn(&str) -> String> = OnceLock::new();

/// Sets how the command line shapes a stop text (its reclaim command); first call wins.
pub fn shape_with(shape: fn(&str) -> String) {
    let _ = SHAPE.set(shape);
}

/// From now on, a stop prints `Error. {text}` and ends the command with exit code 2.
pub fn on_stop(text: &str) {
    let text = SHAPE.get().map_or(text.to_string(), |shape| shape(text));
    let bytes = Box::new(format!("Error. {text}\n").into_bytes());
    TEXT.swap(Box::into_raw(bytes), Ordering::SeqCst);
    install(true);
}

/// A stop ends the command as it does by default.
pub fn clear() {
    install(false);
    TEXT.swap(std::ptr::null_mut(), Ordering::SeqCst);
}

fn stopped() -> ! {
    let text = TEXT.load(Ordering::SeqCst);
    #[cfg(unix)]
    {
        extern "C" {
            fn write(fd: i32, buf: *const u8, count: usize) -> isize;
            fn _exit(code: i32) -> !;
        }
        // SAFETY: the text is leaked once set and never freed; write and _exit are async-signal-safe.
        unsafe {
            if !text.is_null() {
                write(2, (*text).as_ptr(), (*text).len());
            }
            _exit(2)
        }
    }
    #[cfg(windows)]
    {
        use std::io::Write;
        if !text.is_null() {
            // SAFETY: the text is leaked once set and never freed.
            let _ = std::io::stderr().write_all(unsafe { &*text });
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
