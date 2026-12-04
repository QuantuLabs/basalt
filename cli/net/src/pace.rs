//! Pacing of requests to remote endpoints within their per-method and total limits.

use serde_json::{json, Value};
use std::collections::{HashMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// Seconds an endpoint counts requests over.
pub const WINDOW: f64 = 10.0;
/// Requests per window in total, all methods together.
pub const TOTAL: usize = 80;
const MARGIN: u64 = 2;
const KEPT_TIMES: usize = 200;
const FILE_BYTES: u64 = 65536;

/// Requests made and limits reported, for one endpoint host.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Window {
    limits: HashMap<String, u64>,
    left: HashMap<String, (i64, f64)>,
    times: HashMap<String, VecDeque<f64>>,
    total: VecDeque<f64>,
}

/// The per-method limit assumed on a public endpoint before it reports one.
fn assumed(method: &str) -> u64 {
    match method {
        "getTokenAccountsByOwner" | "getSignatureStatuses" | "getTransaction" => 10,
        "sendTransaction" => 20,
        _ => 40,
    }
}

fn wait_for(times: Option<&VecDeque<f64>>, allowance: usize, now: f64) -> f64 {
    match times {
        Some(times) if times.len() >= allowance => times[times.len() - allowance] + WINDOW - now,
        _ => 0.0,
    }
}

impl Window {
    fn drop_old(&mut self, now: f64) {
        let old = |times: &mut VecDeque<f64>| {
            while times
                .front()
                .is_some_and(|t| *t <= now - WINDOW || *t > now + WINDOW)
            {
                times.pop_front();
            }
        };
        self.times.values_mut().for_each(old);
        self.times.retain(|_, times| !times.is_empty());
        old(&mut self.total);
    }

    /// Seconds to wait before `method` may go; `public` applies the assumed limits before any report.
    pub fn wait(&mut self, method: &str, now: f64, public: bool) -> f64 {
        self.drop_old(now);
        if !public && self.limits.is_empty() {
            return 0.0;
        }
        let limit = self
            .limits
            .get(method)
            .copied()
            .or(public.then(|| assumed(method)));
        let own = limit.map_or(0.0, |limit| {
            let allowance = limit.saturating_sub(MARGIN).max(1) as usize;
            wait_for(self.times.get(method), allowance, now)
        });
        let reported = match (self.left.get(method), limit) {
            (Some(&(left, at)), Some(limit)) if now - at < 2.0 * WINDOW => {
                let since = self
                    .times
                    .get(method)
                    .map_or(0, |times| times.iter().filter(|t| **t > at).count());
                let short = (MARGIN as i64 + 1) - (left - since as i64);
                short as f64 * WINDOW / limit as f64 - (now - at)
            }
            _ => 0.0,
        };
        own.max(reported)
            .max(wait_for(Some(&self.total), TOTAL, now))
            .clamp(0.0, WINDOW)
    }

    /// True while the endpoint has announced no limit.
    pub fn unreported(&self) -> bool {
        self.limits.is_empty()
    }

    /// Counts one request of `method` sent at `now`, answered or refused.
    pub fn record(&mut self, method: &str, now: f64) {
        for times in [
            self.times.entry(method.to_string()).or_default(),
            &mut self.total,
        ] {
            times.push_back(now);
            if times.len() > KEPT_TIMES {
                times.pop_front();
            }
        }
    }

    /// Keeps the limit the endpoint reported for `method`.
    pub fn learn(&mut self, method: &str, limit: u64) {
        self.limits.insert(method.to_string(), limit);
    }

    /// Keeps the requests the endpoint said were left for `method` at `now`; they come back at limit per window.
    pub fn left(&mut self, method: &str, left: i64, now: f64) {
        self.left.insert(method.to_string(), (left, now));
    }

    fn to_json(&self) -> Value {
        json!({"limits": self.limits, "left": self.left, "times": self.times})
    }

    fn from_json(value: &Value) -> Option<Window> {
        let mut window = Window::default();
        for (method, limit) in value.get("limits")?.as_object()? {
            window.learn(method, limit.as_u64()?);
        }
        for (method, left) in value
            .get("left")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
        {
            let (left, at) = (left.get(0)?.as_i64()?, left.get(1)?.as_f64()?);
            window.left(method, left, at);
        }
        let mut all = Vec::new();
        for (method, times) in value.get("times")?.as_object()? {
            for time in times.as_array()? {
                let time = time.as_f64().filter(|t| t.is_finite())?;
                window.record(method, time);
                all.push(time);
            }
        }
        all.sort_by(f64::total_cmp);
        window.total = all.into_iter().rev().take(KEPT_TIMES).rev().collect();
        Some(window)
    }
}

/// Reads a window kept by an earlier command; anything unreadable gives an empty one.
pub fn load(path: &Path, now: f64) -> Window {
    let read = || -> Option<Window> {
        if std::fs::metadata(path).ok()?.len() > FILE_BYTES {
            return None;
        }
        Window::from_json(&serde_json::from_slice(&std::fs::read(path).ok()?).ok()?)
    };
    let mut window = read().unwrap_or_default();
    window.drop_old(now);
    window
}

/// Writes the window for the next command, replacing the file in one step; failures are ignored.
pub fn save(path: &Path, window: &Window) {
    use std::io::Write;
    let staged = path.with_extension(format!("{}.tmp", std::process::id()));
    let _ = std::fs::remove_file(&staged);
    let written = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&staged)
        .and_then(|mut file| file.write_all(window.to_json().to_string().as_bytes()));
    if written.is_err() || std::fs::rename(&staged, path).is_err() {
        let _ = std::fs::remove_file(&staged);
    }
}

/// The shared file of one endpoint host, in the system temporary directory.
pub fn path(host: &str) -> PathBuf {
    std::env::temp_dir().join(format!("basalt-pace-{host}.json"))
}

/// Seconds since the Unix epoch.
pub fn now() -> f64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0.0, |d| d.as_secs_f64())
}

/// Runs `f` on the window of `host`, read from its shared file on first use and written back after.
pub fn with<T>(host: &str, f: impl FnOnce(&mut Window) -> T) -> T {
    static ALL: OnceLock<Mutex<HashMap<String, Window>>> = OnceLock::new();
    let mut all = ALL.get_or_init(Default::default).lock().unwrap();
    let window = all
        .entry(host.to_string())
        .or_insert_with(|| load(&path(host), now()));
    let before = window.clone();
    let out = f(window);
    if *window != before {
        save(&path(host), window);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ninth_of_a_ten_limited_method_waits_for_the_window() {
        let mut window = Window::default();
        let mut now = 100.0;
        let mut waits = Vec::new();
        for _ in 0..12 {
            let wait = window.wait("getTokenAccountsByOwner", now, true);
            waits.push(wait);
            now += wait;
            assert_eq!(window.wait("getTokenAccountsByOwner", now, true), 0.0);
            window.record("getTokenAccountsByOwner", now);
            now += 0.1;
        }
        assert!(waits[..8].iter().all(|w| *w == 0.0), "{waits:?}");
        assert!((waits[8] - 9.2).abs() < 1e-9, "{waits:?}");
        assert_eq!(window.wait("getBalance", 100.9, true), 0.0);
    }

    #[test]
    fn reported_limit_replaces_the_assumed_one() {
        let mut window = Window::default();
        window.learn("getTokenAccountsByOwner", 30);
        for _ in 0..20 {
            assert_eq!(window.wait("getTokenAccountsByOwner", 5.0, true), 0.0);
            window.record("getTokenAccountsByOwner", 5.0);
        }
        window.learn("getBalance", 3);
        window.record("getBalance", 5.0);
        assert_eq!(window.wait("getBalance", 6.0, true), 9.0);
    }

    #[test]
    fn reported_remaining_holds_requests_until_it_comes_back() {
        let mut window = Window::default();
        window.learn("getTokenAccountsByOwner", 10);
        window.record("getTokenAccountsByOwner", 20.0);
        window.left("getTokenAccountsByOwner", 2, 20.1);
        assert!((window.wait("getTokenAccountsByOwner", 20.1, true) - 1.0).abs() < 1e-9);
        assert_eq!(window.wait("getTokenAccountsByOwner", 21.1, true), 0.0);
        window.record("getTokenAccountsByOwner", 21.1);
        assert!((window.wait("getTokenAccountsByOwner", 21.1, true) - 1.0).abs() < 1e-9);
        assert_eq!(window.wait("getTokenAccountsByOwner", 45.0, true), 0.0);
    }

    #[test]
    fn unreported_custom_endpoint_is_not_paced() {
        let mut window = Window::default();
        for _ in 0..500 {
            assert_eq!(window.wait("getSignatureStatuses", 1.0, false), 0.0);
            window.record("getSignatureStatuses", 1.0);
        }
        window.learn("getSignatureStatuses", 300);
        assert!(window.wait("getSlot", 1.0, false) > 0.0);
    }

    #[test]
    fn total_allowance_holds_across_methods() {
        let mut window = Window::default();
        for index in 0..TOTAL {
            let method = format!("m{}", index % 4);
            assert_eq!(window.wait(&method, 1.0, true), 0.0);
            window.record(&method, 1.0);
        }
        assert_eq!(window.wait("m9", 2.0, true), 9.0);
        assert_eq!(window.wait("m9", 11.0, true), 0.0);
    }

    #[test]
    fn shared_file_is_read_by_the_next_command_and_ignored_when_malformed() {
        let path =
            std::env::temp_dir().join(format!("basalt-pace-test-{}.json", std::process::id()));
        let mut window = Window::default();
        window.learn("sendTransaction", 20);
        window.left("sendTransaction", 4, 50.0);
        window.record("sendTransaction", 50.0);
        window.record("getSlot", 1.0);
        save(&path, &window);
        let read = load(&path, 52.0);
        assert_eq!(read.limits.get("sendTransaction"), Some(&20));
        assert_eq!(read.left.get("sendTransaction"), Some(&(4, 50.0)));
        assert_eq!(read.times.get("sendTransaction").map(|t| t.len()), Some(1));
        assert!(!read.times.contains_key("getSlot"));
        assert_eq!(read.total, VecDeque::from([50.0]));
        for bad in ["{", "[]", r#"{"limits":{"a":"x"},"times":{}}"#] {
            std::fs::write(&path, bad).unwrap();
            assert_eq!(load(&path, 52.0), Window::default());
        }
        std::fs::remove_file(&path).unwrap();
        assert_eq!(load(&path, 52.0), Window::default());
    }
}
