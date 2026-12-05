//! Pacing of requests to remote endpoints within the limits they announce.
//!
//! The public endpoints count requests in fixed windows of ten seconds and weigh the previous window by the
//! part of it that still overlaps the last ten seconds. Each answer carries the count; the window boundary is
//! learned from those counts.

use serde_json::{json, Value};
use std::collections::{HashMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// Seconds an endpoint counts requests over.
pub const WINDOW: f64 = 10.0;
/// Requests per window in total on the free tier, all methods together.
pub const TOTAL: u64 = 40;
const MARGIN: u64 = 2;
const KEPT_TIMES: usize = 200;
const KEPT_COUNTS: usize = 64;
const FILE_BYTES: u64 = 65536;
const BOUNDARIES: usize = 40;
const STEP: f64 = 0.1;
/// The key of the count over all methods.
const ALL: &str = "";
/// The largest limit or count taken from an endpoint or from a kept file.
pub const MOST: u64 = 100_000;
const FORMAT: &str = "basalt-requests-1";

/// The requests sent to one endpoint over the last two windows and what it announced.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Window {
    limits: HashMap<String, u64>,
    free: Option<bool>,
    counts: HashMap<String, VecDeque<(f64, f64)>>,
    times: HashMap<String, VecDeque<f64>>,
}

/// The limit of a method on the public endpoints before they announce it.
fn assumed(method: &str) -> u64 {
    match method {
        "getTokenAccountsByOwner" | "getSignatureStatuses" | "getTransaction" => 10,
        "sendTransaction" => 20,
        _ => TOTAL,
    }
}

/// The endpoint's count at `at` of the requests sent at `times`, for windows starting at `boundary`.
fn counted(times: &VecDeque<f64>, boundary: f64, at: f64) -> f64 {
    let window = |time: f64| ((time - boundary) / WINDOW).floor();
    let (now, part) = (window(at), ((at - boundary) / WINDOW).fract());
    let within = |which: f64| {
        times
            .iter()
            .filter(|time| **time <= at && window(**time) == which)
            .count() as f64
    };
    within(now) + within(now - 1.0) * (1.0 - part)
}

impl Window {
    fn drop_old(&mut self, now: f64) {
        let recent = |time: f64| time > now - 2.0 * WINDOW && time <= now + 1.0;
        self.times.values_mut().for_each(|times| {
            times.retain(|time| recent(*time));
        });
        self.times.retain(|_, times| !times.is_empty());
        self.counts.values_mut().for_each(|counts| {
            counts.retain(|(at, _)| recent(*at));
        });
        self.counts.retain(|_, counts| !counts.is_empty());
    }

    /// The window boundaries that fit the announced counts, as offsets within a window.
    fn boundaries(&self) -> Vec<f64> {
        let empty = VecDeque::new();
        let cost = |boundary: f64| -> f64 {
            self.counts
                .iter()
                .flat_map(|(key, counts)| {
                    let times = self.times.get(key).unwrap_or(&empty);
                    counts
                        .iter()
                        .map(move |(at, count)| (counted(times, boundary, *at) - count).abs())
                })
                .sum()
        };
        let all = (0..BOUNDARIES).map(|index| index as f64 * WINDOW / BOUNDARIES as f64);
        let costs: Vec<(f64, f64)> = all.map(|boundary| (boundary, cost(boundary))).collect();
        let announced: usize = self.counts.values().map(VecDeque::len).sum();
        let best = costs.iter().map(|(_, cost)| *cost).fold(f64::MAX, f64::min);
        costs
            .into_iter()
            .filter(|(_, cost)| *cost <= best + 0.25 * announced as f64)
            .map(|(boundary, _)| boundary)
            .collect()
    }

    /// Seconds until one more request counted under `key` stays within `allowance`.
    fn room(&self, key: &str, allowance: u64, boundaries: &[f64], now: f64) -> f64 {
        let empty = VecDeque::new();
        let times = self.times.get(key).unwrap_or(&empty);
        let last = self.counts.get(key).and_then(|counts| counts.back());
        boundaries
            .iter()
            .map(|boundary| {
                let fits = |wait: f64| {
                    let others = last
                        .filter(|(at, _)| now + wait - at < WINDOW)
                        .map_or(0.0, |(at, count)| count - counted(times, *boundary, *at));
                    counted(times, *boundary, now + wait) + others.max(0.0) + 1.0
                        <= allowance as f64
                };
                (0..=(2.0 * WINDOW / STEP) as usize)
                    .map(|step| step as f64 * STEP)
                    .find(|wait| fits(*wait))
                    .unwrap_or(2.0 * WINDOW)
            })
            .fold(0.0, f64::max)
    }

    /// Seconds to wait before a request of `method` at `now`; `public` assumes the public limits before any
    /// answer announced them.
    pub fn wait(&mut self, method: &str, now: f64, public: bool) -> f64 {
        self.drop_old(now);
        let limit = self
            .limits
            .get(method)
            .copied()
            .or(public.then(|| assumed(method)));
        let free = self.free.unwrap_or(public);
        if limit.is_none() && !free {
            return 0.0;
        }
        let boundaries = self.boundaries();
        let own = limit.map_or(0.0, |limit| {
            let allowance = limit.saturating_sub(MARGIN).max(1);
            self.room(method, allowance, &boundaries, now)
        });
        let all = if free {
            self.room(ALL, TOTAL - MARGIN, &boundaries, now)
        } else {
            0.0
        };
        own.max(all)
    }

    /// Notes a request of `method` sent at `now`.
    pub fn record(&mut self, method: &str, now: f64) {
        for key in [method, ALL] {
            let times = self.times.entry(key.to_string()).or_default();
            times.push_back(now);
            if times.len() > KEPT_TIMES {
                times.pop_front();
            }
        }
    }

    /// True while the endpoint has announced nothing.
    pub fn unreported(&self) -> bool {
        self.limits.is_empty() && self.free.is_none()
    }

    /// Notes what an answer to `method` at `now` announced: the method's limit and what is left of it, the tier,
    /// and the count over all methods.
    pub fn learn(
        &mut self,
        method: &str,
        own: Option<(u64, i64)>,
        free: Option<bool>,
        all: Option<i64>,
        now: f64,
    ) {
        let mut count = |key: &str, count: i64| {
            let counts = self.counts.entry(key.to_string()).or_default();
            counts.push_back((now, count as f64));
            if counts.len() > KEPT_COUNTS {
                counts.pop_front();
            }
        };
        let own = own.filter(|(limit, left)| *left <= *limit as i64);
        if let Some((limit, left)) = own {
            count(method, (limit as i64).saturating_sub(left));
        }
        if let Some(all) = all {
            count(ALL, all);
        }
        if let Some((limit, _)) = own {
            self.limits.insert(method.to_string(), limit);
        }
        self.free = free.or(self.free);
    }

    fn to_json(&self) -> Value {
        let times: HashMap<&String, &VecDeque<f64>> =
            self.times.iter().filter(|(key, _)| *key != ALL).collect();
        json!({"format": FORMAT, "limits": self.limits, "free": self.free, "counts": self.counts, "times": times})
    }

    /// True when `value` is a window written by this code, with or without its format field.
    fn ours(value: &Value) -> bool {
        let Some(fields) = value.as_object() else {
            return false;
        };
        let mut keys: Vec<&str> = fields.keys().map(String::as_str).collect();
        keys.sort_unstable();
        match fields.get("format") {
            Some(format) => format == FORMAT,
            None => keys == ["counts", "free", "limits", "times"],
        }
    }

    fn from_json(value: &Value, now: f64) -> Option<Window> {
        let mut window = Window::default();
        let time =
            |time: f64| (time.is_finite() && time >= 0.0 && time <= now + 1.0).then_some(time);
        let count_ = |count: f64| (count >= 0.0 && count <= MOST as f64).then_some(count);
        for (method, limit) in value.get("limits")?.as_object()? {
            window.limits.insert(
                method.clone(),
                limit.as_u64().filter(|limit| *limit <= MOST)?,
            );
        }
        window.free = value.get("free").and_then(Value::as_bool);
        for (key, counts) in value.get("counts")?.as_object()? {
            for count in counts.as_array()?.iter().rev().take(KEPT_COUNTS).rev() {
                let (at, count) = (
                    time(count.get(0)?.as_f64()?)?,
                    count_(count.get(1)?.as_f64()?)?,
                );
                let counts = window.counts.entry(key.clone()).or_default();
                counts.push_back((at, count));
            }
        }
        let mut all = Vec::new();
        for (method, times) in value.get("times")?.as_object()? {
            for kept in times.as_array()?.iter().rev().take(KEPT_TIMES).rev() {
                let time = time(kept.as_f64()?)?;
                window
                    .times
                    .entry(method.clone())
                    .or_default()
                    .push_back(time);
                all.push(time);
            }
        }
        all.sort_by(f64::total_cmp);
        let all: VecDeque<f64> = all.into_iter().rev().take(KEPT_TIMES).rev().collect();
        if !all.is_empty() {
            window.times.insert(ALL.to_string(), all);
        }
        Some(window)
    }
}

/// The content at `path`: `Ok(None)` when absent, `Ok(Some(..))` for a window written by this code, `Err` for
/// anything else. The opened file itself is checked before it is read.
fn read(path: &Path) -> Result<Option<Value>, ()> {
    use std::io::Read;
    let mut file = match basalt_base::open_plain(path) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        opened => opened.map_err(drop)?,
    };
    let found = file.metadata().map_err(drop)?;
    if !found.is_file() || found.len() > FILE_BYTES {
        return Err(());
    }
    let mut bytes = Vec::new();
    (&mut file)
        .take(FILE_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(drop)?;
    let value: Value = serde_json::from_slice(&bytes).map_err(drop)?;
    (bytes.len() as u64 <= FILE_BYTES && Window::ours(&value))
        .then_some(Some(value))
        .ok_or(())
}

/// Reads the window kept at `path` and whether the file may be replaced: only when it is absent or holds a
/// window written by this code. A large or malformed window, or other content, gives an empty one.
pub fn load(path: &Path, now: f64) -> (Window, bool) {
    let found = read(path);
    let writable = found.is_ok();
    let mut window = found
        .ok()
        .flatten()
        .and_then(|value| Window::from_json(&value, now))
        .unwrap_or_default();
    window.drop_old(now);
    (window, writable)
}

/// Writes the window to `path` through a new file in the same folder, when `path` is absent or holds a window.
pub fn save(path: &Path, window: &Window) {
    use std::io::Write;
    static STAGED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let (Some(folder), Some(name)) = (path.parent(), path.file_name()) else {
        return;
    };
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(false);
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    if !folder.is_dir() && builder.create(folder).is_err() || read(path).is_err() {
        return;
    }
    let file = (0..8).find_map(|_| {
        let number = STAGED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let staged = folder.join(format!(
            ".{}.{}.{number}.tmp",
            name.to_string_lossy(),
            std::process::id()
        ));
        let opened = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&staged);
        match opened {
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => None,
            opened => Some(opened.map(|file| (file, staged))),
        }
    });
    let Some(Ok((mut file, staged))) = file else {
        return;
    };
    let written = file.write_all(window.to_json().to_string().as_bytes());
    drop(file);
    if written.is_err() || std::fs::rename(&staged, path).is_err() {
        let _ = std::fs::remove_file(&staged);
    }
}

static FOLDER: OnceLock<PathBuf> = OnceLock::new();

/// Names the folder whose files carry each endpoint's window from one command to the next. Without it a
/// window lasts for the process.
pub fn keep_in(folder: &Path) {
    let _ = FOLDER.set(folder.to_path_buf());
}

fn path(endpoint: &str) -> Option<PathBuf> {
    let name: String = endpoint
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '.' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    Some(FOLDER.get()?.join("requests").join(format!("{name}.json")))
}

/// Seconds since the Unix epoch.
pub fn now() -> f64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0.0, |d| d.as_secs_f64())
}

/// Runs `f` on the window of `endpoint`, read from its file on first use and written back when it changed.
pub fn with<T>(endpoint: &str, f: impl FnOnce(&mut Window) -> T) -> T {
    static WINDOWS: OnceLock<Mutex<HashMap<String, (Window, bool)>>> = OnceLock::new();
    let mut windows = WINDOWS.get_or_init(Default::default).lock().unwrap();
    let path = path(endpoint);
    let (window, writable) = windows.entry(endpoint.to_string()).or_insert_with(|| {
        path.as_deref()
            .map_or_else(|| (Window::default(), false), |path| load(path, now()))
    });
    let before = window.clone();
    let out = f(window);
    if let Some(path) = path.filter(|_| *writable && *window != before) {
        save(&path, window);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An endpoint that counts as the public ones do, with its window boundary at `boundary`.
    struct Endpoint {
        boundary: f64,
        times: HashMap<String, VecDeque<f64>>,
    }

    impl Endpoint {
        fn new(boundary: f64) -> Endpoint {
            Endpoint {
                boundary,
                times: HashMap::new(),
            }
        }

        /// Counts a request; returns whether it is answered, and the counts of its method and of all.
        fn ask(&mut self, method: &str, at: f64) -> (bool, i64, i64) {
            let mut count = |key: &str| {
                let times = self.times.entry(key.to_string()).or_default();
                times.push_back(at);
                counted(times, self.boundary, at).floor() as i64
            };
            let (own, all) = (count(method), count(ALL));
            (
                own <= assumed(method) as i64 && all <= TOTAL as i64,
                own,
                all,
            )
        }
    }

    /// Sends `requests` as fast as the window allows; returns the refusals and the seconds taken.
    fn run(boundary: f64, start: f64, requests: &[&str], gap: f64) -> (usize, f64) {
        let (mut endpoint, mut window) = (Endpoint::new(boundary), Window::default());
        let (mut now, mut refused) = (start, 0);
        for method in requests {
            now += window.wait(method, now, true);
            window.record(method, now);
            let (answered, own, all) = endpoint.ask(method, now);
            refused += usize::from(!answered);
            now += 0.05;
            let limit = assumed(method);
            window.learn(
                method,
                Some((limit, limit as i64 - own)),
                Some(true),
                Some(all),
                now,
            );
            now += gap;
        }
        (refused, now - start)
    }

    #[test]
    fn no_request_is_refused_wherever_the_window_starts() {
        let mixed: Vec<&str> = (0..120)
            .map(|index| match index % 9 {
                0 | 1 => "getTokenAccountsByOwner",
                2 => "sendTransaction",
                3 => "getSignatureStatuses",
                _ => "getAccountInfo",
            })
            .collect();
        for boundary in [0.0, 3.7, 8.9] {
            for start in [1000.0, 1009.95] {
                for gap in [0.0, 0.3] {
                    let (refused, seconds) = run(boundary, start, &mixed, gap);
                    assert_eq!(refused, 0, "boundary {boundary} start {start} gap {gap}");
                    assert!(seconds < 300.0, "{seconds}");
                }
            }
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_pipe_at_the_window_path_is_not_waited_on() {
        let folder = std::env::temp_dir().join(format!("basalt-pace-pipe-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("window.json");
        let made = std::process::Command::new("mkfifo")
            .arg(&path)
            .status()
            .unwrap();
        assert!(made.success());
        let (window, writable) = load(&path, 100.0);
        assert!(!writable && window == Window::default());
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn a_burst_under_the_allowance_does_not_wait() {
        let mut window = Window::default();
        for index in 0..(TOTAL - MARGIN) {
            assert_eq!(window.wait("getAccountInfo", 50.0, true), 0.0, "{index}");
            window.record("getAccountInfo", 50.0);
        }
        let wait = window.wait("getAccountInfo", 50.0, true);
        assert!(wait > 0.0 && wait <= 2.0 * WINDOW, "{wait}");
        for index in 0..8 {
            assert_eq!(
                window.wait("getSignatureStatuses", 90.0, true),
                0.0,
                "{index}"
            );
            window.record("getSignatureStatuses", 90.0);
        }
        assert!(window.wait("getSignatureStatuses", 90.0, true) > 0.0);
        assert_eq!(window.wait("getBalance", 90.0, true), 0.0);
    }

    #[test]
    fn samples_after_now_do_not_delay_the_next_request() {
        let mut window = Window::default();
        window.record("getAccountInfo", 105.0);
        window.learn(
            "getAccountInfo",
            None,
            Some(true),
            Some(TOTAL as i64),
            105.0,
        );
        assert_eq!(window.wait("getAccountInfo", 100.0, true), 0.0);
    }

    #[test]
    fn a_remaining_count_above_its_limit_is_not_learned() {
        let mut window = Window::default();
        window.learn("getSlot", Some((10, 11)), None, None, 5.0);
        assert_eq!(window, Window::default());
        window.learn("getSlot", Some((10, -2)), None, None, 5.0);
        assert_eq!(window.counts["getSlot"], VecDeque::from([(5.0, 12.0)]));
    }

    #[test]
    fn a_full_count_ages_while_waiting() {
        let mut window = Window::default();
        window.learn("getBalance", None, Some(true), Some(TOTAL as i64), 100.0);
        let wait = window.wait("getBalance", 109.9, true);
        assert!(wait > 0.0 && wait <= 0.2, "{wait}");
    }

    #[test]
    fn an_announced_limit_replaces_the_assumed_one() {
        let mut window = Window::default();
        window.learn("getTokenAccountsByOwner", Some((30, 30)), None, None, 5.0);
        for _ in 0..20 {
            assert_eq!(window.wait("getTokenAccountsByOwner", 5.0, true), 0.0);
            window.record("getTokenAccountsByOwner", 5.0);
        }
        window.learn("getBalance", Some((3, 3)), None, None, 5.0);
        window.record("getBalance", 5.0);
        assert!(window.wait("getBalance", 6.0, true) > 0.0);
    }

    #[test]
    fn requests_of_others_on_the_same_address_are_counted() {
        let mut window = Window::default();
        window.record("getBalance", 100.0);
        window.learn("getBalance", Some((150, 149)), Some(true), Some(39), 100.1);
        assert!(window.wait("getBalance", 100.2, true) > 0.0);
        assert_eq!(window.wait("getBalance", 130.0, true), 0.0);
    }

    #[test]
    fn an_endpoint_that_announces_nothing_is_not_paced() {
        let mut window = Window::default();
        for _ in 0..500 {
            assert!(window.unreported());
            assert_eq!(window.wait("getSignatureStatuses", 1.0, false), 0.0);
            window.record("getSignatureStatuses", 1.0);
        }
        let mut paid = Window::default();
        paid.learn("getSlot", Some((300, 299)), Some(false), Some(1), 1.0);
        for _ in 0..200 {
            assert_eq!(paid.wait("getSlot", 1.0, false), 0.0);
            paid.record("getSlot", 1.0);
        }
        assert!(!paid.unreported());
    }

    #[test]
    fn shared_file_is_read_by_the_next_command_and_ignored_when_malformed() {
        let path =
            std::env::temp_dir().join(format!("basalt-pace-test-{}.json", std::process::id()));
        let mut window = Window::default();
        window.record("sendTransaction", 50.0);
        window.learn("sendTransaction", Some((20, 16)), Some(true), Some(7), 50.1);
        window.record("getSlot", 1.0);
        save(&path, &window);
        let (read, writable) = load(&path, 52.0);
        assert!(writable);
        assert_eq!(read.limits.get("sendTransaction"), Some(&20));
        assert_eq!(read.free, Some(true));
        assert_eq!(read.counts[ALL], VecDeque::from([(50.1, 7.0)]));
        assert_eq!(
            read.counts["sendTransaction"],
            VecDeque::from([(50.1, 4.0)])
        );
        assert_eq!(read.times["sendTransaction"], VecDeque::from([50.0]));
        assert!(!read.times.contains_key("getSlot"));
        assert_eq!(read.times[ALL], VecDeque::from([50.0]));
        for bad in ["{", "[]", r#"{"limits":{"a":"x"},"counts":{},"times":{}}"#] {
            std::fs::write(&path, bad).unwrap();
            assert_eq!(load(&path, 52.0), (Window::default(), false));
        }
        std::fs::remove_file(&path).unwrap();
        assert_eq!(load(&path, 52.0), (Window::default(), true));
    }

    #[test]
    fn other_content_at_the_window_path_is_never_replaced() {
        let path =
            std::env::temp_dir().join(format!("basalt-pace-other-{}.json", std::process::id()));
        for other in [
            "[1,2,3]",
            "key text",
            r#"{"limits":{},"counts":{},"times":{},"x":1}"#,
        ] {
            std::fs::write(&path, other).unwrap();
            assert!(!load(&path, 52.0).1);
            assert_eq!(std::fs::read_to_string(&path).unwrap(), other);
        }
        std::fs::write(
            &path,
            r#"{"limits":{"a":3},"free":null,"counts":{},"times":{}}"#,
        )
        .unwrap();
        let (read, writable) = load(&path, 52.0);
        assert!(writable && read.limits["a"] == 3);
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn the_window_lives_in_its_own_folder_and_other_entries_stay() {
        let base = std::env::temp_dir().join(format!("basalt-pace-folder-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir(&base).unwrap();
        let path = base.join("requests").join("h-443.json");
        let mut window = Window::default();
        window.learn("getSlot", Some((5, 4)), Some(true), None, 50.0);
        save(&path, &window);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(base.join("requests"))
                .unwrap()
                .permissions()
                .mode();
            assert_eq!(mode & 0o777, 0o700);
        }
        assert_eq!(load(&path, 52.0), (window.clone(), true));
        let name = |n: u64| {
            base.join("requests")
                .join(format!(".h-443.json.{}.{n}.tmp", std::process::id()))
        };
        for n in 0..4 {
            std::fs::write(name(n), "kept").unwrap();
        }
        window.record("getSlot", 51.0);
        save(&path, &window);
        assert_eq!(load(&path, 52.0).0, window);
        for n in 0..4 {
            assert_eq!(std::fs::read_to_string(name(n)).unwrap(), "kept");
        }
        std::fs::write(&path, "key text").unwrap();
        save(&path, &Window::default());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "key text");
        let mut entries: Vec<_> = std::fs::read_dir(&base)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        entries.sort();
        assert_eq!(entries, ["requests"]);
        assert_eq!(std::fs::read_dir(base.join("requests")).unwrap().count(), 5);
        std::fs::remove_dir_all(&base).unwrap();
    }

    #[test]
    fn out_of_range_values_do_not_delay_the_next_request() {
        let path =
            std::env::temp_dir().join(format!("basalt-pace-future-{}.json", std::process::id()));
        let future = format!(
            r#"{{"format":"{FORMAT}","limits":{{"getSlot":1}},"free":true,"counts":{{"":[[500.0,39]]}},"times":{{"getSlot":[500.0,500.0]}}}}"#
        );
        std::fs::write(&path, future).unwrap();
        let (mut read, writable) = load(&path, 52.0);
        assert!(writable);
        assert_eq!(read, Window::default());
        assert_eq!(read.wait("getSlot", 52.0, false), 0.0);
        std::fs::remove_file(&path).unwrap();
    }
}
