use crate::{chain::read_account, pace, py_json, py_repr, Fault, Profile, RPC_TIMEOUT};
use basalt_base::{Account, Error, Pubkey, Reader};
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

const HEADER_BYTES: usize = 65536;
const HEADER_COUNT: usize = 100;

/// A TCP socket whose every read and write ends at one deadline.
struct Timed {
    sock: TcpStream,
    deadline: Instant,
}

impl Timed {
    fn left(&self) -> io::Result<Duration> {
        let left = self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(io::Error::new(io::ErrorKind::TimedOut, "timed out"));
        }
        Ok(left)
    }
}

impl Read for Timed {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.sock.set_read_timeout(Some(self.left()?))?;
        self.sock.read(buf)
    }
}

impl Write for Timed {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.sock.set_write_timeout(Some(self.left()?))?;
        self.sock.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.sock.flush()
    }
}

trait Stream: Read + Write {
    fn timed(&mut self) -> &mut Timed;
}

impl Stream for Timed {
    fn timed(&mut self) -> &mut Timed {
        self
    }
}

impl Stream for StreamOwned<ClientConnection, Timed> {
    fn timed(&mut self) -> &mut Timed {
        &mut self.sock
    }
}

type Connection = BufReader<Box<dyn Stream>>;

/// A JSON-RPC client on one kept-alive HTTP or HTTPS connection.
pub struct Rpc {
    /// The network this client talks to.
    pub profile: Profile,
    connection: RefCell<Option<Connection>>,
    pub(crate) sent: RefCell<HashMap<String, String>>,
    pub(crate) last_sent: std::cell::Cell<Option<Instant>>,
}

enum Failure {
    Setup(String),
    Io(String),
}

fn os_text(error: &io::Error) -> String {
    match error.kind() {
        io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut => "timed out".into(),
        _ => match error.raw_os_error() {
            Some(code) => {
                let text = error.to_string();
                let text = text
                    .strip_suffix(&format!(" (os error {code})"))
                    .unwrap_or(&text);
                format!("[Errno {code}] {text}")
            }
            None => error.to_string(),
        },
    }
}

fn io(error: io::Error) -> Failure {
    Failure::Io(os_text(&error))
}

fn local_port() -> Result<u16, Failure> {
    match std::env::var("PQS_LOCAL_PORT")
        .as_deref()
        .unwrap_or("8899")
        .trim()
        .parse::<u16>()
    {
        Ok(port) if port >= 1 => Ok(port),
        _ => Err(Failure::Setup(
            "PQS_LOCAL_PORT must be a TCP port from 1 to 65535".into(),
        )),
    }
}

fn tls() -> Arc<ClientConfig> {
    static CONFIG: OnceLock<Arc<ClientConfig>> = OnceLock::new();
    CONFIG
        .get_or_init(|| {
            let roots = RootCertStore {
                roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
            };
            #[allow(deprecated)]
            let provider = Arc::new(rustls::crypto::ring::default_provider());
            Arc::new(
                ClientConfig::builder_with_provider(provider)
                    .with_safe_default_protocol_versions()
                    .expect("TLS versions")
                    .with_root_certificates(roots)
                    .with_no_client_auth(),
            )
        })
        .clone()
}

fn timed_out() -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, "timed out")
}

/// Resolves a host name on a helper thread so a blocked lookup ends at the deadline.
fn resolve(host: &str, port: u16, deadline: Instant) -> io::Result<Vec<SocketAddr>> {
    let (tx, rx) = std::sync::mpsc::channel();
    let host = host.to_string();
    std::thread::spawn(move || {
        let _ = tx.send((host.as_str(), port).to_socket_addrs().map(Vec::from_iter));
    });
    let left = deadline.saturating_duration_since(Instant::now());
    rx.recv_timeout(left).map_err(|_| timed_out())?
}

/// Tries each address in turn, each attempt within the time left before the deadline.
fn connect_any(addresses: &[SocketAddr], deadline: Instant) -> io::Result<TcpStream> {
    let mut last = io::Error::new(io::ErrorKind::NotFound, "no address");
    for address in addresses {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(timed_out());
        }
        match TcpStream::connect_timeout(address, left) {
            Ok(stream) => {
                stream.set_nodelay(true)?;
                return Ok(stream);
            }
            Err(error) => last = error,
        }
    }
    Err(last)
}

fn connect(host: &str, port: u16, deadline: Instant) -> io::Result<TcpStream> {
    connect_any(&resolve(host, port, deadline)?, deadline)
}

/// Reads one line of at most `max` raw bytes.
fn read_line(connection: &mut Connection, max: usize) -> Result<Vec<u8>, Failure> {
    let mut line = Vec::new();
    connection
        .by_ref()
        .take(max as u64 + 1)
        .read_until(b'\n', &mut line)
        .map_err(io)?;
    if line.len() > max {
        return Err(Failure::Io(format!(
            "got more than {max} bytes when reading header line"
        )));
    }
    Ok(line)
}

/// Reads header or trailer lines up to the empty line, within the shared size and count budget.
fn header_lines(
    connection: &mut Connection,
    used: &mut (usize, usize),
) -> Result<Vec<String>, Failure> {
    let mut lines = Vec::new();
    loop {
        let max = HEADER_BYTES
            .checked_sub(used.0)
            .ok_or_else(|| Failure::Io(format!("got more than {HEADER_BYTES} header bytes")))?;
        let line = read_line(connection, max)?;
        used.0 += line.len();
        let line = String::from_utf8_lossy(&line);
        let line = line.trim_end_matches(['\r', '\n']);
        if line.is_empty() {
            return Ok(lines);
        }
        used.1 += 1;
        if used.1 > HEADER_COUNT {
            return Err(Failure::Io(format!("got more than {HEADER_COUNT} headers")));
        }
        lines.push(line.to_string());
    }
}

fn framing() -> Failure {
    Failure::Io("conflicting response framing".into())
}

fn read_exact_or(
    connection: &mut Connection,
    length: usize,
    out: &mut Vec<u8>,
) -> Result<(), Failure> {
    let start = out.len();
    connection
        .by_ref()
        .take(length as u64)
        .read_to_end(out)
        .map_err(io)?;
    if out.len() - start < length {
        return Err(Failure::Io(format!(
            "IncompleteRead({} bytes read, {} more expected)",
            out.len() - start,
            length - (out.len() - start)
        )));
    }
    Ok(())
}

/// What an answer says about pacing: `Retry-After` seconds and the `x-ratelimit-` headers
/// `method-limit`, `method-remaining`, `tier`, `rps-limit` and `rps-remaining`.
#[derive(Clone, Copy, Debug, Default)]
struct Hints {
    retry: Option<f64>,
    method_limit: Option<u64>,
    method_left: Option<i64>,
    free: Option<bool>,
    all_limit: Option<i64>,
    all_left: Option<i64>,
}

/// A limit or count announced in a header, when it lies in `0..=pace::MOST`.
fn bounded(value: &str) -> Option<u64> {
    value.parse().ok().filter(|value| *value <= pace::MOST)
}

/// Reads one response; returns its status, at most `limit + 1` body bytes, whether the connection stays open, and its hints.
fn response(
    connection: &mut Connection,
    limit: usize,
) -> Result<(u16, Vec<u8>, bool, Hints), Failure> {
    let line = String::from_utf8_lossy(&read_line(connection, HEADER_BYTES)?).into_owned();
    if line.is_empty() {
        return Err(Failure::Io(
            "Remote end closed connection without response".into(),
        ));
    }
    let mut parts = line.trim_end().splitn(3, ' ');
    let version = parts.next().unwrap_or("");
    let status = parts.next().and_then(|code| code.parse::<u16>().ok());
    let status = match status {
        Some(status) if version.starts_with("HTTP/1.") && (100..1000).contains(&status) => status,
        _ => {
            return Err(Failure::Io(py_repr(&json!(
                line.trim_end_matches(['\r', '\n'])
            ))))
        }
    };
    let (mut length, mut chunked, mut keep) = (None, false, version != "HTTP/1.0");
    let mut used = (0, 0);
    let mut hints = Hints::default();
    for header in header_lines(connection, &mut used)? {
        let Some((name, value)) = header.split_once(':') else {
            continue;
        };
        let value = value.trim();
        match name.trim().to_ascii_lowercase().as_str() {
            "content-length" => {
                let parsed = Some(value)
                    .filter(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()))
                    .and_then(|v| v.parse::<usize>().ok())
                    .ok_or_else(framing)?;
                if length.is_some_and(|l| l != parsed) {
                    return Err(framing());
                }
                length = Some(parsed);
            }
            "transfer-encoding" => {
                if chunked || !value.eq_ignore_ascii_case("chunked") {
                    return Err(framing());
                }
                chunked = true;
            }
            "connection" => keep = !value.eq_ignore_ascii_case("close"),
            "x-ratelimit-method-limit" => hints.method_limit = bounded(value),
            "x-ratelimit-method-remaining" => hints.method_left = bounded(value).map(|v| v as i64),
            "x-ratelimit-tier" => hints.free = Some(value.eq_ignore_ascii_case("free")),
            "x-ratelimit-rps-limit" => hints.all_limit = bounded(value).map(|v| v as i64),
            "x-ratelimit-rps-remaining" => hints.all_left = bounded(value).map(|v| v as i64),
            "retry-after" => {
                hints.retry = value
                    .parse::<f64>()
                    .ok()
                    .filter(|s| s.is_finite() && *s >= 0.0)
            }
            _ => {}
        }
    }
    if chunked && length.is_some() {
        return Err(framing());
    }
    let mut body = Vec::new();
    if chunked {
        loop {
            let size = String::from_utf8_lossy(&read_line(connection, 1024)?).into_owned();
            let size = size.split(';').next().unwrap_or("").trim();
            let size = usize::from_str_radix(size, 16)
                .map_err(|_| Failure::Io("IncompleteRead".into()))?;
            if size == 0 {
                header_lines(connection, &mut used)?;
                break;
            }
            if limit.checked_sub(body.len()).is_none_or(|room| size > room) {
                return Err(Failure::Io(format!("response exceeds {limit} bytes")));
            }
            read_exact_or(connection, size, &mut body)?;
            let mut end = Vec::new();
            read_exact_or(connection, 2, &mut end)?;
            if end != b"\r\n" {
                return Err(Failure::Io("chunk not followed by CRLF".into()));
            }
        }
    } else if let Some(length) = length {
        read_exact_or(connection, length.min(limit + 1), &mut body)?;
        keep &= length <= limit;
    } else {
        connection
            .by_ref()
            .take(limit as u64 + 1)
            .read_to_end(&mut body)
            .map_err(io)?;
        keep = false;
    }
    Ok((status, body, keep, hints))
}

/// Longest wait, in seconds, for an endpoint's `Retry-After`; also the wait when it gives none.
pub const BUSY_WAIT: f64 = 10.0;
/// Waits of `Retry-After` on HTTP 429 before giving up.
pub const BUSY_WAITS: usize = 3;
const NOTICE_AFTER: f64 = 3.0;
static NOTICE: OnceLock<fn()> = OnceLock::new();

/// The wait for an endpoint's `Retry-After`, capped at `BUSY_WAIT`.
fn busy_wait(retry: Option<f64>) -> f64 {
    retry.unwrap_or(BUSY_WAIT).min(BUSY_WAIT)
}

/// Sleeps `seconds`, first running the notice when the wait is longer than 3 seconds.
fn pause(seconds: f64) {
    if seconds > NOTICE_AFTER {
        if let Some(notice) = NOTICE.get() {
            notice();
        }
    }
    if seconds > 0.0 {
        std::thread::sleep(Duration::from_secs_f64(seconds));
    }
}

/// Sets what runs before a wait longer than 3 seconds on a busy endpoint.
pub fn on_long_wait(notice: fn()) {
    let _ = NOTICE.set(notice);
}

/// Methods whose answers cannot change within one process and endpoint.
const KEPT_METHODS: [&str; 2] = ["getGenesisHash", "getMinimumBalanceForRentExemption"];
/// Reads whose answer serves again when repeated within `BRIEF` seconds on an endpoint that limits requests,
/// with nothing submitted or confirmed in between.
const BRIEF_METHODS: [&str; 6] = [
    "getAccountInfo",
    "getBalance",
    "getMultipleAccounts",
    "getTokenAccountsByOwner",
    "getLatestBlockhash",
    "getFeeForMessage",
];
const BRIEF: Duration = Duration::from_secs(2);

type Brief = std::sync::Mutex<HashMap<(String, String, String), (Instant, Value)>>;

fn brief() -> &'static Brief {
    static BRIEF_ANSWERS: OnceLock<Brief> = OnceLock::new();
    BRIEF_ANSWERS.get_or_init(Default::default)
}

/// The slot of the latest confirmation this process saw on each endpoint and genesis hash.
fn floors() -> &'static std::sync::Mutex<HashMap<String, u64>> {
    static FLOORS: OnceLock<std::sync::Mutex<HashMap<String, u64>>> = OnceLock::new();
    FLOORS.get_or_init(Default::default)
}

/// A node behind the latest confirmation is asked again this many times.
pub const BEHIND_READS: usize = 5;
/// Time between two such reads.
pub const BEHIND_PAUSE: Duration = Duration::from_millis(400);

/// Repeats `read` while its answer comes from a slot before `floor`, or names no slot once a floor is set;
/// after the repeats, a `strict` read is refused and any other read's last answer stands.
fn settled(
    floor: u64,
    strict: bool,
    pause: Duration,
    mut read: impl FnMut() -> Result<Value, Fault>,
) -> Result<Value, Fault> {
    let mut left = BEHIND_READS;
    loop {
        let found = read()?;
        let behind = floor > 0
            && found
                .get("context")
                .and_then(|context| context.get("slot"))
                .and_then(Value::as_u64)
                .is_none_or(|slot| slot < floor);
        if !behind {
            return Ok(found);
        }
        if left == 0 && strict {
            return Err(Error::Rpc(crate::BEHIND.into()).into());
        }
        if left == 0 {
            return Ok(found);
        }
        left -= 1;
        std::thread::sleep(pause);
    }
}

type Kept = std::sync::Mutex<HashMap<(String, String, String), Value>>;

fn kept() -> &'static Kept {
    static KEPT: OnceLock<Kept> = OnceLock::new();
    KEPT.get_or_init(Default::default)
}

/// Drops the answers kept for this process, so the next call reads them again.
pub fn forget() {
    brief().lock().unwrap().clear();
    kept().lock().unwrap().clear();
    floors().lock().unwrap().clear();
}

impl Rpc {
    /// Records a confirmation seen in `slot`: later reads on this endpoint and chain are not served from an earlier slot.
    pub fn confirmed_in(&self, slot: u64) {
        if let Some(chain) = self.chain() {
            let mut floors = floors().lock().unwrap();
            let floor = floors.entry(chain).or_insert(0);
            *floor = (*floor).max(slot);
        }
    }

    /// The endpoint and the genesis hash already read from it, when both are known.
    fn chain(&self) -> Option<String> {
        let (_, host, port, _) = self.target().ok()?;
        let key = (
            format!("{:?}", self.target().ok()),
            "getGenesisHash".to_string(),
            py_json(&json!([])),
        );
        let genesis = kept().lock().unwrap().get(&key)?.as_str()?.to_string();
        Some(format!("{host}-{port} {genesis}"))
    }

    /// A client for this profile; nothing is sent until the first call.
    pub fn new(profile: Profile) -> Self {
        Rpc {
            profile,
            connection: RefCell::new(None),
            sent: RefCell::new(HashMap::new()),
            last_sent: Default::default(),
        }
    }

    fn open(&self, deadline: Instant) -> Result<Result<Connection, Failure>, Failure> {
        let (tls_on, host, port, _) = self.target()?;
        let sock = match connect(&host, port, deadline) {
            Ok(sock) => Timed { sock, deadline },
            Err(error) => return Ok(Err(io(error))),
        };
        let stream: Box<dyn Stream> = if tls_on {
            let name = host
                .try_into()
                .map_err(|_| Failure::Setup("invalid endpoint host".into()))?;
            let session = ClientConnection::new(tls(), name)
                .map_err(|error| Failure::Setup(error.to_string()))?;
            Box::new(StreamOwned::new(session, sock))
        } else {
            Box::new(sock)
        };
        Ok(Ok(BufReader::new(stream)))
    }

    /// TLS on, host, port and request path of this client's endpoint.
    fn target(&self) -> Result<(bool, String, u16, String), Failure> {
        match &self.profile.endpoint {
            None => Ok((false, "127.0.0.1".into(), local_port()?, "/".into())),
            Some(url) => {
                crate::endpoint_parts(url).map_err(|error| Failure::Setup(error.to_string()))
            }
        }
    }

    /// The endpoint whose window paces this client and whether it is a public one; none for the local validator.
    pub fn paced(&self) -> Option<(String, bool)> {
        self.profile.endpoint.as_ref()?;
        let (_, host, port, _) = self.target().ok()?;
        Some((
            format!("{host}-{port}"),
            self.profile.custom_host().is_none(),
        ))
    }

    fn host(&self) -> Result<(String, String), Failure> {
        let (tls_on, host, port, path) = self.target()?;
        let shown = if port == if tls_on { 443 } else { 80 } && self.profile.endpoint.is_some() {
            host
        } else {
            format!("{host}:{port}")
        };
        Ok((shown, path))
    }

    /// One POST on the kept connection, cut off at the deadline. A connection that fails is replaced once.
    fn exchange(
        &self,
        body: &str,
        limit: usize,
        deadline: Instant,
        sent: &mut usize,
    ) -> Result<(u16, Vec<u8>, Hints), Failure> {
        for last in [false, true] {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(Failure::Io("timed out".into()));
            }
            let attempt = Instant::now() + remaining.min(Duration::from_secs_f64(RPC_TIMEOUT));
            let held = self.connection.borrow_mut().take();
            let (host, path) = self.host()?;
            *sent += 1;
            let result = (|| {
                let mut connection = match held {
                    Some(connection) => connection,
                    None => self.open(attempt)??,
                };
                connection.get_mut().timed().deadline = attempt;
                let request = format!(
                    "POST {path} HTTP/1.1\r\nHost: {host}\r\nAccept-Encoding: identity\r\nContent-Length: {}\r\nContent-Type: application/json\r\n\r\n{body}",
                    body.len()
                );
                connection
                    .get_mut()
                    .write_all(request.as_bytes())
                    .map_err(io)?;
                connection.get_mut().flush().map_err(io)?;
                let (status, body, keep, hints) = response(&mut connection, limit)?;
                if Instant::now() >= deadline {
                    return Err(Failure::Io("timed out".into()));
                }
                if body.len() > limit {
                    return Err(Failure::Io(format!("response exceeds {limit} bytes")));
                }
                if keep {
                    *self.connection.borrow_mut() = Some(connection);
                }
                Ok((status, body, hints))
            })();
            match result {
                Ok(answer) => return Ok(answer),
                Err(Failure::Setup(text)) => return Err(Failure::Setup(text)),
                Err(failure) if last => return Err(failure),
                Err(_) => {}
            }
        }
        unreachable!()
    }

    /// An answer kept for this process and endpoint, read once.
    fn kept(&self, method: &str, params: Value, timeout: f64) -> Result<Value, Fault> {
        let key = (
            format!("{:?}", self.target().ok()),
            method.to_string(),
            py_json(&params),
        );
        if let Some(found) = kept().lock().unwrap().get(&key) {
            return Ok(found.clone());
        }
        let found = self.call_once(method, params, timeout)?;
        kept().lock().unwrap().insert(key, found.clone());
        Ok(found)
    }

    /// Calls a JSON-RPC method within `timeout` seconds, pausing quietly on HTTP 429.
    pub fn call(&self, method: &str, params: Value, timeout: f64) -> Result<Value, Fault> {
        self.call_with(method, params, timeout, true)
    }

    fn call_with(
        &self,
        method: &str,
        params: Value,
        timeout: f64,
        reuse: bool,
    ) -> Result<Value, Fault> {
        if let Some(genesis) = self.profile.genesis {
            if self.kept("getGenesisHash", json!([]), timeout)? != json!(genesis) {
                forget();
                return Err(Error::Invalid(crate::not_this_network(&self.profile)).into());
            }
        }
        if KEPT_METHODS.contains(&method) {
            return self.kept(method, params, timeout);
        }
        let limited = self.paced().is_some_and(|(endpoint, public)| {
            public || !pace::with(&endpoint, |window| window.unreported())
        });
        if !BRIEF_METHODS.contains(&method) {
            if limited && matches!(method, "sendTransaction" | "getSignatureStatuses") {
                brief().lock().unwrap().clear();
            }
            return self.call_once(method, params, timeout);
        }
        let floor = self.chain().map_or(0, |chain| {
            floors().lock().unwrap().get(&chain).copied().unwrap_or(0)
        });
        let current = || {
            let strict = !matches!(method, "getLatestBlockhash" | "getFeeForMessage");
            settled(floor, strict, BEHIND_PAUSE, || {
                self.call_once(method, params.clone(), timeout)
            })
        };
        if !limited || !reuse {
            return current();
        }
        let key = (
            format!("{:?}", self.target().ok()),
            method.to_string(),
            py_json(&params),
        );
        let recent = brief().lock().unwrap().get(&key).cloned();
        if let Some((_, found)) = recent.filter(|(at, _)| at.elapsed() < BRIEF) {
            return Ok(found);
        }
        let found = current()?;
        let mut answers = brief().lock().unwrap();
        answers.retain(|_, (at, _)| at.elapsed() < BRIEF);
        if !found.get("value").is_some_and(Value::is_null) {
            answers.insert(key, (Instant::now(), found.clone()));
        }
        Ok(found)
    }

    fn call_once(&self, method: &str, params: Value, timeout: f64) -> Result<Value, Fault> {
        let request =
            py_json(&json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}));
        let limit = match method {
            "getAccountInfo" => 16 * 1024 * 1024,
            "getTokenAccountsByOwner" | "getMultipleAccounts" => 8 * 1024 * 1024,
            _ => 65536,
        };
        let deadline = Instant::now() + Duration::from_secs_f64(timeout.max(0.0));
        let fail = |text: String| Fault::Other(Error::Rpc(format!("Solana RPC {method}: {text}")));
        let paced = self.paced();
        let mut sent = 0;
        for waits_left in (0..=BUSY_WAITS).rev() {
            if let Some((host, public)) = &paced {
                let wait = pace::with(host, |window| {
                    if !*public && window.unreported() {
                        return Some(0.0);
                    }
                    let wait = window.wait(method, pace::now(), *public);
                    if Instant::now() + Duration::from_secs_f64(wait) > deadline {
                        return None;
                    }
                    window.record(method, pace::now() + wait);
                    Some(wait)
                });
                let Some(wait) = wait else {
                    return Err(fail("request window full until after the deadline".into()));
                };
                pause(wait);
            }
            let answer = self.exchange(&request, limit, deadline, &mut sent);
            if let (Some((host, _)), Ok((_, _, hints))) = (&paced, &answer) {
                pace::with(host, |window| {
                    window.learn(
                        method,
                        hints.method_limit.zip(hints.method_left),
                        hints.free,
                        hints
                            .all_limit
                            .zip(hints.all_left)
                            .map(|(limit, left)| limit.saturating_sub(left)),
                        pace::now(),
                    )
                });
            }
            let (status, body, hints) = match answer {
                Ok(answer) => answer,
                Err(Failure::Setup(text) | Failure::Io(text)) => return Err(fail(text)),
            };
            if status == 200 {
                let reply: Value =
                    serde_json::from_slice(&body).map_err(|error| fail(error.to_string()))?;
                let fine = reply.get("jsonrpc") == Some(&json!("2.0"))
                    && reply
                        .get("id")
                        .is_some_and(|id| id.is_i64() && id.as_i64() == Some(1));
                if !reply.is_object() || !fine {
                    return Err(fail("invalid JSON-RPC response".into()));
                }
                if let Some(error) = reply.get("error").filter(|error| !error.is_null()) {
                    return Err(Fault::Rpc {
                        text: format!("Solana RPC {method}: {}", py_repr(error)),
                        code: error.get("code").and_then(Value::as_i64),
                        data: error.get("data").cloned(),
                        posts: sent,
                    });
                }
                return reply
                    .get("result")
                    .cloned()
                    .ok_or_else(|| fail("'result'".into()));
            }
            let wait = busy_wait(hints.retry);
            if status != 429
                || waits_left == 0
                || Instant::now() + Duration::from_secs_f64(wait) > deadline
            {
                return Err(fail(format!("HTTP {status}")));
            }
            pause(wait);
        }
        unreachable!()
    }

    /// Calls a JSON-RPC method with the default timeout.
    pub fn send(&self, method: &str, params: Value) -> Result<Value, Fault> {
        self.call(method, params, RPC_TIMEOUT + BUSY_WAIT * BUSY_WAITS as f64)
    }
}

impl Reader for Rpc {
    fn account(&self, address: &Pubkey) -> Result<Option<Account>, Error> {
        read_account(self, address)
    }

    fn rpc(&self, method: &str, params: Value) -> Result<Value, Error> {
        Ok(self.send(method, params)?)
    }

    fn fresh(&self, method: &str, params: Value) -> Result<Value, Error> {
        let timeout = RPC_TIMEOUT + BUSY_WAIT * BUSY_WAITS as f64;
        Ok(self.call_with(method, params, timeout, false)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_floor_belongs_to_one_endpoint_and_genesis() {
        let rpc = Rpc::new(
            crate::local()
                .with_endpoint("http://127.0.0.1:1/floor")
                .unwrap(),
        );
        rpc.confirmed_in(50);
        let key = (
            format!("{:?}", rpc.target().ok()),
            "getGenesisHash".to_string(),
            py_json(&json!([])),
        );
        let set = |genesis: &str| kept().lock().unwrap().insert(key.clone(), json!(genesis));
        set("A");
        assert_eq!(rpc.chain(), Some("127.0.0.1-1 A".into()));
        rpc.confirmed_in(50);
        let floor = |rpc: &Rpc| floors().lock().unwrap().get(&rpc.chain()?).copied();
        assert_eq!(floor(&rpc), Some(50));
        set("B");
        assert_eq!(floor(&rpc), None);
        kept().lock().unwrap().remove(&key);
        assert_eq!(rpc.chain(), None);
    }

    #[test]
    fn the_local_profile_keeps_a_floor() {
        let rpc = Rpc::new(crate::local());
        let key = (
            format!("{:?}", rpc.target().ok()),
            "getGenesisHash".to_string(),
            py_json(&json!([])),
        );
        kept().lock().unwrap().insert(key.clone(), json!("L"));
        rpc.confirmed_in(70);
        let floor = floors().lock().unwrap().get(&rpc.chain().unwrap()).copied();
        kept().lock().unwrap().remove(&key);
        assert_eq!(floor, Some(70));
    }

    #[test]
    fn a_read_from_before_the_confirmation_is_asked_again() {
        let at = |slot: u64| json!({"context": {"slot": slot}, "value": slot});
        let mut slots = vec![20, 20, 21].into_iter();
        let found = settled(21, true, Duration::ZERO, || Ok(at(slots.next().unwrap()))).unwrap();
        assert_eq!((found["value"].as_u64(), slots.next()), (Some(21), None));
        let mut reads = 0;
        let behind = settled(21, true, Duration::ZERO, || {
            reads += 1;
            Ok(at(20))
        });
        assert!(matches!(behind, Err(Fault::Other(Error::Rpc(ref text))) if text == crate::BEHIND));
        assert_eq!(reads, BEHIND_READS + 1);
        let mut reads = 0;
        assert!(settled(21, true, Duration::ZERO, || {
            reads += 1;
            Ok(json!({"value": 1}))
        })
        .is_err());
        assert_eq!(reads, BEHIND_READS + 1);
        let last = settled(21, false, Duration::ZERO, || Ok(at(20))).unwrap();
        assert_eq!(last["value"].as_u64(), Some(20));
        let mut reads = 0;
        settled(0, true, Duration::ZERO, || {
            reads += 1;
            Ok(json!({"value": 1}))
        })
        .unwrap();
        assert_eq!(reads, 1);
    }

    #[test]
    fn deployment_reads_always_reach_a_paced_endpoint() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let mut program = vec![2, 0, 0, 0];
        program.extend(crate::program_data(&crate::mainnet()).unwrap().0);
        let data = |bytes: &[u8]| {
            use base64::{engine::general_purpose::STANDARD, Engine};
            json!([STANDARD.encode(bytes), "base64"])
        };
        let replies = [
            json!(crate::MAINNET_GENESIS),
            json!({"value": {"owner": crate::UPGRADEABLE_LOADER, "executable": true, "data": data(&program)}}),
            json!({"value": {"owner": crate::UPGRADEABLE_LOADER, "executable": false, "data": data(&[[3, 0, 0, 0].as_slice(), &[1; 42]].concat())}}),
        ];
        let server = std::thread::spawn(move || {
            let mut methods = vec![];
            while let Ok((sock, _)) = listener.accept() {
                let mut reader = BufReader::new(sock);
                let mut length = 0;
                loop {
                    let mut line = String::new();
                    if reader.read_line(&mut line).unwrap_or(0) == 0 {
                        return methods;
                    }
                    if let Some(value) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                        length = value.trim().parse().unwrap();
                    }
                    if line == "\r\n" {
                        break;
                    }
                }
                let mut body = vec![0; length];
                reader.read_exact(&mut body).unwrap();
                let request: Value = serde_json::from_slice(&body).unwrap();
                let method = request["method"].as_str().unwrap().to_string();
                let result = match method.as_str() {
                    "getGenesisHash" => &replies[0],
                    _ if request["params"][0] == json!(crate::mainnet().program.to_string()) => {
                        &replies[1]
                    }
                    _ => &replies[2],
                };
                let body = json!({"jsonrpc": "2.0", "id": 1, "result": result}).to_string();
                let reply = format!(
                    "HTTP/1.1 200 OK\r\nx-ratelimit-tier: paid\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                reader.get_mut().write_all(reply.as_bytes()).unwrap();
                methods.push(method);
                if methods.iter().filter(|m| *m == "getAccountInfo").count() == 4 {
                    return methods;
                }
            }
            methods
        });
        let profile = crate::mainnet()
            .with_endpoint(&format!("http://127.0.0.1:{port}"))
            .unwrap();
        let rpc = Rpc::new(profile.clone());
        for _ in 0..2 {
            let refused = crate::program_check(&rpc, &profile).unwrap_err();
            assert_eq!(refused, Error::Refused(crate::MAINNET_OTHER.into()));
        }
        let _ = TcpStream::connect(("127.0.0.1", port));
        assert!(rpc
            .paced()
            .is_some_and(|(endpoint, _)| pace::with(&endpoint, |w| !w.unreported())));
        let methods = server.join().unwrap();
        assert_eq!(methods.iter().filter(|m| *m == "getAccountInfo").count(), 4);
    }

    #[test]
    fn a_fresh_account_read_reaches_a_paced_endpoint() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let reads = Arc::new(AtomicUsize::new(0));
        let counted = reads.clone();
        std::thread::spawn(move || {
            while let Ok((sock, _)) = listener.accept() {
                let mut reader = BufReader::new(sock);
                let mut length = 0;
                loop {
                    let mut line = String::new();
                    if reader.read_line(&mut line).unwrap_or(0) == 0 {
                        return;
                    }
                    if let Some(value) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                        length = value.trim().parse().unwrap();
                    }
                    if line == "\r\n" {
                        break;
                    }
                }
                let mut body = vec![0; length];
                reader.read_exact(&mut body).unwrap();
                let request: Value = serde_json::from_slice(&body).unwrap();
                let result = if request["method"] == "getGenesisHash" {
                    json!(crate::MAINNET_GENESIS)
                } else {
                    counted.fetch_add(1, Ordering::SeqCst);
                    json!({"context": {"slot": 5}, "value": {"owner": "11111111111111111111111111111111",
                        "lamports": 1, "executable": false, "data": ["A".repeat(136_000), "base64"]}})
                };
                let body = json!({"jsonrpc": "2.0", "id": 1, "result": result}).to_string();
                let reply = format!(
                    "HTTP/1.1 200 OK\r\nx-ratelimit-tier: paid\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                reader.get_mut().write_all(reply.as_bytes()).unwrap();
            }
        });
        let profile = crate::mainnet()
            .with_endpoint(&format!("http://127.0.0.1:{port}"))
            .unwrap();
        let rpc = Rpc::new(profile);
        let address = Pubkey([6; 32]);
        for _ in 0..3 {
            crate::read_account_at(&rpc, &address).unwrap();
        }
        let cached = reads.load(Ordering::SeqCst);
        assert!(cached < 3);
        assert!(crate::read_account_fresh_at(&rpc, &address)
            .unwrap()
            .0
            .is_some());
        assert_eq!(reads.load(Ordering::SeqCst), cached + 1);
        let _ = TcpStream::connect(("127.0.0.1", port));
    }

    #[test]
    fn out_of_range_rate_headers_are_dropped() {
        assert_eq!(bounded("40"), Some(40));
        for value in ["-1", "100001", "18446744073709551615", "nan"] {
            assert_eq!(bounded(value), None, "{value}");
        }
    }

    #[test]
    fn builds_tls_and_reads_endpoints() {
        tls();
        let parts = |url: &str| crate::endpoint_parts(url).map_err(|e| e.to_string());
        assert_eq!(
            parts("https://Rpc.Example.com/v2/k?x=1"),
            Ok((true, "rpc.example.com".into(), 443, "/v2/k?x=1".into()))
        );
        assert_eq!(
            parts("http://localhost:8899"),
            Ok((false, "localhost".into(), 8899, "/".into()))
        );
        let refused = "Use an https:// endpoint (http:// only for 127.0.0.1 or localhost).";
        for url in [
            "http://rpc.example.com/key",
            "ftp://x",
            "https://user@host",
            "https://",
            "https://h:0",
            "rpc.example.com",
        ] {
            assert_eq!(parts(url), Err(refused.into()), "{url}");
        }
        let profile = crate::mainnet()
            .with_endpoint("https://rpc.example.com/secret")
            .unwrap();
        assert_eq!(profile.custom_host().as_deref(), Some("rpc.example.com"));
        assert_eq!(crate::mainnet().custom_host(), None);
    }

    #[test]
    fn checks_genesis_before_any_other_call() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let server = std::thread::spawn(move || {
            let (mut sock, _) = listener.accept().unwrap();
            let mut buf = vec![0u8; 4096];
            let n = sock.read(&mut buf).unwrap();
            let body = br#"{"jsonrpc":"2.0","id":1,"result":"EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"}"#;
            let head = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                body.len()
            );
            sock.write_all(head.as_bytes()).unwrap();
            sock.write_all(body).unwrap();
            String::from_utf8_lossy(&buf[..n]).to_string()
        });
        let url = format!("http://127.0.0.1:{port}/k?secret=1");
        let rpc = Rpc::new(crate::mainnet().with_endpoint(&url).unwrap());
        let error = rpc.send("getBalance", json!([])).unwrap_err();
        assert_eq!(error.to_string(), "This endpoint is not mainnet.");
        let request = server.join().unwrap();
        assert!(
            request.starts_with("POST /k?secret=1 HTTP/1.1\r\n"),
            "{request}"
        );
        assert!(request.contains("getGenesisHash") && !request.contains("getBalance"));
    }

    fn serve(reply: Vec<u8>, pause: Duration) -> (Connection, std::thread::JoinHandle<()>) {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        let server = std::thread::spawn(move || {
            let (mut peer, _) = listener.accept().unwrap();
            for piece in reply.chunks(if pause.is_zero() {
                reply.len().max(1)
            } else {
                1
            }) {
                if peer.write_all(piece).is_err() {
                    return;
                }
                std::thread::sleep(pause);
            }
        });
        let sock = TcpStream::connect(address).unwrap();
        let timed = Timed {
            sock,
            deadline: Instant::now() + Duration::from_millis(300),
        };
        (BufReader::new(Box::new(timed)), server)
    }

    fn answer(reply: &[u8], pause: Duration) -> Result<(u16, Vec<u8>, bool), String> {
        let (mut connection, server) = serve(reply.to_vec(), pause);
        let result = response(&mut connection, 100)
            .map(|(s, b, k, _)| (s, b, k))
            .map_err(|failure| match failure {
                Failure::Setup(text) | Failure::Io(text) => text,
            });
        connection
            .get_mut()
            .timed()
            .sock
            .shutdown(std::net::Shutdown::Both)
            .ok();
        drop(connection);
        server.join().unwrap();
        result
    }

    fn busy_endpoint(refusals: usize, retry: &str) -> (Rpc, std::thread::JoinHandle<()>) {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let retry = retry.to_string();
        let server = std::thread::spawn(move || {
            for index in 0..=refusals {
                let Ok((sock, _)) = listener.accept() else {
                    return;
                };
                let mut reader = BufReader::new(sock);
                let mut length = 0;
                loop {
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    if let Some(value) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                        length = value.trim().parse().unwrap();
                    }
                    if line == "\r\n" {
                        break;
                    }
                }
                let mut body = vec![0; length];
                reader.read_exact(&mut body).unwrap();
                let reply = if index < refusals {
                    format!("HTTP/1.1 429 Too Many Requests\r\n{retry}Content-Length: 0\r\nConnection: close\r\n\r\n")
                } else {
                    let body = r#"{"jsonrpc":"2.0","id":1,"result":7}"#;
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                };
                reader.get_mut().write_all(reply.as_bytes()).unwrap();
            }
        });
        let profile = crate::local()
            .with_endpoint(&format!("http://127.0.0.1:{port}"))
            .unwrap();
        (Rpc::new(profile), server)
    }

    fn timed_slot(refusals: usize, retry: &str) -> (Result<Value, Fault>, f64) {
        let (rpc, server) = busy_endpoint(refusals, retry);
        let start = Instant::now();
        let result = rpc.send("getSlot", json!([]));
        let spent = start.elapsed().as_secs_f64();
        drop(rpc);
        if result.is_ok() {
            server.join().unwrap();
        }
        (result, spent)
    }

    #[test]
    fn busy_endpoint_waits_retry_after_then_answers() {
        let (result, spent) = timed_slot(1, "Retry-After: 0.3\r\n");
        assert_eq!(result.unwrap(), json!(7));
        assert!((0.3..1.0).contains(&spent), "{spent}");
        let (result, spent) = timed_slot(3, "Retry-After: 0.2\r\n");
        assert_eq!(result.unwrap(), json!(7));
        assert!((0.6..1.4).contains(&spent), "{spent}");
    }

    #[test]
    fn busy_endpoint_to_the_end_gives_the_network_failure() {
        let (result, _) = timed_slot(4, "Retry-After: 0.1\r\n");
        let error = Error::from(result.unwrap_err());
        assert_eq!(error.to_string(), "Solana RPC getSlot: HTTP 429");
    }

    #[test]
    fn a_full_window_past_the_deadline_is_not_an_http_refusal() {
        let rpc = Rpc::new(crate::local().with_endpoint("http://127.0.0.1:9").unwrap());
        let (host, _) = rpc.paced().unwrap();
        pace::with(&host, |window| {
            window.learn("getSlot", Some((1, 0)), Some(false), None, pace::now());
            window.record("getSlot", pace::now());
        });
        let error = Error::from(rpc.call("getSlot", json!([]), 0.1).unwrap_err());
        assert_eq!(
            error.to_string(),
            "Solana RPC getSlot: request window full until after the deadline"
        );
    }

    #[test]
    fn pacing_follows_the_endpoint_kind() {
        assert_eq!(Rpc::new(crate::local()).paced(), None);
        let local = crate::devnet()
            .with_endpoint("http://localhost:8899")
            .unwrap();
        assert_eq!(
            Rpc::new(local).paced(),
            Some(("localhost-8899".into(), false))
        );
        let public = Rpc::new(crate::mainnet()).paced();
        assert_eq!(public, Some(("api.mainnet.solana.com-443".into(), true)));
        let custom = crate::mainnet()
            .with_endpoint("https://rpc.example.com/k")
            .unwrap();
        assert_eq!(
            Rpc::new(custom).paced(),
            Some(("rpc.example.com-443".into(), false))
        );
    }

    #[test]
    fn retry_after_honoured_and_capped() {
        assert_eq!(busy_wait(Some(2.0)), 2.0);
        assert_eq!(busy_wait(Some(30.0)), BUSY_WAIT);
        assert_eq!(busy_wait(None), BUSY_WAIT);
    }

    #[test]
    fn reads_a_framed_response() {
        let got = answer(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n",
            Duration::ZERO,
        );
        assert_eq!(got, Ok((200, b"ok".to_vec(), true)));
        let got = answer(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\nok",
            Duration::ZERO,
        );
        assert_eq!(got, Ok((200, b"ok".to_vec(), true)));
    }

    #[test]
    fn refuses_a_chunk_larger_than_the_limit_before_reading_it() {
        let got = answer(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n65\r\nabc",
            Duration::ZERO,
        );
        assert_eq!(got, Err("response exceeds 100 bytes".into()));
        let got = answer(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nffffffffffffffff\r\n",
            Duration::ZERO,
        );
        assert_eq!(got, Err("response exceeds 100 bytes".into()));
    }

    #[test]
    fn refuses_endless_headers() {
        let mut many = b"HTTP/1.1 200 OK\r\n".to_vec();
        for _ in 0..101 {
            many.extend_from_slice(b"X: y\r\n");
        }
        assert_eq!(
            answer(&many, Duration::ZERO),
            Err("got more than 100 headers".into())
        );
        let mut long = b"HTTP/1.1 200 OK\r\n".to_vec();
        for _ in 0..40 {
            long.extend_from_slice(&[b'a'; 2000]);
            long.extend_from_slice(b": y\r\n");
        }
        assert!(answer(&long, Duration::ZERO)
            .unwrap_err()
            .starts_with("got more than"));
        let mut trailers = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n".to_vec();
        for _ in 0..101 {
            trailers.extend_from_slice(b"X: y\r\n");
        }
        assert_eq!(
            answer(&trailers, Duration::ZERO),
            Err("got more than 100 headers".into())
        );
    }

    #[test]
    fn stops_a_slow_drip_at_the_deadline() {
        let mut drip = b"HTTP/1.1 200 OK\r\n".to_vec();
        drip.extend_from_slice(&[b'X'; 60]);
        let started = Instant::now();
        assert_eq!(
            answer(&drip, Duration::from_millis(20)),
            Err("timed out".into())
        );
        assert!(started.elapsed() < Duration::from_secs(2));
    }

    #[test]
    fn refuses_conflicting_framing() {
        let cases: [&[u8]; 3] = [
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\nok!",
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nokXX0\r\n\r\n",
        ];
        assert_eq!(
            answer(cases[0], Duration::ZERO),
            Err("conflicting response framing".into())
        );
        assert_eq!(
            answer(cases[1], Duration::ZERO),
            Err("conflicting response framing".into())
        );
        assert_eq!(
            answer(cases[2], Duration::ZERO),
            Err("chunk not followed by CRLF".into())
        );
    }

    #[test]
    fn refuses_malformed_length_and_coding() {
        let cases: [&[u8]; 6] = [
            b"HTTP/1.1 200 OK\r\nContent-Length: abc\r\n\r\nok",
            b"HTTP/1.1 200 OK\r\nContent-Length: +2\r\n\r\nok",
            b"HTTP/1.1 200 OK\r\nContent-Length: \r\n\r\nok",
            b"HTTP/1.1 200 OK\r\nContent-Length: 99999999999999999999999\r\n\r\nok",
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nok",
        ];
        for case in cases {
            let started = Instant::now();
            assert_eq!(
                answer(case, Duration::ZERO),
                Err("conflicting response framing".into())
            );
            assert!(started.elapsed() < Duration::from_secs(2));
        }
    }

    #[test]
    fn refuses_non_utf8_header_bytes_at_the_budget_edge() {
        let mut reply = b"HTTP/1.1 200 OK\r\n".to_vec();
        for _ in 0..40 {
            reply.extend_from_slice(b"X: ");
            reply.extend_from_slice(&[0xff; 1995]);
            reply.extend_from_slice(b"\r\n");
        }
        assert!(answer(&reply, Duration::ZERO)
            .unwrap_err()
            .starts_with("got more than"));
    }

    #[test]
    fn two_addresses_share_one_deadline() {
        let addresses: Vec<SocketAddr> = vec![
            "10.255.255.1:9".parse().unwrap(),
            "10.255.255.2:9".parse().unwrap(),
        ];
        let started = Instant::now();
        assert!(connect_any(&addresses, started + Duration::from_millis(400)).is_err());
        assert!(started.elapsed() < Duration::from_millis(700));
        let past = Instant::now() - Duration::from_millis(1);
        let error = connect_any(&addresses, past).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::TimedOut);
    }
}
