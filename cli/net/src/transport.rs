use crate::{chain::read_account, py_json, py_repr, Fault, Profile, BUSY_PAUSES, RPC_TIMEOUT};
use basalt_base::{Account, Error, Pubkey, Reader};
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

const DEVNET_HOST: &str = "api.devnet.solana.com";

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

/// Reads one response; returns its status, at most `limit + 1` body bytes, and whether the connection stays open.
fn response(connection: &mut Connection, limit: usize) -> Result<(u16, Vec<u8>, bool), Failure> {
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
    Ok((status, body, keep))
}

impl Rpc {
    /// A client for this profile; nothing is sent until the first call.
    pub fn new(profile: Profile) -> Self {
        Rpc {
            profile,
            connection: RefCell::new(None),
            sent: RefCell::new(HashMap::new()),
        }
    }

    fn open(&self, deadline: Instant) -> Result<Result<Connection, Failure>, Failure> {
        let stream: Box<dyn Stream> = match self.profile.endpoint {
            None => {
                let port = local_port()?;
                match connect("127.0.0.1", port, deadline) {
                    Ok(sock) => Box::new(Timed { sock, deadline }),
                    Err(error) => return Ok(Err(io(error))),
                }
            }
            Some("https://api.devnet.solana.com") => {
                let stream = match connect(DEVNET_HOST, 443, deadline) {
                    Ok(sock) => Timed { sock, deadline },
                    Err(error) => return Ok(Err(io(error))),
                };
                let name = DEVNET_HOST.try_into().expect("host name");
                let session = ClientConnection::new(tls(), name)
                    .map_err(|error| Failure::Setup(error.to_string()))?;
                Box::new(StreamOwned::new(session, stream))
            }
            Some(_) => return Err(Failure::Setup("unknown Basalt RPC endpoint".into())),
        };
        Ok(Ok(BufReader::new(stream)))
    }

    fn host(&self) -> Result<String, Failure> {
        Ok(match self.profile.endpoint {
            None => format!("127.0.0.1:{}", local_port()?),
            Some(_) => DEVNET_HOST.into(),
        })
    }

    /// One POST on the kept connection, cut off at the deadline. A connection that fails is replaced once.
    fn exchange(
        &self,
        body: &str,
        limit: usize,
        deadline: Instant,
        sent: &mut usize,
    ) -> Result<(u16, Vec<u8>), Failure> {
        for last in [false, true] {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(Failure::Io("timed out".into()));
            }
            let attempt = Instant::now() + remaining.min(Duration::from_secs_f64(RPC_TIMEOUT));
            let held = self.connection.borrow_mut().take();
            let host = self.host()?;
            *sent += 1;
            let result = (|| {
                let mut connection = match held {
                    Some(connection) => connection,
                    None => self.open(attempt)??,
                };
                connection.get_mut().timed().deadline = attempt;
                let request = format!(
                    "POST / HTTP/1.1\r\nHost: {host}\r\nAccept-Encoding: identity\r\nContent-Length: {}\r\nContent-Type: application/json\r\n\r\n{body}",
                    body.len()
                );
                connection
                    .get_mut()
                    .write_all(request.as_bytes())
                    .map_err(io)?;
                connection.get_mut().flush().map_err(io)?;
                let (status, body, keep) = response(&mut connection, limit)?;
                if Instant::now() >= deadline {
                    return Err(Failure::Io("timed out".into()));
                }
                if body.len() > limit {
                    return Err(Failure::Io(format!("response exceeds {limit} bytes")));
                }
                if keep {
                    *self.connection.borrow_mut() = Some(connection);
                }
                Ok((status, body))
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

    /// Calls a JSON-RPC method within `timeout` seconds, pausing quietly on HTTP 429.
    pub fn call(&self, method: &str, params: Value, timeout: f64) -> Result<Value, Fault> {
        let request =
            py_json(&json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}));
        let limit = if method == "getTokenAccountsByOwner" {
            8 * 1024 * 1024
        } else {
            65536
        };
        let deadline = Instant::now() + Duration::from_secs_f64(timeout.max(0.0));
        let fail = |text: String| Fault::Other(Error::Rpc(format!("Solana RPC {method}: {text}")));
        let mut sent = 0;
        for pause in BUSY_PAUSES.iter().map(Some).chain([None]) {
            let (status, body) = match self.exchange(&request, limit, deadline, &mut sent) {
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
            match pause {
                Some(pause)
                    if status == 429
                        && Instant::now() + Duration::from_secs_f64(*pause) <= deadline =>
                {
                    std::thread::sleep(Duration::from_secs_f64(*pause))
                }
                _ => return Err(fail(format!("HTTP {status}"))),
            }
        }
        unreachable!()
    }

    /// Calls a JSON-RPC method with the default timeout.
    pub fn send(&self, method: &str, params: Value) -> Result<Value, Fault> {
        self.call(
            method,
            params,
            RPC_TIMEOUT + BUSY_PAUSES.iter().sum::<f64>(),
        )
    }
}

impl Reader for Rpc {
    fn account(&self, address: &Pubkey) -> Result<Option<Account>, Error> {
        read_account(self, address)
    }

    fn rpc(&self, method: &str, params: Value) -> Result<Value, Error> {
        Ok(self.send(method, params)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_tls_and_refuses_other_endpoints() {
        tls();
        let profile = Profile {
            endpoint: Some("https://example.invalid"),
            ..crate::devnet()
        };
        let error = Rpc::new(profile).send("getSlot", json!([])).unwrap_err();
        assert_eq!(
            error.to_string(),
            "Solana RPC getSlot: unknown Basalt RPC endpoint"
        );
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
        let result = response(&mut connection, 100).map_err(|failure| match failure {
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
