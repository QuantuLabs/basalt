use crate::{chain::read_account, py_json, py_repr, Fault, Profile, BUSY_PAUSES, RPC_TIMEOUT};
use basalt_base::{Account, Error, Pubkey, Reader};
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

const DEVNET_HOST: &str = "api.devnet.solana.com";

trait Stream: Read + Write {
    fn tcp(&self) -> &TcpStream;
}

impl Stream for TcpStream {
    fn tcp(&self) -> &TcpStream {
        self
    }
}

impl Stream for StreamOwned<ClientConnection, TcpStream> {
    fn tcp(&self) -> &TcpStream {
        &self.sock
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

fn connect(host: &str, port: u16, timeout: Duration) -> io::Result<TcpStream> {
    let mut last = io::Error::new(io::ErrorKind::NotFound, "no address");
    for address in (host, port).to_socket_addrs()? {
        match TcpStream::connect_timeout(&address, timeout) {
            Ok(stream) => {
                stream.set_nodelay(true)?;
                return Ok(stream);
            }
            Err(error) => last = error,
        }
    }
    Err(last)
}

fn read_line(connection: &mut Connection) -> Result<String, Failure> {
    let mut line = Vec::new();
    connection
        .by_ref()
        .take(65537)
        .read_until(b'\n', &mut line)
        .map_err(io)?;
    if line.len() > 65536 {
        return Err(Failure::Io(
            "got more than 65536 bytes when reading header line".into(),
        ));
    }
    Ok(String::from_utf8_lossy(&line).into_owned())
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
    let line = read_line(connection)?;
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
    loop {
        let header = read_line(connection)?;
        let header = header.trim_end_matches(['\r', '\n']);
        if header.is_empty() {
            break;
        }
        let Some((name, value)) = header.split_once(':') else {
            continue;
        };
        let value = value.trim();
        match name.trim().to_ascii_lowercase().as_str() {
            "content-length" => length = value.parse::<usize>().ok(),
            "transfer-encoding" => chunked = value.eq_ignore_ascii_case("chunked"),
            "connection" => keep = !value.eq_ignore_ascii_case("close"),
            _ => {}
        }
    }
    let mut body = Vec::new();
    if chunked {
        loop {
            let size = read_line(connection)?;
            let size = size.split(';').next().unwrap_or("").trim();
            let size = usize::from_str_radix(size, 16)
                .map_err(|_| Failure::Io("IncompleteRead".into()))?;
            if size == 0 {
                while !read_line(connection)?.trim_end().is_empty() {}
                break;
            }
            read_exact_or(connection, size, &mut body)?;
            read_line(connection)?;
            if body.len() > limit {
                return Ok((status, body, false));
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

    fn open(&self, timeout: Duration) -> Result<Result<Connection, Failure>, Failure> {
        let stream: Box<dyn Stream> = match self.profile.endpoint {
            None => {
                let port = local_port()?;
                match connect("127.0.0.1", port, timeout) {
                    Ok(stream) => Box::new(stream),
                    Err(error) => return Ok(Err(io(error))),
                }
            }
            Some("https://api.devnet.solana.com") => {
                let stream = match connect(DEVNET_HOST, 443, timeout) {
                    Ok(stream) => stream,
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
            let timeout = remaining.min(Duration::from_secs_f64(RPC_TIMEOUT));
            let held = self.connection.borrow_mut().take();
            let host = self.host()?;
            *sent += 1;
            let result = (|| {
                let mut connection = match held {
                    Some(connection) => connection,
                    None => self.open(timeout)??,
                };
                let request = format!(
                    "POST / HTTP/1.1\r\nHost: {host}\r\nAccept-Encoding: identity\r\nContent-Length: {}\r\nContent-Type: application/json\r\n\r\n{body}",
                    body.len()
                );
                let per_call = |connection: &Connection| -> Result<(), Failure> {
                    let left = deadline.saturating_duration_since(Instant::now());
                    let wait = timeout.min(left).max(Duration::from_millis(1));
                    connection
                        .get_ref()
                        .tcp()
                        .set_read_timeout(Some(wait))
                        .map_err(io)?;
                    connection
                        .get_ref()
                        .tcp()
                        .set_write_timeout(Some(wait))
                        .map_err(io)
                };
                per_call(&connection)?;
                connection
                    .get_mut()
                    .write_all(request.as_bytes())
                    .map_err(io)?;
                connection.get_mut().flush().map_err(io)?;
                per_call(&connection)?;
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
}
