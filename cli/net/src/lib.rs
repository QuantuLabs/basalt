//! Network access for the Basalt client: RPC transport, profiles, send and confirm.

mod chain;
pub mod pace;
mod transport;

pub use chain::*;
pub use transport::{forget, on_long_wait, Rpc, BEHIND_PAUSE, BEHIND_READS, BUSY_WAIT, BUSY_WAITS};

use basalt_base::{Error, Pubkey, Reader};
use core::fmt;
use serde_json::{json, Value};

/// Seconds one HTTP exchange may take.
pub const RPC_TIMEOUT: f64 = 5.0;
/// Seconds to wait for a confirmation.
pub const CONFIRM_TIMEOUT: f64 = 30.0;
/// Slots a request stays valid by default.
pub const EXPIRY_SLOTS: u64 = 150;
/// Highest compute-unit limit of a transaction.
pub const MAX_CU: u64 = 1_400_000;
/// Seconds between status polls on a local validator.
pub const POLL_INTERVAL: f64 = 0.1;
/// Seconds between status polls on a remote cluster.
pub const REMOTE_POLL_INTERVAL: f64 = 1.2;
/// Seconds from the last send to the first status poll on a remote cluster.
pub const REMOTE_FIRST_POLL: f64 = 0.8;
/// Seconds between resends of an unseen transaction.
pub const RESEND_INTERVAL: f64 = 1.2;
/// Seconds between two resends on a remote cluster, one transaction at a time.
pub const REMOTE_RESEND_INTERVAL: f64 = 1.0;
/// Step 2 waits for step 1 to be processed instead of confirmed.
pub const PIPELINE: bool = true;
/// Sends the three steps back to back when no priority fee or prior deposit applies.
pub const BURST: bool = true;
/// Compute-unit limits of steps 2 and 3 in a burst.
pub const BURST_LIMITS: (u64, u64) = (450_000, 700_000);
/// Command shown to take back a deposit.
pub const RECLAIM: &str = "basalt reclaim";
/// Genesis hash of devnet.
pub const DEVNET_GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
/// Owner of deployed programs.
pub const UPGRADEABLE_LOADER: &str = "BPFLoaderUpgradeab1e11111111111111111111111";
/// Genesis hash of mainnet-beta.
pub const MAINNET_GENESIS: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
const PROGRAM: &str = "ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u";
/// Program id on mainnet.
pub const MAINNET_PROGRAM: &str = "BASALLukwuXwv7d2iNsg1DeC6wmooo5GuoUfLzuRdQrz";
const DEVNET_ENDPOINT: &str = "https://api.devnet.solana.com";
const MAINNET_ENDPOINT: &str = "https://api.mainnet.solana.com";
/// SHA-256 and length of the program bytes this client sends to on mainnet.
pub const ACCEPTED: [(&str, usize); 1] = [(
    "9dc0552dfb41222ea37b3099f5aef7e264db2657b33ee0992d120b682969caf6",
    36_144,
)];
/// Shown when the program is not deployed on mainnet.
pub const MAINNET_ABSENT: &str =
    "Basalt is not on mainnet yet. Use basalt --network devnet for test SOL.";
/// Shown when the mainnet program differs from the accepted bytes.
pub const MAINNET_OTHER: &str =
    "The Basalt program on mainnet is not the one this version knows. Update Basalt before sending.";

/// How the three steps of a send are timed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timing {
    /// All three steps sent back to back.
    Burst,
    /// Step 2 sent once step 1 is processed.
    Pipeline,
    /// Each step sent once the previous one is confirmed.
    Sequential,
}

/// The timing mode of a send, from its priority fee and whether a deposit is already held.
pub fn timing(price: u64, owned: bool) -> Timing {
    if BURST && price == 0 && !owned {
        Timing::Burst
    } else if PIPELINE {
        Timing::Pipeline
    } else {
        Timing::Sequential
    }
}

/// A network identity: name, signing domain, program, fee-key variable, genesis and endpoint.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Profile {
    pub name: &'static str,
    pub domain: [u8; 32],
    pub program: Pubkey,
    pub payer_env: &'static str,
    pub genesis: Option<&'static str>,
    pub endpoint: Option<String>,
}

impl Profile {
    /// This profile on another endpoint; `https://` only, `http://` only for 127.0.0.1 or localhost.
    pub fn with_endpoint(mut self, url: &str) -> Result<Profile, Error> {
        endpoint_parts(url)?;
        self.endpoint = Some(url.to_string());
        Ok(self)
    }

    /// The host of a chosen endpoint other than the public one.
    pub fn custom_host(&self) -> Option<String> {
        let public = match self.name {
            "mainnet" => MAINNET_ENDPOINT,
            _ => DEVNET_ENDPOINT,
        };
        let url = self.endpoint.as_deref().filter(|url| *url != public)?;
        endpoint_parts(url).ok().map(|parts| parts.1)
    }
}

/// Scheme is TLS, host, port and path of an endpoint URL; refused with a text that never repeats the URL.
pub fn endpoint_parts(url: &str) -> Result<(bool, String, u16, String), Error> {
    let refused = || {
        Error::Invalid("Use an https:// endpoint (http:// only for 127.0.0.1 or localhost).".into())
    };
    let (tls, rest) = if let Some(rest) = url.strip_prefix("https://") {
        (true, rest)
    } else if let Some(rest) = url.strip_prefix("http://") {
        (false, rest)
    } else {
        return Err(refused());
    };
    let cut = rest.find(['/', '?']).unwrap_or(rest.len());
    let (authority, path) = rest.split_at(cut);
    let path = match path {
        "" => "/".to_string(),
        p if p.starts_with('?') => format!("/{p}"),
        p => p.to_string(),
    };
    let (host, port) = match authority.rsplit_once(':') {
        Some((host, port)) => (
            host,
            port.parse::<u16>()
                .ok()
                .filter(|p| *p > 0)
                .ok_or_else(refused)?,
        ),
        None => (authority, if tls { 443 } else { 80 }),
    };
    let fine = !host.is_empty()
        && !authority.contains('@')
        && host
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
        && !path
            .bytes()
            .any(|b| b.is_ascii_whitespace() || b.is_ascii_control());
    if !fine || (!tls && !matches!(host, "127.0.0.1" | "localhost")) {
        return Err(refused());
    }
    Ok((tls, host.to_ascii_lowercase(), port, path))
}

/// The local validator profile.
pub fn local() -> Profile {
    Profile {
        name: "local",
        domain: [0x42; 32],
        program: Pubkey([0x60; 32]),
        payer_env: "PQS_LOCAL_FEE_PAYER",
        genesis: None,
        endpoint: None,
    }
}

/// The devnet profile.
pub fn devnet() -> Profile {
    Profile {
        name: "devnet",
        domain: DEVNET_GENESIS.parse::<Pubkey>().unwrap().0,
        program: PROGRAM.parse().unwrap(),
        payer_env: "BASALT_DEVNET_FEE_PAYER",
        genesis: Some(DEVNET_GENESIS),
        endpoint: Some(DEVNET_ENDPOINT.into()),
    }
}

/// The mainnet-beta profile.
pub fn mainnet() -> Profile {
    Profile {
        name: "mainnet",
        domain: MAINNET_GENESIS.parse::<Pubkey>().unwrap().0,
        program: MAINNET_PROGRAM.parse().unwrap(),
        payer_env: "BASALT_MAINNET_FEE_PAYER",
        genesis: Some(MAINNET_GENESIS),
        endpoint: Some(MAINNET_ENDPOINT.into()),
    }
}

/// The text a genesis mismatch gives for this profile.
pub fn not_this_network(profile: &Profile) -> String {
    match profile.genesis {
        Some(_) => format!("This endpoint is not {}.", profile.name),
        None => "Connected to a different network than expected. Check --local or --devnet.".into(),
    }
}

/// The ProgramData account of the mainnet or devnet program.
pub fn program_data(profile: &Profile) -> Option<Pubkey> {
    let address = match profile.name {
        "mainnet" => "DCrcnVQtEHboVGU6EL6NKCXuxMcas47w7Jkt1sZeg4wZ",
        "devnet" => "Akw4cpLz19jFuBLtfDMtGeEr7q7QtymXS4FiTtcv351a",
        _ => return None,
    };
    address.parse().ok()
}

/// On mainnet, refuses a send unless the program's bytes match an accepted digest, whichever loader holds them; other networks pass.
pub fn program_check<R: Reader + ?Sized>(rpc: &R, profile: &Profile) -> Result<(), Error> {
    if profile.name != "mainnet" {
        return Ok(());
    }
    verify_genesis(rpc, profile)?;
    let absent = || Error::Refused(MAINNET_ABSENT.into());
    let (_, _, data) = raw_account(rpc, &profile.program)?.ok_or_else(absent)?;
    let code = if data.len() == 36 && data[..4] == [2, 0, 0, 0] {
        let stored = Pubkey(data[4..36].try_into().unwrap());
        match raw_account(rpc, &stored)? {
            Some((_, _, bytes)) if bytes.len() >= 45 && bytes[..4] == [3, 0, 0, 0] => {
                bytes[45..].to_vec()
            }
            _ => return Err(absent()),
        }
    } else {
        data.get(48..).ok_or_else(absent)?.to_vec()
    };
    if accepted(&code) {
        Ok(())
    } else {
        Err(Error::Refused(MAINNET_OTHER.into()))
    }
}

/// Whether program bytes, with trailing zero padding, match an accepted digest.
pub fn accepted(bytes: &[u8]) -> bool {
    use sha2::{Digest, Sha256};
    ACCEPTED.iter().any(|(digest, len)| {
        bytes.len() >= *len
            && bytes[*len..].iter().all(|b| *b == 0)
            && hex(&Sha256::digest(&bytes[..*len])) == *digest
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn raw_account<R: Reader + ?Sized>(
    rpc: &R,
    address: &Pubkey,
) -> Result<Option<(String, bool, Vec<u8>)>, Error> {
    use base64::{engine::general_purpose::STANDARD, Engine};
    let options = json!({"commitment": "confirmed", "encoding": "base64"});
    let reply = rpc.fresh("getAccountInfo", json!([address.to_string(), options]))?;
    let account = at(&reply, "value")?;
    if account.is_null() {
        return Ok(None);
    }
    let invalid = || Error::Invalid("invalid account data".into());
    let owner = at(account, "owner")?.as_str().ok_or_else(invalid)?;
    let executable = at(account, "executable")?.as_bool().ok_or_else(invalid)?;
    let data = at(account, "data")?;
    let encoded = match (data.get(0).and_then(Value::as_str), data.get(1)) {
        (Some(encoded), Some(label))
            if label == "base64" && data.as_array().map(Vec::len) == Some(2) =>
        {
            encoded
        }
        _ => return Err(invalid()),
    };
    let data = STANDARD.decode(encoded).map_err(|_| invalid())?;
    Ok(Some((owner.to_string(), executable, data)))
}

/// Refuses a cluster whose genesis hash differs from the profile's.
pub fn verify_genesis<R: Reader + ?Sized>(rpc: &R, profile: &Profile) -> Result<(), Error> {
    let genesis = match profile.genesis {
        Some(genesis) => genesis.to_string(),
        None => std::env::var("PQS_LOCAL_GENESIS").unwrap_or_default(),
    };
    if genesis.is_empty() {
        return Err(Error::Invalid(
            "Set PQS_LOCAL_GENESIS to your local validator's genesis hash.".into(),
        ));
    }
    if rpc.rpc("getGenesisHash", json!([]))? != Value::String(genesis) {
        return Err(Error::Invalid(not_this_network(profile)));
    }
    Ok(())
}

/// Checks the cluster, and outside mainnet that an account exists at the program address, before signing.
pub fn verify<R: Reader + ?Sized>(rpc: &R, profile: &Profile) -> Result<(), Error> {
    verify_genesis(rpc, profile)?;
    if profile.name == "mainnet" {
        return Ok(());
    }
    let address = profile.program.to_string();
    let config = json!({"commitment": "confirmed", "encoding": "base64", "dataSlice": {"offset": 0, "length": 0}});
    let result = rpc.rpc("getAccountInfo", json!([address, config]))?;
    let account = result.get("value");
    if !matches!(account, Some(Value::Object(_))) {
        return Err(Error::Invalid(format!(
            "Basalt is unavailable at {address} on this network. Check the deployment."
        )));
    }
    Ok(())
}

/// The refusal of a read still older than the latest confirmation this process saw.
pub const BEHIND: &str = "The endpoint has not caught up yet: run basalt assets in a moment.";

/// A failure that keeps what the Python client's exception carried.
#[derive(Clone, Debug, PartialEq)]
pub enum Fault {
    /// The RPC answered with an error object, after `posts` posts of the request.
    Rpc {
        text: String,
        code: Option<i64>,
        data: Option<Value>,
        posts: usize,
    },
    /// The network refused the transaction; `failure` is its error value.
    Refused { text: String, failure: Value },
    /// Any other failure.
    Other(Error),
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Rpc { text, .. } | Fault::Refused { text, .. } => f.write_str(text),
            Fault::Other(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl std::error::Error for Fault {}

impl From<Error> for Fault {
    fn from(error: Error) -> Self {
        Fault::Other(error)
    }
}

impl From<Fault> for Error {
    fn from(fault: Fault) -> Self {
        match fault {
            Fault::Rpc { text, .. } => Error::Rpc(text),
            Fault::Refused { text, .. } => Error::Refused(text),
            Fault::Other(error) => error,
        }
    }
}

/// The value at `key`, failing with the text Python gives for `value[key]`.
pub(crate) fn at<'a>(value: &'a Value, key: &str) -> Result<&'a Value, Error> {
    match value {
        Value::Object(map) => map
            .get(key)
            .ok_or_else(|| Error::Invalid(py_repr(&json!(key)))),
        Value::Array(_) => Err(Error::Invalid(
            "list indices must be integers or slices, not str".into(),
        )),
        Value::String(_) => Err(Error::Invalid(
            "string indices must be integers, not 'str'".into(),
        )),
        other => Err(Error::Invalid(format!(
            "'{}' object is not subscriptable",
            type_name(other)
        ))),
    }
}

fn type_name(value: &Value) -> &'static str {
    match value {
        Value::Null => "NoneType",
        Value::Bool(_) => "bool",
        Value::Number(n) if n.is_f64() => "float",
        Value::Number(_) => "int",
        Value::String(_) => "str",
        Value::Array(_) => "list",
        Value::Object(_) => "dict",
    }
}

/// The JSON text Python's `json.dumps` writes for a value.
pub fn py_json(value: &Value) -> String {
    let mut out = String::new();
    write_json(value, &mut out);
    out
}

fn write_json(value: &Value, out: &mut String) {
    match value {
        Value::String(text) => {
            out.push('"');
            for unit in text.encode_utf16() {
                match unit {
                    0x22 => out.push_str("\\\""),
                    0x5c => out.push_str("\\\\"),
                    0x0a => out.push_str("\\n"),
                    0x0d => out.push_str("\\r"),
                    0x09 => out.push_str("\\t"),
                    0x08 => out.push_str("\\b"),
                    0x0c => out.push_str("\\f"),
                    0x20..=0x7e => out.push(unit as u8 as char),
                    _ => out.push_str(&format!("\\u{unit:04x}")),
                }
            }
            out.push('"');
        }
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_json(item, out);
            }
            out.push(']');
        }
        Value::Object(map) => {
            out.push('{');
            for (i, (key, item)) in map.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_json(&Value::String(key.clone()), out);
                out.push_str(": ");
                write_json(item, out);
            }
            out.push('}');
        }
        other => out.push_str(&other.to_string()),
    }
}

/// The text Python's `repr` gives for a decoded JSON value.
pub fn py_repr(value: &Value) -> String {
    match value {
        Value::Null => "None".into(),
        Value::Bool(true) => "True".into(),
        Value::Bool(false) => "False".into(),
        Value::Number(n) => n.to_string(),
        Value::String(text) => {
            let quote = if text.contains('\'') && !text.contains('"') {
                '"'
            } else {
                '\''
            };
            let mut out = String::from(quote);
            for c in text.chars() {
                match c {
                    '\\' => out.push_str("\\\\"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\t' => out.push_str("\\t"),
                    c if c == quote => {
                        out.push('\\');
                        out.push(c);
                    }
                    c if (c as u32) < 0x20 || (0x7f..0xa1).contains(&(c as u32)) => {
                        out.push_str(&format!("\\x{:02x}", c as u32))
                    }
                    c => out.push(c),
                }
            }
            out.push(quote);
            out
        }
        Value::Array(items) => {
            let parts: Vec<String> = items.iter().map(py_repr).collect();
            format!("[{}]", parts.join(", "))
        }
        Value::Object(map) => {
            let parts: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}: {}", py_repr(&json!(k)), py_repr(v)))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use basalt_base::Account;
    use base64::{engine::general_purpose::STANDARD, Engine};

    struct Recorded(Vec<Value>);

    impl Reader for Recorded {
        fn account(&self, _: &Pubkey) -> Result<Option<Account>, Error> {
            unreachable!()
        }
        fn rpc(&self, method: &str, params: Value) -> Result<Value, Error> {
            if method == "getGenesisHash" {
                let devnet = self.0.iter().any(|a| a["genesis"] == DEVNET_GENESIS);
                return Ok(json!(if devnet {
                    DEVNET_GENESIS
                } else {
                    MAINNET_GENESIS
                }));
            }
            assert_eq!(method, "getAccountInfo");
            let address = params[0].as_str().unwrap();
            let found = self.0.iter().find(|a| a["address"] == address);
            Ok(json!({"value": found.map(|a| a["value"].clone())}))
        }
    }

    struct Behind;

    impl Reader for Behind {
        fn account(&self, _: &Pubkey) -> Result<Option<Account>, Error> {
            unreachable!()
        }
        fn rpc(&self, _: &str, _: Value) -> Result<Value, Error> {
            Err(Error::Rpc(BEHIND.into()))
        }
    }

    #[test]
    fn a_read_behind_stays_behind() {
        for read in [read_account_at, read_account_fresh_at] {
            assert_eq!(
                read(&Behind, &Pubkey([1; 32])).unwrap_err(),
                Error::Rpc(BEHIND.into())
            );
        }
    }

    fn loader_account(address: &str, data: &[u8], executable: bool) -> Value {
        json!({"address": address, "value": {"owner": UPGRADEABLE_LOADER, "executable": executable, "lamports": 1,
            "data": [STANDARD.encode(data), "base64"]}})
    }

    fn deployed(program: &[u8]) -> Recorded {
        deployed_at(program, program_data(&mainnet()).unwrap(), [true, false])
    }

    fn deployed_at(program: &[u8], data_address: Pubkey, executable: [bool; 2]) -> Recorded {
        let mut header = vec![2, 0, 0, 0];
        header.extend(data_address.0);
        let mut data = vec![3, 0, 0, 0];
        data.extend([0; 41]);
        data.extend(program);
        data.extend([0; 300]);
        Recorded(vec![
            loader_account(MAINNET_PROGRAM, &header, executable[0]),
            loader_account(&data_address.to_string(), &data, executable[1]),
        ])
    }

    #[test]
    fn mainnet_program_absent_accepted_other() {
        let profile = mainnet();
        let absent = program_check(&Recorded(vec![]), &profile).unwrap_err();
        assert_eq!(absent, Error::Refused(MAINNET_ABSENT.into()));
        let program = include_bytes!("../tests/accepted_program.so");
        assert_eq!(program_check(&deployed(program), &profile), Ok(()));
        let mut other = program.to_vec();
        other[100] ^= 1;
        let refused = program_check(&deployed(&other), &profile).unwrap_err();
        assert_eq!(refused, Error::Refused(MAINNET_OTHER.into()));
        let devnet_program = json!({"genesis": DEVNET_GENESIS, "address": devnet().program.to_string(), "value": {}});
        assert_eq!(
            program_check(&Recorded(vec![devnet_program]), &devnet()),
            Ok(())
        );
        let pinned = program_data(&profile).unwrap();
        for (address, executable) in [
            (Pubkey([7; 32]), [true, false]),
            (pinned, [false, false]),
            (pinned, [true, true]),
        ] {
            let checked = program_check(&deployed_at(program, address, executable), &profile);
            assert_eq!(checked, Ok(()));
        }
        let mut v4 = vec![0; 48];
        v4.extend(program);
        let moved = |code: &[u8]| {
            let mut account = loader_account(MAINNET_PROGRAM, code, false);
            account["value"]["owner"] = json!("LoaderV411111111111111111111111111111111111");
            Recorded(vec![account])
        };
        assert_eq!(program_check(&moved(&v4), &profile), Ok(()));
        v4[148] ^= 1;
        assert_eq!(
            program_check(&moved(&v4), &profile),
            Err(Error::Refused(MAINNET_OTHER.into()))
        );
        assert_eq!(
            program_check(&moved(&[0; 40]), &profile),
            Err(Error::Refused(MAINNET_ABSENT.into()))
        );
    }
}
