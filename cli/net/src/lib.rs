//! Network access for the Basalt client: RPC transport, profiles, send and confirm.

mod chain;
mod transport;

pub use chain::*;
pub use transport::Rpc;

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
pub const REMOTE_POLL_INTERVAL: f64 = 0.3;
/// Pauses, in seconds, after each HTTP 429 answer.
pub const BUSY_PAUSES: [f64; 4] = [0.5, 1.0, 2.0, 4.0];
/// Seconds between resends of an unseen transaction.
pub const RESEND_INTERVAL: f64 = 1.2;
/// Step 2 waits for step 1 to be processed instead of confirmed.
pub const PIPELINE: bool = true;
/// Sends the three steps back to back when no priority fee or prior deposit applies.
pub const BURST: bool = true;
/// Compute-unit limits of steps 2 and 3 in a burst.
pub const BURST_LIMITS: (u64, u64) = (450_000, 700_000);
/// Command shown to take back a deposit.
pub const RECLAIM: &str = "./basalt reclaim";
/// Genesis hash of devnet.
pub const DEVNET_GENESIS: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
/// Owner of deployed programs.
pub const UPGRADEABLE_LOADER: &str = "BPFLoaderUpgradeab1e11111111111111111111111";
const DEVNET_PROGRAM: &str = "ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u";
const DEVNET_ENDPOINT: &str = "https://api.devnet.solana.com";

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

/// A network identity: signing domain, program, fee-key variable, genesis and endpoint.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Profile {
    pub domain: [u8; 32],
    pub program: Pubkey,
    pub payer_env: &'static str,
    pub genesis: Option<&'static str>,
    pub endpoint: Option<&'static str>,
}

/// The local validator profile.
pub fn local() -> Profile {
    Profile {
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
        domain: DEVNET_GENESIS.parse::<Pubkey>().unwrap().0,
        program: DEVNET_PROGRAM.parse().unwrap(),
        payer_env: "BASALT_DEVNET_FEE_PAYER",
        genesis: Some(DEVNET_GENESIS),
        endpoint: Some(DEVNET_ENDPOINT),
    }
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
        return Err(Error::Invalid(
            "Connected to a different network than expected. Check --local or --devnet.".into(),
        ));
    }
    Ok(())
}

/// Checks the cluster and executable identities before signing.
pub fn verify<R: Reader + ?Sized>(rpc: &R, profile: &Profile) -> Result<(), Error> {
    verify_genesis(rpc, profile)?;
    let address = profile.program.to_string();
    let config = json!({"commitment": "confirmed", "encoding": "base64", "dataSlice": {"offset": 0, "length": 0}});
    let result = rpc.rpc("getAccountInfo", json!([address, config]))?;
    let account = result.get("value");
    let fine = matches!(account, Some(Value::Object(account))
        if account.get("executable") == Some(&Value::Bool(true))
            && account.get("owner") == Some(&json!(UPGRADEABLE_LOADER)));
    if !fine {
        return Err(Error::Invalid(format!(
            "Basalt is unavailable at {address} on this network. Check the deployment."
        )));
    }
    Ok(())
}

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
