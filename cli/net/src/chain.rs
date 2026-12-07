use crate::{
    at, Fault, Rpc, CONFIRM_TIMEOUT, EXPIRY_SLOTS, MAX_CU, POLL_INTERVAL, REMOTE_FIRST_POLL,
    REMOTE_POLL_INTERVAL, REMOTE_RESEND_INTERVAL, RESEND_INTERVAL,
};
use basalt_base::{Account, Error, Pubkey, Reader};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Map, Value};
use std::collections::HashSet;
use std::time::{Duration, Instant};

/// Builds a transaction from a blockhash, a compute-unit limit, a priority fee in lamports and whether to sign it; returns its bytes and its signature.
pub type Build<'a> = dyn FnMut(&[u8; 32], u64, u64, bool) -> Result<(Vec<u8>, String), Error> + 'a;

/// The commitment option every read uses.
pub fn commitment() -> Value {
    json!({"commitment": "confirmed"})
}

/// The failure value of a step that ran on a changed receipt.
pub fn receipt_race() -> Value {
    json!({"InstructionError": [0, "InvalidAccountData"]})
}

fn encode(data: &[u8]) -> String {
    STANDARD.encode(data)
}

fn invalid(text: &str) -> Error {
    Error::Invalid(text.into())
}

/// What an account read says of an account flagged executable.
pub const PROGRAM_ACCOUNT: &str = "a program account";

/// Reads an account; `None` if it does not exist.
pub fn read_account<R: Reader + ?Sized>(
    rpc: &R,
    address: &Pubkey,
) -> Result<Option<Account>, Error> {
    Ok(read_account_at(rpc, address)?.0)
}

/// Reads an account and the slot the answer describes; `None` if it does not exist.
pub fn read_account_at<R: Reader + ?Sized>(
    rpc: &R,
    address: &Pubkey,
) -> Result<(Option<Account>, Option<u64>), Error> {
    account_at(rpc, address, false)
}

/// Like `read_account_at`, always asked of the endpoint, never served from recent answers.
pub fn read_account_fresh_at<R: Reader + ?Sized>(
    rpc: &R,
    address: &Pubkey,
) -> Result<(Option<Account>, Option<u64>), Error> {
    account_at(rpc, address, true)
}

fn account_at<R: Reader + ?Sized>(
    rpc: &R,
    address: &Pubkey,
    fresh: bool,
) -> Result<(Option<Account>, Option<u64>), Error> {
    let read = || -> Result<(Option<Account>, Option<u64>), Error> {
        let options = json!({"commitment": "confirmed", "encoding": "base64"});
        let params = json!([address.to_string(), options]);
        let reply = if fresh {
            rpc.fresh("getAccountInfo", params)?
        } else {
            rpc.rpc("getAccountInfo", params)?
        };
        let slot = reply
            .get("context")
            .and_then(|context| context.get("slot"))
            .and_then(Value::as_u64);
        let account = at(&reply, "value")?;
        if account.is_null() {
            return Ok((None, slot));
        }
        let data = at(account, "data")?;
        let [encoded, encoding] = match data.as_array().map(Vec::as_slice) {
            Some([encoded, encoding]) => [encoded, encoding],
            _ => return Err(invalid("invalid account data")),
        };
        let (owner, balance) = (at(account, "owner")?, at(account, "lamports")?);
        let fields = || invalid("invalid account fields");
        if at(account, "executable")? == &json!(true) {
            return Err(invalid(PROGRAM_ACCOUNT));
        }
        if encoding != "base64"
            || !encoded.is_string()
            || at(account, "executable")? != &json!(false)
        {
            return Err(fields());
        }
        let owner: Pubkey = owner
            .as_str()
            .ok_or_else(fields)?
            .parse()
            .map_err(|_| fields())?;
        let lamports = balance.as_u64().ok_or_else(fields)?;
        let data = STANDARD
            .decode(encoded.as_str().unwrap_or_default())
            .map_err(|error| Error::Invalid(error.to_string()))?;
        Ok((
            Some(Account {
                owner,
                data,
                lamports,
            }),
            slot,
        ))
    };
    read().map_err(|error| match error {
        Error::Rpc(text) if text == crate::BEHIND => Error::Rpc(text),
        error => Error::Invalid(format!("could not read account {address}: {error}")),
    })
}

/// The latest blockhash at a commitment.
pub fn blockhash<R: Reader + ?Sized>(rpc: &R, commitment: &str) -> Result<[u8; 32], Error> {
    let latest = rpc.rpc("getLatestBlockhash", json!([{"commitment": commitment}]))?;
    latest
        .get("value")
        .and_then(|value| value.get("blockhash"))
        .and_then(Value::as_str)
        .and_then(|text| text.parse::<Pubkey>().ok())
        .map(|hash| hash.0)
        .ok_or_else(|| invalid("Could not read the latest block. Try again."))
}

/// The latest blockhash at a commitment and the last block height at which it is valid.
pub fn latest_block<R: Reader + ?Sized>(
    rpc: &R,
    commitment: &str,
) -> Result<([u8; 32], u64), Error> {
    let latest = rpc.rpc("getLatestBlockhash", json!([{"commitment": commitment}]))?;
    let value = latest.get("value");
    value
        .and_then(|value| value.get("blockhash"))
        .and_then(Value::as_str)
        .and_then(|text| text.parse::<Pubkey>().ok())
        .zip(
            value
                .and_then(|value| value.get("lastValidBlockHeight"))
                .and_then(Value::as_u64),
        )
        .map(|(hash, height)| (hash.0, height))
        .ok_or_else(|| invalid("Could not read the latest block. Try again."))
}

/// The confirmed slot and block height, read together.
pub fn slot_and_height<R: Reader + ?Sized>(rpc: &R) -> Result<(u64, u64), Error> {
    let info = rpc.rpc("getEpochInfo", json!([commitment()]))?;
    let field = |name| info.get(name).and_then(Value::as_u64);
    field("absoluteSlot")
        .zip(field("blockHeight"))
        .ok_or_else(|| invalid("Could not read the network clock. Try again."))
}

/// A node that has not seen the blockhash yet answers a null fee; the read is repeated this many times.
const FEE_READS: usize = 4;
const FEE_PAUSE: Duration = Duration::from_millis(400);

/// The base fee of one signature; `compile` turns a blockhash into the serialized empty message.
pub fn base_fee<R: Reader + ?Sized>(
    rpc: &R,
    compile: impl FnOnce(&[u8; 32]) -> Result<Vec<u8>, Error>,
) -> Result<u64, Error> {
    let message = encode(&compile(&blockhash(rpc, "confirmed")?)?);
    let mut left = FEE_READS;
    loop {
        let reply = rpc.rpc("getFeeForMessage", json!([message, commitment()]))?;
        let value = at(&reply, "value")?;
        left -= 1;
        if value.is_null() && left > 0 {
            std::thread::sleep(FEE_PAUSE);
            continue;
        }
        return match value.as_u64() {
            Some(value) if value > 0 => Ok(value),
            _ => Err(invalid("Could not read the network fee. Try again.")),
        };
    }
}

/// The lamports held by the fee address.
pub fn fee_balance<R: Reader + ?Sized>(rpc: &R, payer: &Pubkey) -> Result<u64, Error> {
    let reply = rpc.rpc("getBalance", json!([payer.to_string(), commitment()]))?;
    at(&reply, "value")?
        .as_u64()
        .ok_or_else(|| invalid("Could not read the fee address balance. Try again."))
}

/// The priority fee in lamports for a compute-unit limit and a price in micro-lamports.
pub fn priority(limit: u64, microlamports: u64) -> Result<u64, Error> {
    u64::try_from((limit as u128 * microlamports as u128).div_ceil(1_000_000))
        .map_err(|_| invalid("The priority fee is too large."))
}

/// Simulates an unsigned transaction and returns the compute-unit limit to send it with.
pub fn simulate(
    rpc: &Rpc,
    unsigned: &[u8],
    options: &Map<String, Value>,
    label: &str,
    receipt: Option<(&Pubkey, &[u8])>,
) -> Result<u64, Fault> {
    let mut options = options.clone();
    if let Some((address, _)) = receipt {
        options.insert(
            "accounts".into(),
            json!({"addresses": [address.to_string()], "encoding": "base64"}),
        );
    }
    options.insert("encoding".into(), json!("base64"));
    let reply = rpc.send("simulateTransaction", json!([encode(unsigned), options]))?;
    let value = at(&reply, "value")?;
    let err = at(value, "err")?;
    if !err.is_null() {
        return Err(Fault::Refused {
            text: format!("The network refused {label}. Check balances and run the command again."),
            failure: err.clone(),
        });
    }
    if let Some((_, expected)) = receipt {
        let account = match at(value, "accounts")? {
            Value::Array(list) if list.len() == 1 => &list[0],
            Value::Array(list) if list.is_empty() => {
                return Err(invalid("not enough values to unpack (expected 1, got 0)").into())
            }
            Value::Array(_) => return Err(invalid("too many values to unpack (expected 1)").into()),
            _ => return Err(invalid("cannot unpack non-iterable object").into()),
        };
        let encoded = account
            .get("data")
            .and_then(Value::as_array)
            .and_then(|data| data.first())
            .and_then(Value::as_str);
        if !account.is_null() && encoded.is_none() {
            return Err(invalid("Could not read the network response.").into());
        }
        let data = match encoded {
            Some(text) => STANDARD
                .decode(text)
                .map_err(|error| Error::Invalid(error.to_string()))?,
            None => Vec::new(),
        };
        if account.is_null() || data[..data.len().min(65)] != *expected {
            return Err(Fault::Refused {
                text: "The pending send changed. Check its first step before retrying.".into(),
                failure: receipt_race(),
            });
        }
    }
    match at(value, "unitsConsumed")?.as_u64() {
        Some(used) if used > 0 && used <= MAX_CU => {
            Ok(MAX_CU.min(used + 500.max(used.div_ceil(20))))
        }
        _ => Err(Error::Invalid(format!(
            "Could not estimate the cost of {label}. Try again."
        ))
        .into()),
    }
}

/// Simulates a call at top level on the current state, before anything is signed.
pub fn dry_run(rpc: &Rpc, unsigned: &[u8]) -> Result<(), Fault> {
    let options = json!({"sigVerify": false, "replaceRecentBlockhash": true, "commitment": "confirmed", "encoding": "base64"});
    let reply = rpc.send("simulateTransaction", json!([encode(unsigned), options]))?;
    let err = at(at(&reply, "value")?, "err")?;
    if !err.is_null() {
        return Err(Fault::Refused {
            text: "This transfer is refused by the token or asset program. Nothing was sent."
                .into(),
            failure: err.clone(),
        });
    }
    Ok(())
}

/// The failure of a send whose outcome cannot be known.
pub fn unknown(label: &str, signatures: &[String]) -> Fault {
    Fault::Other(Error::Rpc(format!(
        "Outcome unknown for {label}. Check {} before retrying.",
        signatures.join(" and ")
    )))
}

/// Sends a signed transaction once and returns its signature.
pub fn broadcast(
    rpc: &Rpc,
    wire: &[u8],
    signature: &str,
    label: &str,
    options: &Map<String, Value>,
) -> Result<String, Fault> {
    let lost = || unknown(label, &[signature.to_string()]);
    let mut sent: Map<String, Value> = options
        .iter()
        .filter(|(key, _)| *key != "commitment")
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect();
    sent.insert(
        "preflightCommitment".into(),
        options.get("commitment").cloned().ok_or_else(lost)?,
    );
    sent.insert("encoding".into(), json!("base64"));
    sent.insert("maxRetries".into(), json!(0));
    let wire = encode(wire);
    match rpc.send("sendTransaction", json!([wire, sent])) {
        Ok(answer) if answer == json!(signature) => {}
        Ok(_) | Err(Fault::Other(_)) | Err(Fault::Refused { .. }) => return Err(lost()),
        Err(Fault::Rpc {
            code, data, posts, ..
        }) => {
            let failure = data.as_ref().and_then(|data| data.get("err"));
            let refused = code == Some(-32002) && failure.is_some();
            let behind = code == Some(-32016) && sent.contains_key("minContextSlot");
            if !(refused || behind) {
                return Err(lost());
            }
            let seen = rpc
                .send("getSignatureStatuses", json!([[signature]]))
                .ok()
                .and_then(|reply| reply.get("value")?.get(0).map(|value| !value.is_null()));
            match seen {
                None => return Err(lost()),
                Some(false) if posts > 1 => return Err(lost()),
                Some(false) if refused => {
                    return Err(Fault::Refused {
                        text: format!("The network refused {label} before submission. Try again."),
                        failure: failure.cloned().unwrap_or_default(),
                    })
                }
                Some(false) => {
                    return Err(Fault::Refused {
                        text: format!("The network was behind during {label}. Try again."),
                        failure: receipt_race(),
                    })
                }
                Some(true) => {}
            }
        }
    }
    rpc.sent.borrow_mut().insert(signature.to_string(), wire);
    rpc.last_sent.set(Some(Instant::now()));
    Ok(signature.to_string())
}

/// Submits again, in order, the transactions the network has not seen. The same bytes cannot run twice.
pub fn resend(rpc: &Rpc, signatures: &[String], deadline: Instant) {
    for signature in signatures {
        let remaining = deadline
            .saturating_duration_since(Instant::now())
            .as_secs_f64();
        let wire = rpc.sent.borrow().get(signature).cloned();
        if let Some(wire) = wire.filter(|_| remaining > RESEND_INTERVAL) {
            let options = json!({"skipPreflight": true, "preflightCommitment": "confirmed", "encoding": "base64", "maxRetries": 0});
            let _ = rpc.call(
                "sendTransaction",
                json!([wire, options]),
                remaining - RESEND_INTERVAL,
            );
            rpc.last_sent.set(Some(Instant::now()));
        }
    }
}

/// Options of one step send.
#[derive(Clone, Debug)]
pub struct Step<'a> {
    pub commitment: &'a str,
    pub min_slot: Option<u64>,
    pub receipt: Option<(Pubkey, Vec<u8>)>,
    pub blockhash: Option<[u8; 32]>,
    pub limit: Option<u64>,
}

impl Default for Step<'_> {
    fn default() -> Self {
        Step {
            commitment: "confirmed",
            min_slot: None,
            receipt: None,
            blockhash: None,
            limit: None,
        }
    }
}

/// Simulates a step unless its limit is fixed, then signs and sends it.
pub fn send_step(
    rpc: &Rpc,
    label: &str,
    build: &mut Build,
    price: u64,
    step: Step,
) -> Result<String, Fault> {
    let blockhash = match step.blockhash {
        Some(blockhash) => blockhash,
        None => blockhash(rpc, step.commitment)?,
    };
    let mut options = Map::new();
    options.insert("commitment".into(), json!(step.commitment));
    if let Some(slot) = step.min_slot {
        options.insert("minContextSlot".into(), json!(slot));
    }
    let limit = match step.limit {
        Some(limit) => {
            options.insert("skipPreflight".into(), json!(true));
            limit
        }
        None => {
            let (probe, _) = build(&blockhash, MAX_CU, 0, false)?;
            let receipt = step
                .receipt
                .as_ref()
                .map(|(address, data)| (address, data.as_slice()));
            match simulate(rpc, &probe, &options, label, receipt) {
                Err(Fault::Rpc {
                    code: Some(-32016), ..
                }) if step.min_slot.is_some() => {
                    return Err(Fault::Refused {
                        text: format!("The network was behind during {label}. Try again."),
                        failure: receipt_race(),
                    })
                }
                other => other?,
            }
        }
    };
    let (wire, signature) = build(&blockhash, limit, priority(limit, price)?, true)?;
    broadcast(rpc, &wire, &signature, label, &options)
}

/// Waits until every signature is confirmed (or processed), resending the unseen ones.
pub fn wait(rpc: &Rpc, signatures: &[String], processed: bool) -> Result<Vec<Value>, Fault> {
    let deadline = Instant::now() + Duration::from_secs_f64(CONFIRM_TIMEOUT);
    let remote = rpc.paced().is_some();
    let (interval, every) = if remote {
        (REMOTE_POLL_INTERVAL, REMOTE_RESEND_INTERVAL)
    } else {
        (POLL_INTERVAL, RESEND_INTERVAL)
    };
    if let Some(sent) = rpc.last_sent.get().filter(|_| remote) {
        let first = sent + Duration::from_secs_f64(REMOTE_FIRST_POLL);
        std::thread::sleep(
            first
                .min(deadline)
                .saturating_duration_since(Instant::now()),
        );
    }
    let mut resend_at = Instant::now() + Duration::from_secs_f64(every);
    let mut turn = 0;
    let ready: &[&str] = if processed {
        &["processed", "confirmed", "finalized"]
    } else {
        &["confirmed", "finalized"]
    };
    let statuses = ["processed", "confirmed", "finalized"];
    let mut run = || -> Result<Vec<Value>, Fault> {
        loop {
            let remaining = deadline
                .saturating_duration_since(Instant::now())
                .as_secs_f64();
            if remaining <= 0.0 {
                return Err(invalid("confirmation timed out").into());
            }
            let reply = rpc.call("getSignatureStatuses", json!([signatures]), remaining)?;
            let values = match at(&reply, "value")? {
                Value::Array(values) if values.len() == signatures.len() => values.clone(),
                _ => return Err(invalid("invalid RPC signature status list").into()),
            };
            for value in values.iter().filter(|value| !value.is_null()) {
                let status = at(value, "confirmationStatus")?;
                if !statuses.iter().any(|name| status == name)
                    || at(value, "slot")?.as_u64().is_none()
                    || value.get("err").is_none()
                {
                    return Err(invalid("invalid RPC signature status").into());
                }
            }
            if values.iter().all(|value| {
                ready
                    .iter()
                    .any(|name| value["confirmationStatus"] == *name)
            }) {
                if let Some(slot) = values
                    .iter()
                    .filter(|value| value["confirmationStatus"] != "processed")
                    .filter_map(|value| value["slot"].as_u64())
                    .max()
                {
                    rpc.confirmed_in(slot);
                }
                return Ok(values);
            }
            if Instant::now() >= resend_at {
                let unseen: Vec<String> = signatures
                    .iter()
                    .zip(&values)
                    .filter(|(_, value)| value.is_null())
                    .map(|(signature, _)| signature.clone())
                    .collect();
                if remote && !unseen.is_empty() {
                    resend(rpc, &unseen[turn % unseen.len()..][..1], deadline);
                    turn += 1;
                } else {
                    resend(rpc, &unseen, deadline);
                }
                resend_at = Instant::now() + Duration::from_secs_f64(every);
            }
            let left = deadline.saturating_duration_since(Instant::now());
            std::thread::sleep(left.min(Duration::from_secs_f64(interval)));
        }
    };
    run().map_err(|_| unknown("submission", signatures))
}

fn capitalize(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first
            .to_uppercase()
            .chain(chars.flat_map(char::to_lowercase))
            .collect(),
        None => String::new(),
    }
}

/// Waits for one transaction and refuses if it failed.
pub fn confirmed(rpc: &Rpc, signature: &str, label: &str) -> Result<(), Fault> {
    let status = wait(rpc, &[signature.to_string()], false)?.remove(0);
    if !status["err"].is_null() {
        return Err(Fault::Refused {
            text: format!(
                "{} failed. Check {signature} before retrying.",
                capitalize(label)
            ),
            failure: status["err"].clone(),
        });
    }
    Ok(())
}

/// Sends one step and waits for its confirmation.
pub fn submit(rpc: &Rpc, label: &str, build: &mut Build, price: u64) -> Result<String, Fault> {
    let signature = send_step(rpc, label, build, price, Step::default())?;
    confirmed(rpc, &signature, label)?;
    Ok(signature)
}

/// A client for a profile, or the given one.
pub fn connect(profile: &crate::Profile) -> Rpc {
    Rpc::new(profile.clone())
}

/// A client whose cluster and program are checked, with the program address.
pub fn open(profile: &crate::Profile) -> Result<(Rpc, Pubkey), Error> {
    let rpc = connect(profile);
    crate::verify(&rpc, profile)?;
    Ok((rpc, profile.program))
}

/// The rent-exempt minimum for an account of `space` bytes.
pub fn minimum_balance<R: Reader + ?Sized>(rpc: &R, space: u64) -> Result<u64, Error> {
    rpc.rpc(
        "getMinimumBalanceForRentExemption",
        json!([space, commitment()]),
    )?
    .as_u64()
    .ok_or_else(|| invalid("invalid RPC rent-exempt minimum"))
}

/// The current confirmed slot.
pub fn current_slot<R: Reader + ?Sized>(rpc: &R) -> Result<u64, Error> {
    rpc.rpc("getSlot", json!([commitment()]))?
        .as_u64()
        .filter(|slot| *slot < u64::MAX - EXPIRY_SLOTS + 1)
        .ok_or_else(|| invalid("Could not read the network clock. Try again."))
}

/// Refuses when the request can no longer land before its last slot.
pub fn check_expiry<R: Reader + ?Sized>(rpc: &R, expiry: u64) -> Result<(), Error> {
    if expiry <= current_slot(rpc)? {
        return Err(Error::Invalid(format!(
            "This request can no longer land before its last slot {expiry}. Run the command again."
        )));
    }
    Ok(())
}

/// The lamports the confirmed transaction moved to an account, or `None` if it is not served.
pub fn settled<R: Reader + ?Sized>(
    rpc: &R,
    signature: &str,
    account: &Pubkey,
    fee_payer: bool,
) -> Option<u64> {
    let options =
        json!({"commitment": "confirmed", "encoding": "json", "maxSupportedTransactionVersion": 1});
    let tx = rpc
        .rpc("getTransaction", json!([signature, options]))
        .ok()?;
    let meta = tx.get("meta")?;
    let (before, after) = (
        meta.get("preBalances")?.as_array()?,
        meta.get("postBalances")?.as_array()?,
    );
    let listed = tx
        .get("transaction")?
        .get("message")?
        .get("accountKeys")?
        .as_array()?;
    let keys = listed
        .iter()
        .map(|key| key.as_str()?.parse::<Pubkey>().ok())
        .collect::<Option<Vec<Pubkey>>>()?;
    let first = tx
        .get("transaction")?
        .get("signatures")?
        .as_array()?
        .first();
    let fee = meta.get("fee")?;
    if first != Some(&json!(signature))
        || !meta.get("err")?.is_null()
        || keys.iter().collect::<HashSet<_>>().len() != keys.len()
        || before.len() != after.len()
        || before.len() < keys.len()
        || !before
            .iter()
            .chain(after)
            .chain([fee])
            .all(|value| value.as_u64().is_some())
    {
        return None;
    }
    let index = keys.iter().position(|key| key == account)?;
    let fee = if fee_payer && index == 0 {
        fee.as_u64()? as i128
    } else {
        0
    };
    let change = after[index].as_u64()? as i128 - before[index].as_u64()? as i128 + fee;
    u64::try_from(change).ok()
}
