//! The send pipeline replayed against the Python client's recorded flows: requests, timing rules and texts; the wallet requests are synthetic bytes the program never runs.

use basalt_base::{AccountMeta, Error, Instruction, Pubkey};
use basalt_flow::*;
use basalt_net::{local, Rpc};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::SigningKey;
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::{Arc, Mutex, OnceLock};

const VECTORS: &str = include_str!("vectors/flows.json");

fn blob(label: &str, n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for k in 0..n.div_ceil(32) as u32 {
        let mut hasher = Sha256::new();
        hasher.update(b"basalt-flow");
        hasher.update(label.as_bytes());
        hasher.update(k.to_le_bytes());
        out.extend_from_slice(&hasher.finalize());
    }
    out.truncate(n);
    out
}

fn hex(data: &[u8]) -> String {
    data.iter().map(|b| format!("{b:02x}")).collect()
}

fn shrink(value: &Value) -> Value {
    match value {
        Value::Object(map) => {
            Value::Object(map.iter().map(|(k, v)| (k.clone(), shrink(v))).collect())
        }
        Value::Array(list) => Value::Array(list.iter().map(shrink).collect()),
        Value::String(text) if text.len() > 128 => {
            json!(format!("sha256:{}", hex(&Sha256::digest(text.as_bytes()))))
        }
        other => other.clone(),
    }
}

#[derive(Default)]
struct State {
    script: Map<String, Value>,
    log: Vec<Value>,
    folder: Option<std::path::PathBuf>,
    stops: Vec<Value>,
}

fn write_pending(folder: &std::path::Path, vault: &str, fields: &Value) {
    let path = folder.join(format!("pending-{vault}"));
    std::fs::write(
        &path,
        format!(
            "wallet={vault}\nnetwork=local\nrequest={}\nlast_slot={}\nlast_block_height={}\n",
            fields["request"], fields["last_slot"], fields["last_block_height"]
        ),
    )
    .unwrap();
    #[cfg(unix)]
    std::fs::set_permissions(&path, std::os::unix::fs::PermissionsExt::from_mode(0o600)).unwrap();
}

#[cfg(unix)]
fn set_mode(folder: &std::path::Path, mode: u32) {
    std::fs::set_permissions(folder, std::os::unix::fs::PermissionsExt::from_mode(mode)).unwrap();
}

fn answer(
    script: &mut Map<String, Value>,
    request: &Value,
    folder: Option<&std::path::Path>,
) -> (u16, Option<Value>, bool) {
    let mut method = request["method"].as_str().unwrap();
    let params = &request["params"];
    if method == "getSignatureStatuses"
        && params.as_array().is_some_and(|list| list.len() > 1)
        && script.contains_key("getSignatureStatuses+history")
    {
        method = "getSignatureStatuses+history";
    }
    let queue = script
        .get_mut(method)
        .and_then(Value::as_array_mut)
        .unwrap_or_else(|| panic!("unscripted {method}"));
    let entry = if queue.len() > 1 {
        queue.remove(0)
    } else {
        queue[0].clone()
    };
    let stop = entry.get("stop").is_some();
    if let Some(status) = entry.get("http") {
        return (status.as_u64().unwrap() as u16, None, stop);
    }
    if entry.get("close_folder").is_some() {
        #[cfg(unix)]
        set_mode(folder.unwrap(), 0o500);
    }
    if let Some(fields) = entry.get("pending_file") {
        write_pending(folder.unwrap(), &fixed().vault.to_string(), fields);
    }
    if entry.get("rent").is_some() {
        return (
            200,
            Some(json!({"result": (128 + params[0].as_u64().unwrap()) * 6960})),
            stop,
        );
    }
    if entry.get("echo").is_some() {
        let tx = STANDARD.decode(params[0].as_str().unwrap()).unwrap();
        return (
            200,
            Some(json!({"result": bs58::encode(&tx[tx.len() - 64..]).into_string()})),
            stop,
        );
    }
    if let Some(error) = entry.get("error") {
        return (200, Some(json!({"error": error})), stop);
    }
    (200, Some(json!({"result": entry["result"]})), stop)
}

fn serve(stream: TcpStream, state: Arc<Mutex<State>>) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut stream = stream;
    loop {
        let mut length = 0;
        loop {
            let mut line = String::new();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                return;
            }
            if line == "\r\n" {
                break;
            }
            if let Some((name, value)) = line.split_once(':') {
                if name.eq_ignore_ascii_case("content-length") {
                    length = value.trim().parse().unwrap();
                }
            }
        }
        let mut body = vec![0; length];
        reader.read_exact(&mut body).unwrap();
        let request: Value = serde_json::from_slice(&body).unwrap();
        let (status, reply) = {
            let mut state = state.lock().unwrap();
            state
                .log
                .push(json!({"sha256": hex(&Sha256::digest(&body)), "body": shrink(&request)}));
            let folder = state.folder.clone();
            let (status, reply, stop) = answer(&mut state.script, &request, folder.as_deref());
            if stop {
                state.stops.push(json!(basalt_flow::stop::text()));
            }
            (status, reply)
        };
        let data = match reply {
            Some(Value::Object(mut map)) => {
                let mut out = Map::new();
                out.insert("jsonrpc".into(), json!("2.0"));
                out.insert("id".into(), json!(1));
                out.append(&mut map);
                serde_json::to_vec(&out).unwrap()
            }
            _ => Vec::new(),
        };
        let head = format!(
            "HTTP/1.1 {status} X\r\nContent-Length: {}\r\n\r\n",
            data.len()
        );
        if stream
            .write_all(head.as_bytes())
            .and_then(|_| stream.write_all(&data))
            .is_err()
        {
            return;
        }
    }
}

fn stub() -> Arc<Mutex<State>> {
    static STUB: OnceLock<Arc<Mutex<State>>> = OnceLock::new();
    STUB.get_or_init(|| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        std::env::set_var(
            "PQS_LOCAL_PORT",
            listener.local_addr().unwrap().port().to_string(),
        );
        let state = Arc::new(Mutex::new(State::default()));
        let shared = state.clone();
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let state = shared.clone();
                std::thread::spawn(move || serve(stream, state));
            }
        });
        state
    })
    .clone()
}

struct Fixed {
    program: Pubkey,
    domain: [u8; 32],
    key: [u8; 32],
    payer: SigningKey,
    vault: Pubkey,
    recipient: Pubkey,
    proof: Vec<u8>,
}

fn fixed() -> Fixed {
    let program = local().program;
    let domain = [0x42; 32];
    let key: [u8; 32] = blob("pq", 32).try_into().unwrap();
    let (vault, _) =
        Pubkey::find_program_address(&[b"quantu-keep-v1", &domain, &key], &program).unwrap();
    Fixed {
        program,
        domain,
        key,
        payer: SigningKey::from_bytes(&blob("payer", 32).try_into().unwrap()),
        vault,
        recipient: Pubkey(blob("recipient", 32).try_into().unwrap()),
        proof: blob("proof", 7856),
    }
}

fn outcome(result: Result<Value, Error>) -> Value {
    match result {
        Ok(value) => json!({"ok": value}),
        Err(error) => {
            json!({"error": error.to_string(), "refused": matches!(error, Error::Refused(_))})
        }
    }
}

fn reads(rpc: &Rpc, f: &Fixed) -> Result<Value, Error> {
    let stored = stored_vault(rpc, &f.program, &f.vault)?;
    let mut out = json!({"stored": {"balance": stored.balance, "nonce": stored.nonce, "size": stored.size,
                                    "head": hex(&stored.head), "expiry": stored.expiry}});
    out["fee_budget"] = Value::Object(fee_budget(
        rpc,
        &Pubkey(f.payer.verifying_key().to_bytes()),
    )?);
    out["sol_balance"] = sol_balance(rpc, &stored)?;
    let text = |result: Result<(), Error>| result.err().map(|error| error.to_string());
    let mut payee = Vec::new();
    for (recipient, amount) in [
        (f.vault, 1),
        (f.recipient, 1_000_000),
        (f.recipient, 10),
        (f.recipient, 5),
        (f.recipient, 1),
        (f.recipient, 1),
    ] {
        payee.push(
            match payee_cost(rpc, &f.vault, &f.program, &recipient, amount) {
                Ok(value) => json!(value),
                Err(error) => json!(error.to_string()),
            },
        );
    }
    out["payee"] = json!(payee);
    let mut spendable: Vec<Option<String>> = [0, 1, 1_000_000_000]
        .iter()
        .map(|amount| text(check_spendable(rpc, &stored, *amount, None)))
        .collect();
    out["fee_funds"] = json!([(5, 5), (4, 5), (0, 1234567)]
        .iter()
        .map(|(b, m)| text(check_fee_funds(*b, *m)))
        .collect::<Vec<_>>());
    let empty = Vault {
        balance: 0,
        nonce: 0,
        size: 0,
        ..stored
    };
    for size in [None, Some(121)] {
        spendable.push(text(check_spendable(rpc, &empty, 1, size)));
    }
    out["spendable"] = json!(spendable);
    out["stored_missing"] = json!(stored_vault(rpc, &f.program, &f.vault)
        .unwrap_err()
        .to_string());
    Ok(out)
}

fn run(case: &Value, f: &Fixed) -> (Value, Vec<Value>) {
    let rpc = Rpc::new(local());
    let mut events = Vec::new();
    let result = match case["kind"].as_str().unwrap() {
        "relay" => (|| {
            let mut wallet = vault_state(&rpc, &f.program, &f.domain, &f.key, &f.vault)?;
            if case["name"] == "last_nonce" {
                wallet = Vault {
                    nonce: u64::MAX,
                    size: 81,
                    head: [0; 32],
                    expiry: 0,
                    ..wallet
                };
            }
            let nonce = wallet.nonce;
            let (vault, recipient) = (f.vault, f.recipient);
            let mut build =
                |address: &Pubkey, expiry: u64| -> Result<(Vec<Instruction>, Vec<u8>), Error> {
                    let mut data = vec![1];
                    for word in [12345, nonce, expiry] {
                        data.extend_from_slice(&u64::to_le_bytes(word));
                    }
                    let meta = |pubkey, is_writable| AccountMeta {
                        pubkey,
                        is_signer: false,
                        is_writable,
                    };
                    let ix = Instruction {
                        program_id: f.program,
                        accounts: vec![
                            meta(vault, true),
                            meta(recipient, true),
                            meta(*address, false),
                        ],
                        data,
                    };
                    Ok((
                        vec![ix],
                        [&b"request"[..], &nonce.to_le_bytes(), &expiry.to_le_bytes()].concat(),
                    ))
                };
            let mut sign = |request: &[u8]| -> Result<([u8; 32], Vec<u8>), Error> {
                Ok((Sha256::digest(request).into(), f.proof.clone()))
            };
            let log = std::cell::RefCell::new(Vec::new());
            let mut approve = |cost: &Map<String, Value>| -> Result<(), Error> {
                log.borrow_mut().push(json!({"approve": cost}));
                Ok(())
            };
            let mut progress = |text: &str| log.borrow_mut().push(json!({"progress": text}));
            let result = relay_timed(
                &rpc,
                &f.program,
                &wallet,
                &f.payer,
                &mut build,
                &mut sign,
                &mut approve,
                &mut progress,
                case["price"].as_u64().unwrap(),
                case["expiry"].as_u64(),
                case["new_account_rent"].as_u64().unwrap(),
                case["pipeline"].as_bool().unwrap(),
                case["burst"].as_bool().unwrap(),
            );
            events = log.into_inner();
            result
        })(),
        "reclaim" => {
            let mut approve = |cost: &Map<String, Value>| -> Result<(), Error> {
                events.push(json!({"approve": cost}));
                Ok(())
            };
            reclaim(
                &rpc,
                &f.program,
                &f.payer,
                &f.vault,
                case["nonce"].as_u64().unwrap(),
                &mut approve,
                case["price"].as_u64().unwrap(),
            )
        }
        _ => reads(&rpc, f),
    };
    (outcome(result), events)
}

fn normalize(log: &[Value], hang: bool) -> Vec<Value> {
    let start = if hang {
        let at = |method: &str| {
            log.iter()
                .position(|entry| entry["body"]["method"] == method)
        };
        at("getSignatureStatuses")
            .or_else(|| at("getEpochInfo"))
            .unwrap()
    } else {
        log.len()
    };
    let mut tail: Vec<Value> = log[start..].to_vec();
    tail.sort_by_key(|entry| entry["sha256"].as_str().unwrap().to_string());
    tail.dedup();
    [&log[..start], &tail[..]].concat()
}

/// Whether a case closes its folder to writes, which only Unix file modes can do here.
fn needs_folder_modes(case: &Value) -> bool {
    case["folder_closed"] == true || case["script"].to_string().contains("\"close_folder\"")
}

#[test]
fn flows_match_the_python_client() {
    let state = stub();
    let f = fixed();
    let cases: Vec<Value> = serde_json::from_str(VECTORS).unwrap();
    let only = std::env::var("FLOW_CASES").ok();
    let mut checked = 0;
    for case in &cases {
        let name = case["name"].as_str().unwrap();
        if only
            .as_ref()
            .is_some_and(|only| !only.split(',').any(|n| n == name))
        {
            continue;
        }
        if cfg!(not(unix)) && needs_folder_modes(case) {
            continue;
        }
        {
            let mut state = state.lock().unwrap();
            state.script = case["script"].as_object().unwrap().clone();
            state.log.clear();
            state.stops.clear();
        }
        basalt_net::forget();
        let folder = case["pending"].as_object().map(|pending| {
            let folder =
                std::env::temp_dir().join(format!("basalt-flow-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&folder);
            std::fs::create_dir_all(&folder).unwrap();
            if !pending.is_empty() {
                write_pending(&folder, &f.vault.to_string(), &case["pending"]);
            }
            #[cfg(unix)]
            if case["folder_closed"] == true {
                set_mode(&folder, 0o500);
            }
            pending::pending_in(&folder, "local");
            folder
        });
        state.lock().unwrap().folder = folder.clone();
        let (mut result, events) = run(case, &f);
        if let Some(folder) = folder {
            #[cfg(unix)]
            set_mode(&folder, 0o700);
            if let Some(text) = result["error"].as_str() {
                let shown = text
                    .replace(&folder.display().to_string(), "{FOLDER}")
                    .replace("{FOLDER}\\", "{FOLDER}/");
                result["error"] = json!(shown);
            }
            let mut left: Vec<String> = std::fs::read_dir(&folder)
                .unwrap()
                .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            left.sort();
            result["pending_left"] = json!(left);
            std::fs::remove_dir_all(&folder).unwrap();
            pending::pending_off();
        }
        let log = state.lock().unwrap().log.clone();
        let hang = case["hang"] == true;
        let (got, want) = (
            normalize(&log, hang),
            normalize(case["requests"].as_array().unwrap(), hang),
        );
        for (index, (got, want)) in got.iter().zip(&want).enumerate() {
            assert_eq!(got, want, "{name}: request {index}");
        }
        assert_eq!(got.len(), want.len(), "{name}: request count");
        assert_eq!(
            events,
            case["events"].as_array().unwrap().clone(),
            "{name}: events"
        );
        let mut expected = match case.get("ok") {
            Some(ok) => json!({"ok": ok}),
            None => json!({
                "error": case["error"].as_str().unwrap().replace("./basalt", "basalt"),
                "refused": case["refused"]
            }),
        };
        if let Some(left) = case.get("pending_left") {
            expected["pending_left"] = left.clone();
        }
        if let Some(stops) = case.get("stops") {
            let stops = stops.to_string().replace("./basalt", "basalt");
            expected["stops"] = serde_json::from_str(&stops).unwrap();
            result["stops"] = json!(std::mem::take(&mut state.lock().unwrap().stops));
        }
        assert_eq!(result, expected, "{name}: result");
        checked += 1;
    }
    assert!(checked > 0);
    eprintln!("{checked} flows match");
}
