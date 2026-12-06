use basalt_base::{Error, Pubkey};
use basalt_net::*;
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Map, Value};
use std::collections::{BTreeSet, HashMap};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

type Log = Arc<Mutex<Vec<(usize, String)>>>;
type Script = Arc<Mutex<HashMap<String, Vec<Value>>>>;

struct Stub {
    port: u16,
    log: Log,
    stop: Arc<AtomicBool>,
    thread: Option<std::thread::JoinHandle<()>>,
}

fn handle(mut conn: TcpStream, index: usize, port: u16, log: Log, script: Script) {
    conn.set_read_timeout(Some(Duration::from_secs(60)))
        .unwrap();
    let mut data = Vec::new();
    let mut buf = [0u8; 65536];
    loop {
        let split = loop {
            if let Some(at) = data.windows(4).position(|w| w == b"\r\n\r\n") {
                break at;
            }
            match conn.read(&mut buf) {
                Ok(0) | Err(_) => return,
                Ok(n) => data.extend_from_slice(&buf[..n]),
            }
        };
        let head = String::from_utf8(data[..split].to_vec()).unwrap();
        let length: usize = head
            .lines()
            .find_map(|l| {
                l.to_ascii_lowercase()
                    .strip_prefix("content-length:")
                    .map(|v| v.trim().parse().unwrap())
            })
            .unwrap();
        while data.len() < split + 4 + length {
            let n = conn.read(&mut buf).unwrap();
            data.extend_from_slice(&buf[..n]);
        }
        let body: Vec<u8> = data[split + 4..split + 4 + length].to_vec();
        let raw = String::from_utf8(data[..split + 4 + length].to_vec())
            .unwrap()
            .replace(&format!(":{port}\r\n"), ":PORT\r\n");
        data.drain(..split + 4 + length);
        log.lock().unwrap().push((index, raw));
        let method = serde_json::from_slice::<Value>(&body).unwrap()["method"]
            .as_str()
            .unwrap()
            .to_string();
        let step = {
            let mut script = script.lock().unwrap();
            let queue = script.get_mut(&method).unwrap();
            if queue.len() > 1 {
                queue.remove(0)
            } else {
                queue[0].clone()
            }
        };
        if step.get("drop").is_some() {
            return;
        }
        let text = match &step["body"] {
            Value::String(text) => text.clone(),
            other => py_json(other),
        };
        let retry = step["retry_after"]
            .as_str()
            .map_or(String::new(), |s| format!("Retry-After: {s}\r\n"));
        let reply = format!(
            "HTTP/1.1 {} X\r\n{retry}Content-Type: application/json\r\nContent-Length: {}\r\n\r\n{text}",
            step["status"],
            text.len()
        );
        if conn.write_all(reply.as_bytes()).is_err() {
            return;
        }
    }
}

impl Stub {
    fn start(script: &Value) -> Stub {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let port = listener.local_addr().unwrap().port();
        let script: Script = Arc::new(Mutex::new(
            script
                .as_object()
                .unwrap()
                .iter()
                .map(|(k, v)| (k.clone(), v.as_array().unwrap().clone()))
                .collect(),
        ));
        let log: Log = Arc::default();
        let stop = Arc::new(AtomicBool::new(false));
        let (log2, stop2) = (log.clone(), stop.clone());
        let thread = std::thread::spawn(move || {
            let mut index = 0;
            while !stop2.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((conn, _)) => {
                        conn.set_nonblocking(false).unwrap();
                        let (log, script) = (log2.clone(), script.clone());
                        std::thread::spawn(move || handle(conn, index, port, log, script));
                        index += 1;
                    }
                    Err(_) => std::thread::sleep(Duration::from_millis(2)),
                }
            }
        });
        Stub {
            port,
            log,
            stop,
            thread: Some(thread),
        }
    }
}

impl Drop for Stub {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        self.thread.take().unwrap().join().unwrap();
    }
}

type Outcome = Result<Value, (String, String, Value)>;

fn from_fault(fault: Fault) -> (String, String, Value) {
    match fault {
        Fault::Refused { text, failure } => ("Refused".into(), text, failure),
        Fault::Rpc {
            text, code, posts, ..
        } => ("RPCError".into(), text, json!([code, posts])),
        Fault::Other(error) => from_error(error),
    }
}

fn from_error(error: Error) -> (String, String, Value) {
    match error {
        Error::Refused(text) => ("Refused".into(), text, Value::Null),
        Error::Rpc(text) | Error::Invalid(text) => ("Other".into(), text, Value::Null),
    }
}

fn fault<T: Into<Value>>(result: Result<T, Fault>) -> Outcome {
    result.map(Into::into).map_err(from_fault)
}

fn error<T: Into<Value>>(result: Result<T, Error>) -> Outcome {
    result.map(Into::into).map_err(from_error)
}

fn bytes(value: &Value) -> Vec<u8> {
    STANDARD.decode(value.as_str().unwrap()).unwrap()
}

fn key(value: &Value) -> Pubkey {
    value.as_str().unwrap().parse().unwrap()
}

fn map(value: &Value) -> Map<String, Value> {
    value.as_object().unwrap().clone()
}

fn strings(value: &Value) -> Vec<String> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect()
}

fn run(vector: &Value) -> Outcome {
    let args = &vector["args"];
    let builds = vector["builds"].as_array().unwrap().clone();
    let rpc = connect(&local());
    let mut build = move |hash: &[u8; 32], limit: u64, priority: u64, signed: bool| {
        let hash = Pubkey(*hash).to_string();
        let found = builds
            .iter()
            .find(|b| b["blockhash"] == hash && b["limit"] == limit && b["priority"] == priority)
            .unwrap_or_else(|| panic!("no build for {hash} {limit} {priority}"));
        let wire = if signed {
            &found["signed"]
        } else {
            &found["unsigned"]
        };
        Ok((
            bytes(wire),
            found["signature"].as_str().unwrap().to_string(),
        ))
    };
    let builds = vector["builds"].as_array().unwrap().clone();
    match vector["fn"].as_str().unwrap() {
        "rpc" => fault(rpc.send(args["method"].as_str().unwrap(), args["params"].clone())),
        "rpc_twice" => {
            let (method, params) = (args["method"].as_str().unwrap(), &args["params"]);
            fault(rpc.send(method, params.clone()).and_then(|a| Ok(json!([a, rpc.send(method, params.clone())?]))))
        }
        "read_account" => error(read_account(&rpc, &key(&args["address"])).map(|account| match account {
            Some(a) => json!({"owner": a.owner.to_string(), "data": STANDARD.encode(a.data), "lamports": a.lamports}),
            None => Value::Null,
        })),
        "blockhash" => error(blockhash(&rpc, args["commitment"].as_str().unwrap()).map(|h| Pubkey(h).to_string())),
        "base_fee" => error(base_fee(&rpc, |hash| {
            let hash = Pubkey(*hash).to_string();
            let found = builds.iter().find(|b| b["blockhash"] == hash && b["limit"].is_null()).unwrap();
            Ok(bytes(&found["message"]))
        })),
        "fee_balance" => error(fee_balance(&rpc, &key(&args["payer"]))),
        "minimum_balance" => error(minimum_balance(&rpc, args["space"].as_u64().unwrap())),
        "current_slot" => error(current_slot(&rpc)),
        "check_expiry" => error(check_expiry(&rpc, args["expiry"].as_u64().unwrap()).map(|_| Value::Null)),
        "simulate" => {
            let receipt = (!args["receipt"].is_null()).then(|| (key(&args["receipt"][0]), bytes(&args["receipt"][1])));
            let receipt = receipt.as_ref().map(|(a, d)| (a, d.as_slice()));
            let label = args["label"].as_str().unwrap();
            fault(simulate(&rpc, &bytes(&args["unsigned"]), &map(&args["options"]), label, receipt))
        }
        "dry_run" => fault(dry_run(&rpc, &bytes(&args["unsigned"])).map(|_| Value::Null)),
        "broadcast" | "broadcast_wait" => {
            let (signature, label) = (args["signature"].as_str().unwrap(), args["label"].as_str().unwrap());
            let sent = broadcast(&rpc, &bytes(&args["wire"]), signature, label, &map(&args["options"]));
            if vector["fn"] == "broadcast" {
                return fault(sent);
            }
            fault(sent.and_then(|signature| wait(&rpc, &[signature], false)))
        }
        "submit" => fault(submit(&rpc, args["label"].as_str().unwrap(), &mut build, args["price"].as_u64().unwrap())),
        "wait" => fault(wait(&rpc, &strings(&args["signatures"]), args["processed"].as_bool().unwrap())),
        "settled" => Ok(settled(
            &rpc,
            args["signature"].as_str().unwrap(),
            &key(&args["account"]),
            args["fee_payer"].as_bool().unwrap(),
        )
        .into()),
        "verify" => {
            match args["genesis"].as_str() {
                Some(genesis) => std::env::set_var("PQS_LOCAL_GENESIS", genesis),
                None => std::env::remove_var("PQS_LOCAL_GENESIS"),
            }
            let result = error(verify(&rpc, &local()).map(|_| Value::Null));
            std::env::remove_var("PQS_LOCAL_GENESIS");
            result
        }
        other => panic!("unknown function {other}"),
    }
}

fn expected(outcome: &Value) -> Outcome {
    if let Some(value) = outcome.get("ok") {
        return Ok(value.clone());
    }
    let error = &outcome["error"];
    let text = error["text"].as_str().unwrap().to_string();
    match error["kind"].as_str().unwrap() {
        "Refused" => Err(("Refused".into(), text, error["failure"].clone())),
        "RPCError" => Err((
            "RPCError".into(),
            text,
            json!([error["code"], error["posts"]]),
        )),
        _ => Err(("Other".into(), text, Value::Null)),
    }
}

#[test]
fn replays_the_python_exchanges() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors");
    let mut names: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    names.sort();
    let filter = std::env::var("VECTOR").unwrap_or_default();
    let mut checked = 0;
    for path in names
        .iter()
        .filter(|p| p.to_string_lossy().contains(&filter))
    {
        let vector: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let name = vector["name"].as_str().unwrap();
        let stub = Stub::start(&vector["script"]);
        std::env::set_var("PQS_LOCAL_PORT", stub.port.to_string());
        basalt_net::forget();
        let started = Instant::now();
        let outcome = run(&vector);
        let log = stub.log.lock().unwrap().clone();
        drop(stub);
        assert_eq!(outcome, expected(&vector["outcome"]), "{name}: outcome");
        if vector["exact"] == true {
            let want: Vec<(usize, String)> =
                serde_json::from_value(vector["requests"].clone()).unwrap();
            assert_eq!(log, want, "{name}: requests");
        } else {
            let want: BTreeSet<String> =
                serde_json::from_value(vector["requests"].clone()).unwrap();
            let got: BTreeSet<String> = log.into_iter().map(|(_, raw)| raw).collect();
            assert_eq!(got, want, "{name}: requests");
        }
        eprintln!("{name}: ok in {:.2}s", started.elapsed().as_secs_f64());
        checked += 1;
    }
    assert!(checked > 0);
}

#[test]
fn texts_match_python() {
    assert_eq!(
        py_repr(&json!({"a": [1, true, null], "b": "it's"})),
        "{'a': [1, True, None], 'b': \"it's\"}"
    );
    assert_eq!(timing(0, false), Timing::Burst);
    assert_eq!(timing(1, false), Timing::Pipeline);
    assert_eq!(timing(0, true), Timing::Pipeline);
    assert_eq!(priority(1_400_000, 3_000_000), Ok(4_200_000));
    assert!(priority(1_400_000, u64::MAX).is_err());
    assert_eq!(devnet().domain, DEVNET_GENESIS.parse::<Pubkey>().unwrap().0);
}
