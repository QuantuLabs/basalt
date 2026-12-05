use basalt_base::{AccountMeta, Error, Instruction, Pubkey};
use basalt_wire::*;
use serde_json::Value;
use sha2::{Digest, Sha256};

fn load(name: &str) -> Vec<Value> {
    let path = format!("{}/tests/vectors/{name}", env!("CARGO_MANIFEST_DIR"));
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn blob(index: u64, n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for k in 0..n.div_ceil(32) as u32 {
        let mut h = Sha256::new();
        h.update(b"basalt-wire");
        h.update(index.to_le_bytes());
        h.update(k.to_le_bytes());
        out.extend_from_slice(&h.finalize());
    }
    out.truncate(n);
    out
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn text(v: &Value) -> String {
    let s = v.as_str().unwrap();
    if let Some(rest) = s.strip_prefix('#') {
        let (i, n) = rest.split_once('.').unwrap();
        hex(&blob(i.parse().unwrap(), n.parse().unwrap()))
    } else if let Some(i) = s.strip_prefix('$') {
        Pubkey(blob(i.parse().unwrap(), 32).try_into().unwrap()).to_string()
    } else {
        s.to_string()
    }
}

fn bytes(v: &Value) -> Vec<u8> {
    let s = text(v);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn b32(v: &Value) -> [u8; 32] {
    bytes(v).try_into().unwrap()
}

fn key(v: &Value) -> Pubkey {
    text(v).parse().unwrap()
}

fn num(v: &Value) -> u64 {
    v.as_u64().unwrap()
}

fn same_bytes(expected: &Value, actual: &[u8]) {
    let e = expected.as_str().unwrap();
    match e.strip_prefix("sha256:") {
        Some(h) => assert_eq!(h, hex(&Sha256::digest(actual))),
        None => assert_eq!(text(expected), hex(actual)),
    }
}

fn ix(v: &Value) -> Instruction {
    Instruction {
        program_id: key(&v["program"]),
        data: bytes(&v["data"]),
        accounts: v["accounts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| AccountMeta {
                pubkey: key(&a[0]),
                is_signer: a[1].as_bool().unwrap(),
                is_writable: a[2].as_bool().unwrap(),
            })
            .collect(),
    }
}

fn check<T: PartialEq + std::fmt::Debug>(
    case: &Value,
    actual: Result<T, Error>,
    expected: impl Fn(&Value) -> T,
) {
    match (&case["error"], actual) {
        (Value::Null, Ok(value)) => assert_eq!(value, expected(&case["ok"]), "{case}"),
        (kind, Err(error)) => {
            let got = match &error {
                Error::Invalid(_) => "invalid",
                Error::Refused(_) => "refused",
                Error::Rpc(_) => "rpc",
            };
            assert_eq!(
                (kind.as_str().unwrap(), text(&case["text"])),
                (got, error.to_string()),
                "{case}"
            );
        }
        (_, Ok(value)) => panic!("expected refusal, got {value:?}: {case}"),
    }
}

#[test]
fn parsing() {
    let cases = load("parse.json");
    assert!(cases.len() > 300);
    for case in &cases {
        let value = case.get("value").map(text).unwrap_or_default();
        let decimals = case.get("decimals").map(|d| num(d) as u8).unwrap_or(0);
        match case["fn"].as_str().unwrap() {
            "hex32" => check(case, hex32(&value), b32),
            "recipient_address" => check(case, recipient_address(&value), b32),
            "uint64" => check(case, uint64(&value), num),
            "positive_amount" => check(case, positive_amount(&value), num),
            "payment" => check(case, payment(&value), |v| (b32(&v[0]), num(&v[1]))),
            "send_amount" => check(
                case,
                send_amount(&value, decimals, case["raw"].as_bool().unwrap()),
                num,
            ),
            "display_amount" => assert_eq!(
                display_amount(num(&case["amount"]), decimals),
                text(&case["ok"])
            ),
            "describe_token" => assert_eq!(
                describe_token(num(&case["amount"]), decimals),
                text(&case["ok"])
            ),
            "describe_sol" => assert_eq!(describe_sol(num(&case["amount"])), text(&case["ok"])),
            other => panic!("{other}"),
        }
    }
}

#[test]
fn messages() {
    for case in &load("messages.json") {
        let scope = bytes(&case["scope"]);
        let n = |k: &str| num(&case[k]);
        let out = match case["fn"].as_str().unwrap() {
            "withdraw" => withdraw_message(
                &scope,
                &b32(&case["sponsor"]),
                &b32(&case["recipient"]),
                n("amount"),
                n("nonce"),
                n("expiry"),
            ),
            "plan" => plan_message(
                &scope,
                &b32(&case["sponsor"]),
                n("nonce"),
                n("expiry"),
                &b32(&case["head"]),
            ),
            "pay" => pay_message(
                &scope,
                &b32(&case["recipient"]),
                n("amount"),
                n("nonce"),
                n("expiry"),
                &b32(&case["next"]),
            ),
            "execute" => {
                let accounts: Vec<_> = case["accounts"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|a| (b32(&a[0]), a[1].as_bool().unwrap(), a[2].as_bool().unwrap()))
                    .collect();
                execute_message(
                    &scope,
                    &b32(&case["sponsor"]),
                    n("nonce"),
                    n("expiry"),
                    &b32(&case["target"]),
                    &accounts,
                    &bytes(&case["data"]),
                )
            }
            "payment_plan" => {
                let payments: Vec<_> = case["payments"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|p| (b32(&p[0]), num(&p[1])))
                    .collect();
                let result = payment_plan(
                    &scope.clone().try_into().unwrap(),
                    &b32(&case["sponsor"]),
                    n("nonce"),
                    n("expiry"),
                    &payments,
                );
                match result {
                    Ok((request, plan)) => {
                        let ok = &case["ok"];
                        same_bytes(&ok["request"], &request);
                        assert_eq!(hex(&plan.head), text(&ok["head"]));
                        assert_eq!(hex(&plan.authorize_data), text(&ok["authorize_data"]));
                        let expected = ok["payments"].as_array().unwrap();
                        assert_eq!(plan.payments.len(), expected.len());
                        for (p, e) in plan.payments.iter().zip(expected) {
                            assert_eq!(p.recipient, text(&e["recipient"]));
                            assert_eq!((p.amount, p.nonce), (num(&e["amount"]), num(&e["nonce"])));
                            assert_eq!(hex(&p.next), text(&e["next"]));
                            assert_eq!(hex(&p.claim_data), text(&e["claim_data"]));
                        }
                    }
                    Err(error) => check(case, Err::<(), _>(error), |_| ()),
                }
                continue;
            }
            other => panic!("{other}"),
        };
        same_bytes(&case["ok"], &out);
    }
}

#[test]
fn instructions() {
    for case in &load("instructions.json") {
        let k = |name: &str| key(&case[name]);
        match case["fn"].as_str().unwrap() {
            "receipt_address" => {
                let secret: [u8; 32] = b32(&case["secret"]);
                let payer = payer_of(&secret);
                let (seed, address) = receipt_address(
                    &secret,
                    &payer,
                    &k("vault"),
                    num(&case["nonce"]),
                    &k("program"),
                );
                assert_eq!(
                    (seed, address.to_string()),
                    (text(&case["ok"][0]), text(&case["ok"][1]))
                );
            }
            "close" => {
                let seed = match case.get("seed_hex") {
                    Some(seed) => {
                        let seed = seed.as_str().unwrap();
                        (0..seed.len())
                            .step_by(2)
                            .map(|at| u8::from_str_radix(&seed[at..at + 2], 16).unwrap())
                            .collect()
                    }
                    None => text(&case["seed"]).into_bytes(),
                };
                let made = close(&k("program"), &k("sponsor"), &k("receipt"), &seed);
                match case.get("ok") {
                    Some(ok) => assert_eq!(made.unwrap(), ix(ok)),
                    None => assert_eq!(made.unwrap_err().to_string(), text(&case["error"])),
                }
            }
            "receipt_setup" => {
                let out = receipt_setup(
                    &k("program"),
                    &k("payer"),
                    &k("address"),
                    &text(&case["seed"]),
                    case["existing"].as_bool().unwrap(),
                    num(&case["top_up"]),
                );
                let expected: Vec<_> = case["ok"].as_array().unwrap().iter().map(ix).collect();
                assert_eq!(out, expected);
            }
            "priority" => assert_eq!(
                priority(num(&case["limit"]) as u32, num(&case["microlamports"])).to_string(),
                text(&case["ok"])
            ),
            "execute_instruction" => check(
                case,
                execute_instruction(
                    &k("program"),
                    &k("vault"),
                    &k("receipt"),
                    &k("sponsor"),
                    &ix(&case["call"]),
                    num(&case["nonce"]),
                    num(&case["expiry"]),
                ),
                ix,
            ),
            other => panic!("{other}"),
        }
    }
}

fn payer_of(secret: &[u8; 32]) -> Pubkey {
    let expanded = sha2::Sha512::digest(secret);
    let mut scalar: [u8; 32] = expanded[..32].try_into().unwrap();
    scalar[0] &= 248;
    scalar[31] &= 127;
    scalar[31] |= 64;
    let point = curve25519_dalek::EdwardsPoint::mul_base_clamped(scalar);
    Pubkey(point.compress().to_bytes())
}

#[test]
fn compiling() {
    let cases = load("compile.json");
    assert!(cases.len() >= 30);
    for case in &cases {
        let ixs: Vec<_> = case["instructions"]
            .as_array()
            .unwrap()
            .iter()
            .map(ix)
            .collect();
        let limit = case["limit"].as_u64().map(|l| l as u32);
        let result = compile(
            &key(&case["payer"]),
            &ixs,
            &key(&case["blockhash"]).0,
            limit,
            num(&case["priority"]),
        );
        match result {
            Ok(message) => {
                same_bytes(&case["ok"], &message.bytes);
                let sigs: Vec<[u8; 64]> = case["signatures"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|s| bytes(s).try_into().unwrap())
                    .collect();
                same_bytes(
                    &case["transaction"],
                    &signed_transaction(&message, &sigs).unwrap(),
                );
            }
            Err(error) => check(case, Err::<(), _>(error), |_| ()),
        }
    }
}

#[test]
fn flows() {
    let cases = load("flows.json");
    let rent = (128 + RECEIPT_LEN) * 6960;
    for case in &cases {
        let kind = case["kind"].as_str().unwrap();
        let secret = b32(&case["payer_secret"]);
        let payer = payer_of(&secret);
        let program = key(&case["program"]);
        let v = &case["vault"];
        let (vault, domain, pq) = (key(&v["address"]), b32(&v["domain"]), b32(&v["key"]));
        let (nonce, size, price) = (num(&v["nonce"]), num(&v["size"]), num(&case["price"]));
        let scope = [&domain[..], &program.0, &vault.0, &pq].concat();
        let (seed, receipt) = receipt_address(&secret, &payer, &vault, nonce, &program);
        let (owned, existing) = match case["accounts"].get(receipt.to_string()) {
            None => (false, 0),
            Some(a) => (key(&a[0]) == program, num(&a[2])),
        };
        let hashes: Vec<[u8; 32]> = case["blockhashes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|h| key(h).0)
            .collect();
        let mut limits = case["limits"]
            .as_array()
            .unwrap()
            .iter()
            .map(|l| num(l) as u32);
        let sent = case["sent"].as_array().unwrap();
        let mut steps: Vec<(Vec<Instruction>, [u8; 32], u32)> = Vec::new();
        let expiry = 1000 + EXPIRY_SLOTS;
        match kind {
            "claim" => {
                let recipient = key(&case["recipient"]);
                let ins = claim(
                    &program,
                    &vault,
                    &recipient,
                    num(&case["amount"]),
                    nonce,
                    &b32(&case["next"]),
                );
                steps.push((vec![ins], hashes[1], limits.next().unwrap()));
            }
            "reclaim" => {
                steps.push((
                    vec![close(&program, &payer, &receipt, seed.as_bytes()).unwrap()],
                    hashes[1],
                    limits.next().unwrap(),
                ));
            }
            _ => {
                let mut first = Vec::new();
                if size == 0 {
                    first.push(initialize(&program, &payer, &vault, &domain, &pq));
                }
                let (existing, at) = if owned { (0, 2) } else { (existing, 1) };
                if owned {
                    steps.push((
                        vec![close(&program, &payer, &receipt, seed.as_bytes()).unwrap()],
                        hashes[1],
                        limits.next().unwrap(),
                    ));
                }
                first.extend(receipt_setup(
                    &program,
                    &payer,
                    &receipt,
                    &seed,
                    existing > 0,
                    rent.saturating_sub(existing),
                ));
                let (last, request) = match kind {
                    "sol" => {
                        let recipient = key(&case["recipient"]);
                        let amount = num(&case["amount"]);
                        let ins = withdraw(
                            &program, &vault, &recipient, &receipt, &payer, amount, nonce, expiry,
                        )
                        .unwrap();
                        (
                            vec![ins],
                            withdraw_message(&scope, &payer.0, &recipient.0, amount, nonce, expiry),
                        )
                    }
                    "token" => {
                        let call = ix(&case["call"]);
                        let action = execute_instruction(
                            &program, &vault, &receipt, &payer, &call, nonce, expiry,
                        )
                        .unwrap();
                        let metas: Vec<_> = call
                            .accounts
                            .iter()
                            .map(|m| (m.pubkey.0, m.is_writable, m.is_signer))
                            .collect();
                        let request = execute_message(
                            &scope,
                            &payer.0,
                            nonce,
                            expiry,
                            &call.program_id.0,
                            &metas,
                            &call.data,
                        );
                        (vec![ix(&case["setup"]), action], request)
                    }
                    _ => {
                        let expires = case["expires"].as_u64().unwrap_or(1000 + 1500);
                        let payments: Vec<_> = case["payments"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|p| (b32(&p[0]), num(&p[1])))
                            .collect();
                        let (request, plan) = payment_plan(
                            &scope.clone().try_into().unwrap(),
                            &payer.0,
                            nonce,
                            expires,
                            &payments,
                        )
                        .unwrap();
                        (
                            vec![authorize(
                                &program,
                                &vault,
                                &receipt,
                                &payer,
                                &plan.authorize_data,
                            )],
                            request,
                        )
                    }
                };
                same_bytes(&case["request"], &request);
                let digest = b32(&case["digest"]);
                let proof: Vec<u8> = (0..246u32)
                    .flat_map(|k| Sha256::digest([&digest[..], &k.to_le_bytes()].concat()))
                    .take(SIGNATURE_BYTES)
                    .collect();
                let [one, two, three] = packets(
                    &program, &payer, &receipt, &seed, &pq, &first, &proof, &digest, &last,
                )
                .unwrap();
                for short in [&proof[..0], &proof[..SIGNATURE_BYTES - 1]] {
                    assert!(matches!(
                        packets(
                            &program, &payer, &receipt, &seed, &pq, &first, short, &digest, &last
                        ),
                        Err(basalt_base::Error::Invalid(_))
                    ));
                }
                if price == 0 && !owned {
                    steps.push((one, hashes[1], limits.next().unwrap()));
                    steps.push((two, hashes[1], BURST_LIMITS.0));
                    steps.push((three, hashes[1], BURST_LIMITS.1));
                } else {
                    for (i, s) in [one, two, three].into_iter().enumerate() {
                        steps.push((s, hashes[i + at], limits.next().unwrap()));
                    }
                }
            }
        }
        assert_eq!(steps.len(), sent.len(), "{kind}");
        for ((ins, hash, limit), expected) in steps.iter().zip(sent) {
            let message = compile(
                &payer,
                ins,
                hash,
                Some(*limit),
                priority(*limit, price) as u64,
            )
            .unwrap();
            assert_eq!(
                hex(&Sha256::digest(&message.bytes)),
                text(&expected["message_sha256"]),
                "{kind}"
            );
            let wire = signed_transaction(
                &message,
                &[bytes(&expected["signature"]).try_into().unwrap()],
            )
            .unwrap();
            assert_eq!(wire.len() as u64, num(&expected["size"]));
            assert_eq!(
                hex(&Sha256::digest(&wire)),
                text(&expected["transaction_sha256"])
            );
        }
    }
}

#[test]
fn withdraw_refuses_the_receipt_as_recipient() {
    let (program, vault, receipt) = (Pubkey([1; 32]), Pubkey([2; 32]), Pubkey([3; 32]));
    assert_eq!(
        withdraw(
            &program,
            &vault,
            &receipt,
            &receipt,
            &Pubkey([4; 32]),
            1,
            0,
            1
        ),
        Err(Error::Refused(
            "Choose a different recipient address.".to_string()
        ))
    );
}

#[test]
fn unsigned_transactions() {
    let cases = load("unsigned.json");
    assert!(cases.iter().any(|case| num(&case["signers"]) > 1));
    for case in &cases {
        let ixs: Vec<_> = case["instructions"]
            .as_array()
            .unwrap()
            .iter()
            .map(ix)
            .collect();
        same_bytes(
            &case["ok"],
            &try_unsigned(&key(&case["payer"]), &ixs).unwrap(),
        );
    }
}

fn numbered(i: usize) -> Pubkey {
    let mut bytes = [7u8; 32];
    bytes[..8].copy_from_slice(&(i as u64).to_le_bytes());
    Pubkey(bytes)
}

fn meta(pubkey: Pubkey, is_signer: bool) -> AccountMeta {
    AccountMeta {
        pubkey,
        is_signer,
        is_writable: false,
    }
}

#[test]
fn one_byte_counts_are_refused_past_255() {
    let payer = numbered(0);
    let program = numbered(1);
    let empty = Instruction {
        program_id: program,
        accounts: vec![],
        data: vec![],
    };
    assert!(try_unsigned(&payer, &vec![empty.clone(); 255]).is_ok());
    assert!(matches!(
        try_unsigned(&payer, &vec![empty; 256]),
        Err(Error::Invalid(_))
    ));
    let repeated = |n: usize| Instruction {
        program_id: program,
        accounts: vec![meta(numbered(2), false); n],
        data: vec![],
    };
    assert!(try_unsigned(&payer, &[repeated(255)]).is_ok());
    assert!(matches!(
        try_unsigned(&payer, &[repeated(256)]),
        Err(Error::Invalid(_))
    ));
    let distinct = |n: usize, signer: bool| Instruction {
        program_id: program,
        accounts: (0..n).map(|i| meta(numbered(i + 2), signer)).collect(),
        data: vec![],
    };
    assert!(try_unsigned(&payer, &[distinct(253, false)]).is_ok());
    assert!(matches!(
        try_unsigned(&payer, &[distinct(254, false)]),
        Err(Error::Invalid(_))
    ));
    assert!(try_unsigned(&payer, &[distinct(253, true)]).is_ok());
    assert!(matches!(
        try_unsigned(&payer, &[distinct(254, true)]),
        Err(Error::Invalid(_))
    ));
}

#[test]
fn signatures_must_match_the_signer_count() {
    let payer = numbered(0);
    let ix = Instruction {
        program_id: numbered(1),
        accounts: vec![meta(numbered(2), true)],
        data: vec![],
    };
    let message = Message {
        bytes: try_unsigned(&payer, &[ix]).unwrap()[..10].to_vec(),
        num_required_signatures: 2,
    };
    assert!(signed_transaction(&message, &[[1; 64]]).is_err());
    assert!(signed_transaction(&message, &[[1; 64]; 3]).is_err());
    let signed = signed_transaction(&message, &[[1; 64]; 2]).unwrap();
    assert_eq!(signed, signed_transaction(&message, &[[1; 64]; 2]).unwrap());
    assert_eq!(signed.len(), 10 + 128);
}

#[test]
fn program_addresses_take_at_most_16_seeds() {
    let program = numbered(1);
    let seed: &[u8] = b"s";
    let found = |n: usize| {
        (0..=255u8).any(|bump| {
            let last = [bump];
            let mut seeds = vec![seed; n - 1];
            seeds.push(&last);
            Pubkey::create_program_address(&seeds, &program).is_some()
        })
    };
    assert!(found(16));
    assert!(!found(17));
}
