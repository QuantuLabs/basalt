use basalt_assets::*;
use basalt_base::{Account, Error, Instruction, Pubkey, Reader};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::BTreeMap;

struct Stub {
    accounts: BTreeMap<Pubkey, Account>,
    calls: RefCell<Vec<Value>>,
}

impl Reader for Stub {
    fn account(&self, address: &Pubkey) -> Result<Option<Account>, Error> {
        Ok(self.accounts.get(address).cloned())
    }
    fn rpc(&self, method: &str, params: Value) -> Result<Value, Error> {
        let call = self.calls.borrow_mut().remove(0);
        assert_eq!(call["method"], method);
        assert_eq!(call["params"], params);
        Ok(call["result"].clone())
    }
}

fn key(value: &Value) -> Pubkey {
    value.as_str().unwrap().parse().unwrap()
}

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn ix(instruction: &Instruction) -> Value {
    let data: String = instruction
        .data
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let accounts: Vec<Value> = instruction
        .accounts
        .iter()
        .map(|m| json!([m.pubkey.to_string(), m.is_signer, m.is_writable]))
        .collect();
    json!({"program": instruction.program_id.to_string(), "data": data, "accounts": accounts})
}

fn run(case: &Value, stub: &Stub) -> Result<Value, Error> {
    let a = &case["args"];
    Ok(match case["fn"].as_str().unwrap() {
        "associated_address" => {
            json!(
                associated_address(&key(&a["owner"]), &key(&a["mint"]), &key(&a["program"]))?
                    .to_string()
            )
        }
        "create_ata" => ix(&create_ata(
            &key(&a["sponsor"]),
            &key(&a["owner"]),
            &key(&a["mint"]),
            &key(&a["program"]),
        )?),
        "send_token" => {
            let mint = key(&a["mint"]);
            let d = mint_details(stub, &mint)?;
            let details = json!([
                d.program.to_string(),
                d.decimals,
                d.space,
                d.extensions.keys().collect::<Vec<_>>()
            ]);
            let t = prepare_token(
                stub,
                &key(&a["vault"]),
                &key(&a["sponsor"]),
                &mint,
                &key(&a["recipient"]),
                a["amount"].as_u64().unwrap(),
                &d,
            )?;
            json!({"details": details, "setup": ix(&t.setup), "transfer": ix(&t.transfer), "fee": t.fee, "missing": t.missing})
        }
        "prepare_close" => {
            let c = prepare_close(stub, &key(&a["vault"]), &key(&a["mint"]))?;
            json!({"instruction": ix(&c.instruction), "address": c.address.to_string(), "lamports": c.lamports, "native": c.native})
        }
        "prepare_core" => ix(&prepare_core(
            stub,
            &key(&a["vault"]),
            &key(&a["sponsor"]),
            &key(&a["asset"]),
            &key(&a["recipient"]),
            a["collection"].as_str().map(|text| text.parse().unwrap()),
        )?),
        "list_tokens" => {
            let mut listing = list_tokens(stub, &key(&a["vault"]))?;
            if a["describe"] == true {
                describe(stub, &mut listing.tokens)?;
            }
            let list = |tokens: &[TokenEntry]| -> Value {
                tokens.iter().map(|t| json!({"address": t.address.to_string(), "token_program": t.token_program.to_string(),
                    "mint": t.mint.to_string(), "associated": t.associated, "amount": t.amount,
                    "decimals": t.decimals, "scaled": t.scaled})).collect()
            };
            json!({"tokens": list(&listing.tokens), "empty": list(&listing.empty), "over": listing.over})
        }
        other => panic!("unknown function {other}"),
    })
}

#[test]
fn matches_the_python_client() {
    let cases: Vec<Value> = serde_json::from_str(include_str!("vectors/assets.json")).unwrap();
    let mut checked = 0;
    for case in &cases {
        if case["args"]
            .get("amount")
            .is_some_and(|amount| amount.as_u64().is_none())
        {
            continue;
        }
        let accounts = case["accounts"]
            .as_object()
            .unwrap()
            .iter()
            .map(|(address, v)| {
                (
                    address.parse().unwrap(),
                    Account {
                        owner: key(&v[0]),
                        data: hex(v[1].as_str().unwrap()),
                        lamports: v[2].as_u64().unwrap(),
                    },
                )
            })
            .collect();
        let stub = Stub {
            accounts,
            calls: RefCell::new(case["rpc"].as_array().unwrap().clone()),
        };
        let got = run(case, &stub);
        let name = &case["name"];
        match case.get("err") {
            Some(text) => assert_eq!(
                got,
                Err(Error::Refused(
                    text.as_str().unwrap().replace("./basalt", "basalt")
                )),
                "{name}"
            ),
            None => assert_eq!(got.as_ref().ok(), Some(&case["ok"]), "{name}"),
        }
        assert!(stub.calls.borrow().is_empty(), "{name}: unused rpc calls");
        checked += 1;
    }
    assert_eq!(checked, cases.len() - 1);
}
