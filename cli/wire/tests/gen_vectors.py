"""Write the reference vectors for basalt-wire from the Python client. Run from the work-tree root with PYTHONPATH=client."""

import argparse
import base64
import dataclasses
import hashlib
import json
import os
import random
import struct
from types import SimpleNamespace

from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import to_bytes_versioned
from solders.pubkey import Pubkey
from solders.signature import Signature
from solders.system_program import ID as SYSTEM

import assets
import localnet
import wallet

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vectors")
rng = random.Random(20261204)
U64 = (1 << 64) - 1


TOKENS = {}


def blob(index, n):
    return b"".join(hashlib.sha256(b"basalt-wire" + struct.pack("<QI", index, k)).digest()
                    for k in range((n + 31) // 32))[:n]


def rb(n):
    index = len(TOKENS)
    value = blob(index, n)
    if n >= 16:
        TOKENS[value.hex()] = f"#{index}.{n}"
    if n == 32:
        TOKENS[str(Pubkey(value))] = f"${index}"
    return value


def key():
    return Pubkey(rb(32))


def outcome(fn, *args):
    try:
        value = fn(*args)
    except argparse.ArgumentTypeError as error:
        return {"error": "invalid", "text": str(error)}
    except ValueError as error:
        return {"error": "refused", "text": str(error)}
    if isinstance(value, bytes):
        return {"ok": value.hex()}
    if isinstance(value, tuple):
        return {"ok": [v.hex() if isinstance(v, bytes) else v for v in value]}
    return {"ok": value}


def ix_json(ix):
    return {"program": str(ix.program_id), "data": bytes(ix.data).hex(),
            "accounts": [[str(m.pubkey), m.is_signer, m.is_writable] for m in ix.accounts]}


def ix_from(obj):
    return Instruction(Pubkey.from_string(obj["program"]), bytes.fromhex(obj["data"]),
                       [AccountMeta(Pubkey.from_string(a), s, w) for a, s, w in obj["accounts"]])


def shrink(value):
    if isinstance(value, dict):
        return {k: (f"sha256:{hashlib.sha256(bytes.fromhex(v)).hexdigest()}"
                    if k in ("ok", "transaction", "request") and isinstance(v, str) and len(v) > 128 else shrink(v))
                for k, v in value.items()}
    if isinstance(value, list):
        return [shrink(v) for v in value]
    if isinstance(value, str):
        return TOKENS.get(value, value)
    return value


def dump(name, value):
    value = shrink(value)
    with open(os.path.join(OUT, name), "w") as f:
        json.dump(value, f, separators=(",", ":"))


def parsing():
    good58 = [str(key()) for _ in range(8)]
    texts = ["", "0", "1", "00", "18446744073709551615", "18446744073709551616", "000018446744073709551615",
             "99999999999999999999", "100000000000000000000", "0" * 30 + "7", "-1", "+1", " 1", "1 ", "1.0",
             "abc", "٣", "１", "12345678901234567890", "18446744073709551614", "42", "007"]
    hexes = ["ab" * 32, "AB" * 32, "aB" * 32, "ab" * 31, "ab" * 33, "g" * 64, "0" * 64, "", " " + "a" * 63,
             "a" * 63 + "\n", "a" * 64 + "\n"] + [rb(32).hex() for _ in range(20)]
    recips = hexes + good58 + ["11111111111111111111111111111111", "1" * 45, "O" * 44, "O" * 45, "abc", "3" * 44,
                               "4" * 44, "z" * 44, "z" * 43, "l" * 10, str(SYSTEM) + "1", " " + good58[0]]
    pays = [f"{good58[i % 8]}:{t}" for i, t in enumerate(texts)] + [good58[0], ":5", "x:5", "ab" * 32 + ":1",
                                                                    good58[1] + ":0", good58[1] + ":1:2", "a:b:c"]
    decimals = [0, 1, 9, 18]
    amounts = ["0", "1", "0.25", ".5", "1.", "0.000000001", "0.0000000001", "1.000000000000", "18446744073.709551615",
               "18446744073.709551616", "18446744073709551615", "1e9", "-1", "", ".", "1.2.3", " 1", "0.0", "00.10",
               "123456789.123456789", "5", "0.1", "1.100", "٣"]
    cases = []
    for t in hexes:
        cases.append({"fn": "hex32", "value": t, **outcome(wallet.hex32, t)})
    for t in recips:
        cases.append({"fn": "recipient_address", "value": t, **outcome(wallet.recipient_address, t)})
    for t in texts:
        cases.append({"fn": "uint64", "value": t, **outcome(wallet.uint64, t)})
        cases.append({"fn": "positive_amount", "value": t, **outcome(wallet.positive_amount, t)})
    for t in pays:
        cases.append({"fn": "payment", "value": t, **outcome(wallet.payment, t)})
    for t in amounts + texts[:8]:
        for d in decimals:
            for raw in (False, True):
                cases.append({"fn": "send_amount", "value": t, "decimals": d, "raw": raw,
                              **outcome(wallet.send_amount, t, d, raw)})
    numbers = [0, 1, 9, 10, 100, 999999999, 1000000000, 1000000001, 1234567890, U64, U64 - 1, 10 ** 18, 5 * 10 ** 17]
    numbers += [rng.getrandbits(rng.choice([8, 32, 64])) for _ in range(20)]
    for n in numbers:
        for d in decimals:
            cases.append({"fn": "display_amount", "amount": n, "decimals": d, "ok": wallet.display_amount(n, d)})
            cases.append({"fn": "describe_token", "amount": n, "decimals": d, "ok": wallet.describe_token(n, d)})
        cases.append({"fn": "describe_sol", "amount": n, "ok": wallet.describe_sol(n)})
    dump("parse.json", cases)


def messages():
    cases = []
    edge = [0, 1, U64, U64 - 1]
    for i in range(32):
        scope, sponsor, recipient, link = rb(128), rb(32), rb(32), rb(32)
        amount, nonce, expiry = (edge[i % 4], edge[(i // 4) % 4], edge[(i // 16) % 4]) if i < 32 else (
            rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(64))
        cases.append({"fn": "withdraw", "scope": scope.hex(), "sponsor": sponsor.hex(), "recipient": recipient.hex(),
                      "amount": amount, "nonce": nonce, "expiry": expiry,
                      "ok": wallet.withdraw_message(scope, sponsor, recipient, amount, nonce, expiry).hex()})
        cases.append({"fn": "plan", "scope": scope.hex(), "sponsor": sponsor.hex(), "nonce": nonce, "expiry": expiry,
                      "head": link.hex(), "ok": wallet.plan_message(scope, sponsor, nonce, expiry, link).hex()})
        cases.append({"fn": "pay", "scope": scope.hex(), "recipient": recipient.hex(), "amount": amount,
                      "nonce": nonce, "expiry": expiry, "next": link.hex(),
                      "ok": wallet.pay_message(scope, recipient, amount, nonce, expiry, link).hex()})
    for count in [0, 1, 2, 3, 10, 61, 62, 64] + [rng.randrange(0, 8) for _ in range(22)]:
        scope, sponsor, target = rb(128), rb(32), rb(32)
        accounts = [(rb(32), rng.random() < .5, rng.random() < .5) for _ in range(count)]
        data = rb(rng.choice([0, 1, 9, 40]))
        nonce, expiry = rng.getrandbits(64), rng.getrandbits(64)
        cases.append({"fn": "execute", "scope": scope.hex(), "sponsor": sponsor.hex(), "nonce": nonce,
                      "expiry": expiry, "target": target.hex(),
                      "accounts": [[a.hex(), w, s] for a, w, s in accounts], "data": data.hex(),
                      "ok": wallet.execute_message(scope, sponsor, nonce, expiry, target, accounts, data).hex()})
    for i in range(30):
        scope, sponsor = rb(128), rb(32)
        n = [0, 1, 2, 5, 3][i % 5]
        payments = [(rb(32), rng.getrandbits(64) or 1) for _ in range(n)]
        nonce = [0, 7, U64 - 1 - n, U64 - n, rng.getrandbits(63)][(i // 5) % 5]
        if i % 8 == 7 and n:
            payments[rng.randrange(n)] = (rng.choice([scope[32:64], scope[64:96], bytes(32)]), 1)
        if i % 8 == 3 and n:
            payments[-1] = (payments[-1][0], 0)
        expiry = rng.getrandbits(64)
        result = outcome(wallet.payment_plan, scope, sponsor, nonce, expiry, payments)
        if "ok" in result:
            request, details = result["ok"]
            result = {"ok": {"request": request, **details}}
        cases.append({"fn": "payment_plan", "scope": scope.hex(), "sponsor": sponsor.hex(), "nonce": nonce, "expiry": expiry,
                      "payments": [[r.hex(), a] for r, a in payments], **result})
    dump("messages.json", cases)


def instructions():
    cases = []
    for i in range(30):
        payer = Keypair.from_seed(rb(32))
        vault, program = key(), key()
        nonce = [0, 1, U64, rng.getrandbits(64)][i % 4]
        seed, address = localnet.receipt_address(payer, vault, nonce, program)
        cases.append({"fn": "receipt_address", "secret": bytes(payer.secret()).hex(), "vault": str(vault),
                      "nonce": nonce, "program": str(program), "ok": [seed, str(address)]})
        cases.append({"fn": "close", "program": str(program), "sponsor": str(payer.pubkey()), "receipt": str(address),
                      "seed": seed, "ok": ix_json(localnet._close(program, payer.pubkey(), address, seed.encode()))})
        existing, top_up = (i // 2) % 2 == 0, [0, 1, U64, 1447680][(i // 4) % 4]
        cases.append({"fn": "receipt_setup", "program": str(program), "payer": str(payer.pubkey()),
                      "address": str(address), "seed": seed, "existing": existing, "top_up": top_up,
                      "ok": [ix_json(x) for x in localnet._receipt_setup(program, payer.pubkey(), address, seed,
                                                                         existing, top_up)]})
    payer, program, address = Keypair.from_seed(rb(32)), key(), key()
    for seed in (b"", "\u00e9".encode(), bytes(range(32)), bytes(33)):
        case = {"fn": "close", "program": str(program), "sponsor": str(payer.pubkey()), "receipt": str(address),
                "seed_hex": seed.hex()}
        try:
            case["ok"] = ix_json(localnet._close(program, payer.pubkey(), address, seed))
        except ValueError as error:
            case["error"] = str(error)
        cases.append(case)
    for limit, micro in [(0, 0), (1, 1), (1, 0), (1400000, 1), (1400000, 0), (1400000, U64), (450000, 999),
                         (700000, 10 ** 6), (1, 999999), (1, 1000000), (1, 1000001)] + [
                            (rng.randrange(1400001), rng.getrandbits(rng.choice([8, 20, 40, 64]))) for _ in range(25)]:
        cases.append({"fn": "priority", "limit": limit, "microlamports": micro, "ok": str(localnet._priority(limit, micro))})
    for i in range(40):
        program, vault, receipt, sponsor = key(), key(), key(), key()
        pool = [key() for _ in range(6)] + [vault, sponsor]
        target = key()
        n = [0, 1, 61, 62, 2, 5][i % 6] if i < 12 else rng.randrange(0, 12)
        metas = []
        for j in range(n):
            address = pool[rng.randrange(len(pool))] if n < 60 else key()
            signer = address in (vault, sponsor) and rng.random() < .7
            metas.append(AccountMeta(address, signer, rng.random() < .5))
        if i % 10 == 7 and metas:
            metas[0] = AccountMeta(key(), True, False)
        if i % 10 == 8 and metas:
            metas.append(AccountMeta(metas[0].pubkey, not metas[0].is_signer, metas[0].is_writable))
        if i % 10 == 9:
            target = [program, vault, receipt, sponsor][i // 10]
        call = Instruction(target, rb(rng.choice([0, 1, 50])), metas)
        nonce, expiry = rng.getrandbits(64), rng.getrandbits(64)
        result = outcome(localnet._execute_instruction, program, vault, receipt, sponsor, call, nonce, expiry)
        if "ok" in result:
            result = {"ok": ix_json(result["ok"])}
        cases.append({"fn": "execute_instruction", "program": str(program), "vault": str(vault),
                      "receipt": str(receipt), "sponsor": str(sponsor), "call": ix_json(call), "nonce": nonce,
                      "expiry": expiry, **result})
    dump("instructions.json", cases)


def random_ix(keys):
    accounts = [AccountMeta(rng.choice(keys), rng.random() < .1, rng.random() < .5)
                for _ in range(rng.randrange(0, 8))]
    return Instruction(rng.choice(keys), rb(rng.choice([0, 1, 30])), accounts)


def compiling():
    cases = []
    for i in range(36):
        payer = key()
        keys = [payer] + [key() for _ in range(rng.randrange(1, 12))]
        ixs = [random_ix(keys) for _ in range(rng.randrange(0, 5))]
        if i % 6 != 5:
            ixs = [Instruction(ix.program_id, ix.data, [m if m.pubkey == payer else AccountMeta(m.pubkey, False, m.is_writable)
                                                        for m in ix.accounts]) for ix in ixs]
        if i == 7:
            ixs = [Instruction(keys[1], rb(1200), [AccountMeta(payer, True, True)])]
        if i in (8, 9):
            ixs = [Instruction(keys[1], rb(1200), []) for _ in range(3 + i - 8)]
        if i == 10:
            ixs = [Instruction(keys[1], rb(4096 - 1 - 3 - 4 - 32 - 1 - 1 - 64 - 64 - 4 - 8 - 4), [])]
        if i == 11:
            ixs = [Instruction(keys[1], rb(4096 - 1 - 3 - 4 - 32 - 1 - 1 - 64 - 64 - 4 - 8 - 4 + 1), [])]
        if i == 12:
            ixs = [Instruction(keys[1], b"", [AccountMeta(key(), False, True) for _ in range(61)])]
        limit = [None, 1400000, 0, 450000][i % 4]
        priority = [0, 0, 1, U64][(i // 4) % 4] if limit is not None else 0
        if i in (10, 11):
            limit, priority = 1, 1
        blockhash = Hash(rb(32))
        try:
            message = localnet._compile(payer, ixs, blockhash, limit, priority)
            from solders.transaction import VersionedTransaction
            sigs = [Signature(rb(64))]
            result = {"ok": to_bytes_versioned(message).hex(),
                      "signatures": [bytes(s).hex() for s in sigs],
                      "transaction": bytes(VersionedTransaction.populate(message, sigs)).hex()}
        except ValueError as error:
            result = {"error": "refused", "text": str(error)}
        cases.append({"payer": str(payer), "instructions": [ix_json(x) for x in ixs], "blockhash": str(blockhash),
                      "limit": limit, "priority": priority, **result})
    dump("compile.json", cases)


def unsigned_cases():
    from solders.message import MessageV1, TransactionConfig
    from solders.transaction import VersionedTransaction
    cases = []
    for i in range(24):
        payer = key()
        keys = [payer] + [key() for _ in range(rng.randrange(1, 10))]
        ixs = [random_ix(keys) for _ in range(rng.randrange(0, 4))]
        if i < 4:
            ixs.append(Instruction(keys[-1], rb(8), [AccountMeta(payer, True, True)] +
                                   [AccountMeta(k, True, i % 2 == 0) for k in keys[1:i + 2]]))
        config = TransactionConfig(compute_unit_limit=localnet.MAX_CU, loaded_accounts_data_size_limit=64 * 1024 * 1024)
        message = MessageV1.try_compile(payer, ixs, Hash.default(), config)
        unsigned = VersionedTransaction.populate(message, [Signature.default()] * message.header.num_required_signatures)
        cases.append({"payer": str(payer), "instructions": [ix_json(x) for x in ixs], "ok": bytes(unsigned).hex(),
                      "signers": message.header.num_required_signatures})
    dump("unsigned.json", cases)


class Chain:
    """A recorded cluster for one flow: accounts, rent and fee answers; captured transactions."""

    def __init__(self, accounts):
        self.accounts = accounts
        self.sent = []

    def __call__(self, method, params, timeout=None):
        if method == "getAccountInfo":
            found = self.accounts.get(params[0])
            if found is None:
                return {"value": None}
            owner, data, lamports = found
            return {"value": {"data": [base64.b64encode(data).decode(), "base64"], "owner": owner,
                              "lamports": lamports, "executable": False}}
        if method == "getMinimumBalanceForRentExemption":
            return (128 + params[0]) * 6960
        if method == "getFeeForMessage":
            return {"value": 5000}
        if method == "getBalance":
            return {"value": 10 ** 10}
        if method == "getSlot":
            return 1000
        raise AssertionError(method)


def flows():
    cases = []
    current = {}
    hashes = []

    def blockhash(rpc, commitment="confirmed"):
        h = Hash(rb(32))
        hashes.append(str(h))
        return h

    def broadcast(rpc, tx, label, options):
        message, wire = to_bytes_versioned(tx.message), bytes(tx)
        current["chain"].sent.append({"label": label, "message_sha256": hashlib.sha256(message).hexdigest(),
                                      "transaction_sha256": hashlib.sha256(wire).hexdigest(), "size": len(wire),
                                      "signature": bytes(tx.signatures[0]).hex()})
        return str(tx.signatures[0])

    localnet._blockhash = blockhash
    localnet._latest_block = lambda rpc: (blockhash(rpc), 2000)
    def simulate(rpc, message, options, label, receipt=None):
        limit = rng.choice([5000, 123456, 1400000])
        current["limits"].append(limit)
        return limit

    localnet._simulate = simulate
    localnet._broadcast = broadcast
    localnet._wait = lambda rpc, signatures, processed=False: [
        {"err": None, "confirmationStatus": "confirmed", "slot": 1} for _ in signatures]
    localnet.settled = lambda *a, **k: None
    localnet.dry_run = lambda *a, **k: None
    wallet.payee_cost = lambda *a, **k: 0
    wallet.check_spendable = lambda *a, **k: None
    wallet.approve = lambda *a, **k: None
    wallet.show_result = lambda *a, **k: None

    def run(kind, i):
        payer = Keypair.from_seed(rb(32))
        program, domain, pq = key(), rb(32), rb(32)
        address, _ = Pubkey.find_program_address([wallet.VAULT_SEED, domain, pq], program)
        size = [0, 81, 121][i % 3]
        nonce = [0, 1, rng.getrandbits(40)][(i // 3) % 3]
        plan = None
        if kind == "claim":
            size = 121
            payments = [(rb(32), rng.getrandbits(40) + 1) for _ in range(rng.randrange(1, 4))]
            _, plan = wallet.payment_plan(address and (domain + bytes(program) + bytes(address) + pq),
                                          bytes(payer.pubkey()), nonce, 5000, payments)
            nonce += 1
        vault = localnet.Vault(address, domain, pq, 10 ** 9, nonce, size,
                               bytes.fromhex(plan["head"]) if plan else bytes(32), 5000 if plan else 0)
        if size == 0:
            nonce = 0
            vault = dataclasses.replace(vault, nonce=0)
        seed, receipt = localnet.receipt_address(payer, address, nonce, program)
        bump = Pubkey.find_program_address([wallet.VAULT_SEED, domain, pq], program)[1]
        stored = b"QKEEPV01" + domain + pq + struct.pack("<Q", nonce) + bytes([bump])
        if size == 121:
            stored += vault.head + struct.pack("<Q", vault.expiry)
        accounts = {str(address): (str(program), stored, 10 ** 9) if size else (str(SYSTEM), b"", 10 ** 9)}
        state = 2 if kind == "reclaim" else i % 4
        if state == 1:
            accounts[str(receipt)] = (str(SYSTEM), b"", rng.choice([1, 500000, 10 ** 7]))
        if state == 2:
            accounts[str(receipt)] = (str(program), b"\x01" + rb(92), rng.choice([1, 1000, 10 ** 7]))
        chain = Chain(accounts)
        current["chain"] = chain
        current["limits"] = []
        hashes.clear()
        price = [0, 0, 7, 1000000][(i // 2) % 4]
        signed = {}

        def sign(request):
            signed["request"] = request.hex()
            signed["digest"] = rb(32)
            signed["proof"] = b"".join(hashlib.sha256(signed["digest"] + struct.pack("<I", k)).digest()
                                       for k in range(246))[:7856]
            return signed["digest"], signed["proof"]

        record = {"kind": kind, "payer_secret": bytes(payer.secret()).hex(), "program": str(program),
                  "vault": {"address": str(address), "domain": domain.hex(), "key": pq.hex(), "nonce": nonce,
                            "size": size, "head": vault.head.hex(), "expiry": vault.expiry},
                  "price": price, "accounts": {k: [o, d.hex(), b] for k, (o, d, b) in accounts.items()}}
        if kind == "sol":
            recipient = payer.pubkey() if i % 5 == 4 else key()
            amount = rng.choice([1, U64, rng.getrandbits(40) + 1])
            args = SimpleNamespace(recipient="fees" if i % 5 == 4 else str(recipient), token=None, asset=None, collection=None,
                                   amount=str(amount), raw=True, priority_fee=price, profile=None)
            record.update(recipient=str(recipient), amount=amount)
            wallet.send(args, chain, program, vault, payer, sign)
        elif kind == "token":
            mint, recipient = key(), key()
            amount = rng.getrandbits(40) + 1
            n = rng.choice([3, 4, 8])
            metas = [AccountMeta(key(), False, True) for _ in range(n - 1)] + [AccountMeta(address, True, False)]
            call = Instruction(key(), b"\x0c" + struct.pack("<Q", amount) + b"\x06", metas)
            setup = Instruction(key(), b"\x01", [AccountMeta(payer.pubkey(), True, True), AccountMeta(key(), False, True)])
            assets.mint_details = lambda *a: (None, 6, 165, None)
            assets.prepare_token = lambda *a: (setup, call, 0, False)
            args = SimpleNamespace(recipient=str(recipient), token=bytes(mint), asset=None, collection=None,
                                   amount=str(amount), raw=True, priority_fee=price, profile=None)
            record.update(setup=ix_json(setup), call=ix_json(call))
            wallet.send(args, chain, program, vault, payer, sign)
        elif kind == "plan":
            payments = [(rb(32), rng.getrandbits(40) + 1) for _ in range(rng.randrange(0, 4))]
            args = SimpleNamespace(pay=payments, expires=rng.choice([None, 5000, U64 - 1]), priority_fee=price, local=True,
                                   profile=None)
            record.update(payments=[[r.hex(), a] for r, a in payments], expires=args.expires)
            wallet.command_text = lambda *a, **k: ""
            wallet.install_plan(args, chain, program, vault, payer, sign)
        elif kind == "claim":
            item = plan["payments"][0]
            args = SimpleNamespace(recipient=bytes(Pubkey.from_string(item["recipient"])), amount=item["amount"],
                                   request=item["nonce"], next=bytes.fromhex(item["next"]), priority_fee=price,
                                   profile=None)
            record.update(recipient=item["recipient"], amount=item["amount"], next=item["next"])
            wallet.claim(args, chain, program, vault, payer)
        elif kind == "reclaim":
            localnet.reclaim(chain, program, payer, address, nonce, lambda cost: None, price)
        record.update(request=signed.get("request"), digest=signed.get("digest", b"").hex(),
                      blockhashes=list(hashes), limits=current["limits"], sent=chain.sent)
        return record

    for kind, count in (("sol", 12), ("token", 12), ("plan", 8), ("claim", 6), ("reclaim", 6)):
        for i in range(count):
            cases.append(run(kind, i))
    dump("flows.json", cases)


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    parsing()
    messages()
    instructions()
    compiling()
    flows()
    unsigned_cases()
