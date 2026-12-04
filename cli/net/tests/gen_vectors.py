"""Record what the Python client sends and returns against a scripted local stub; run from the work-tree root with PYTHONPATH=client."""

import base64
import json
import os
import socket
import sys
import threading

import localnet
import network
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import to_bytes_versioned
from solders.pubkey import Pubkey
from solders.signature import Signature
from solders.transaction import VersionedTransaction

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vectors")
KP = Keypair.from_seed(bytes([7]) * 32)
IX = [Instruction(Pubkey(bytes([0x60]) * 32), b"\x01", [AccountMeta(KP.pubkey(), True, True)])]
HASH = str(Hash(bytes([9]) * 32))
SIG = str(Signature(bytes([5]) * 64))


def b64(data):
    return base64.b64encode(data).decode()


class Stub:
    def __init__(self, script):
        self.script = {k: list(v) for k, v in script.items()}
        self.requests = []
        self.server = socket.socket()
        self.server.bind(("127.0.0.1", 0))
        self.server.listen(8)
        self.port = self.server.getsockname()[1]
        self.connections = 0
        threading.Thread(target=self.serve, daemon=True).start()

    def serve(self):
        while True:
            try:
                conn, _ = self.server.accept()
            except OSError:
                return
            self.connections += 1
            threading.Thread(target=self.handle, args=(conn, self.connections - 1), daemon=True).start()

    def handle(self, conn, index):
        data = b""
        with conn:
            while True:
                while b"\r\n\r\n" not in data:
                    chunk = conn.recv(65536)
                    if not chunk:
                        return
                    data += chunk
                head, rest = data.split(b"\r\n\r\n", 1)
                length = int([l for l in head.split(b"\r\n") if l.lower().startswith(b"content-length:")][0].split(b":")[1])
                while len(rest) < length:
                    rest += conn.recv(65536)
                body, data = rest[:length], rest[length:]
                raw = (head + b"\r\n\r\n" + body).decode().replace(f":{self.port}\r\n", ":PORT\r\n")
                self.requests.append([index, raw])
                queue = self.script[json.loads(body)["method"]]
                step = queue.pop(0) if len(queue) > 1 else queue[0]
                if step.get("drop"):
                    return
                text = step["body"] if isinstance(step["body"], str) else json.dumps(step["body"])
                retry = f"Retry-After: {step['retry_after']}\r\n" if "retry_after" in step else ""
                conn.sendall(f"HTTP/1.1 {step['status']} X\r\n{retry}Content-Type: application/json\r\nContent-Length: {len(text)}\r\n\r\n{text}".encode())

    def close(self):
        self.server.close()


def ok(result):
    return {"status": 200, "body": {"jsonrpc": "2.0", "id": 1, "result": result}}


def err(error):
    return {"status": 200, "body": {"jsonrpc": "2.0", "id": 1, "error": error}}


BUSY = {"status": 429, "body": "busy", "retry_after": "0"}
DROP = {"drop": True}

builds = []
_compile = localnet._compile


def record(payer, instructions, blockhash, limit=None, priority=0):
    message = _compile(payer, instructions, blockhash, limit, priority)
    signed = VersionedTransaction(message, [KP])
    builds.append({"blockhash": str(blockhash), "limit": limit, "priority": priority,
                   "message": b64(to_bytes_versioned(message)),
                   "unsigned": b64(bytes(VersionedTransaction.populate(message, [Signature.default()]))),
                   "signed": b64(bytes(signed)), "signature": str(signed.signatures[0])})
    return message


localnet._compile = record


def plain(value):
    if isinstance(value, tuple):
        owner, data, lamports = value
        return {"owner": owner, "data": b64(data), "lamports": lamports}
    return value


def run(name, fn, args, script, call, exact=True, env=None):
    stub = Stub(script)
    os.environ["PQS_LOCAL_PORT"] = str(stub.port)
    for key, value in (env or {}).items():
        os.environ[key] = value
    localnet._CONNECTIONS.clear()
    localnet._SENT.clear()
    localnet.forget()
    builds.clear()
    rpc = localnet.connect(network.LOCAL)
    try:
        outcome = {"ok": plain(call(rpc))}
    except localnet.Refused as error:
        outcome = {"error": {"kind": "Refused", "text": str(error), "failure": error.failure}}
    except localnet.RPCError as error:
        outcome = {"error": {"kind": "RPCError", "text": str(error), "code": error.code, "posts": error.posts}}
    except (ValueError, KeyError, TypeError) as error:
        outcome = {"error": {"kind": type(error).__name__, "text": str(error)}}
    for key in env or {}:
        del os.environ[key]
    stub.close()
    requests = stub.requests if exact else sorted({raw for _, raw in stub.requests})
    vector = {"name": name, "fn": fn, "args": args, "script": script, "builds": list(builds),
              "exact": exact, "requests": requests, "outcome": outcome}
    with open(os.path.join(OUT, f"{name}.json"), "w") as file:
        json.dump(vector, file, indent=1)
    print(name, json.dumps(outcome)[:120])


def message(limit=None):
    built = _compile(KP.pubkey(), IX, Hash.from_string(HASH), limit)
    return built, b64(bytes(VersionedTransaction.populate(built, [Signature.default()])))


def main():
    slot = [{"commitment": "confirmed"}]
    rpc_call = lambda method, params: (lambda rpc: rpc(method, params))
    a = {"method": "getSlot", "params": slot}
    run("rpc_ok", "rpc", a, {"getSlot": [ok(42)]}, rpc_call("getSlot", slot))
    run("rpc_busy_then_ok", "rpc", a, {"getSlot": [BUSY, BUSY, ok(43)]}, rpc_call("getSlot", slot))
    run("rpc_busy_exhausted", "rpc", a, {"getSlot": [BUSY]}, rpc_call("getSlot", slot))
    run("rpc_drop_then_ok", "rpc", a, {"getSlot": [DROP, ok(44)]}, rpc_call("getSlot", slot))
    run("rpc_drop_twice", "rpc", a, {"getSlot": [DROP]}, rpc_call("getSlot", slot))
    run("rpc_error_object", "rpc", a, {"getSlot": [err({"code": -32602, "message": "Invalid param: 'x'", "data": None})]},
        rpc_call("getSlot", slot))
    run("rpc_http_500", "rpc", a, {"getSlot": [{"status": 500, "body": "no"}]}, rpc_call("getSlot", slot))
    run("rpc_no_result", "rpc", a, {"getSlot": [{"status": 200, "body": {"jsonrpc": "2.0", "id": 1}}]},
        rpc_call("getSlot", slot))
    run("rpc_bad_id", "rpc", a, {"getSlot": [{"status": 200, "body": {"jsonrpc": "2.0", "id": 2, "result": 1}}]},
        rpc_call("getSlot", slot))
    run("rpc_unicode", "rpc", {"method": "getBalance", "params": ["é\"\\\n€😀"]}, {"getBalance": [ok({"value": 1})]},
        rpc_call("getBalance", ["é\"\\\n€😀"]))
    run("rpc_kept_alive", "rpc_twice", a, {"getSlot": [ok(1), ok(2)]},
        lambda rpc: [rpc("getSlot", slot), rpc("getSlot", slot)])

    address = str(Pubkey(bytes([3]) * 32))
    owner = str(Pubkey(bytes([4]) * 32))
    acct = {"data": [b64(b"\x01\x02"), "base64"], "owner": owner, "lamports": 7, "executable": False, "rentEpoch": 0}
    for name, value in [("present", acct), ("absent", None), ("executable", {**acct, "executable": True}),
                        ("bad_data", {**acct, "data": "x"}), ("no_owner", {k: v for k, v in acct.items() if k != "owner"})]:
        run(f"read_account_{name}", "read_account", {"address": address}, {"getAccountInfo": [ok({"value": value})]},
            lambda rpc: localnet.read_account(rpc, Pubkey.from_string(address)))
    run("read_account_rpc_error", "read_account", {"address": address}, {"getAccountInfo": [{"status": 503, "body": ""}]},
        lambda rpc: localnet.read_account(rpc, Pubkey.from_string(address)))

    for name, value in [("ok", {"value": {"blockhash": HASH}}), ("bad", {"value": {"blockhash": "zz"}}), ("none", None)]:
        run(f"blockhash_{name}", "blockhash", {"commitment": "processed"}, {"getLatestBlockhash": [ok(value)]},
            lambda rpc: str(localnet._blockhash(rpc, "processed")))
    payer = str(KP.pubkey())
    for name, value in [("ok", 5000), ("zero", 0), ("null", None)]:
        run(f"base_fee_{name}", "base_fee", {"payer": payer},
            {"getLatestBlockhash": [ok({"value": {"blockhash": HASH}})], "getFeeForMessage": [ok({"value": value})]},
            lambda rpc: localnet.base_fee(rpc, KP.pubkey()))
    for name, value in [("ok", {"value": 12}), ("negative", {"value": -1}), ("missing", {})]:
        run(f"fee_balance_{name}", "fee_balance", {"payer": payer}, {"getBalance": [ok(value)]},
            lambda rpc: localnet.fee_balance(rpc, KP.pubkey()))
    for name, value in [("ok", 890880), ("bool", True)]:
        run(f"minimum_balance_{name}", "minimum_balance", {"space": 93}, {"getMinimumBalanceForRentExemption": [ok(value)]},
            lambda rpc: localnet._minimum_balance(rpc, 93))
    for name, value in [("ok", 100), ("high", 2**64 - 150), ("edge", 2**64 - 151)]:
        run(f"current_slot_{name}", "current_slot", {}, {"getSlot": [ok(value)]}, localnet.current_slot)
    for expiry in (100, 101):
        run(f"check_expiry_{expiry}", "check_expiry", {"expiry": expiry}, {"getSlot": [ok(100)]},
            lambda rpc: localnet._check_expiry(rpc, expiry))

    built, unsigned = message(localnet.MAX_CU)
    receipt_addr = Pubkey(bytes([8]) * 32)
    expected = bytes([6]) * 65
    sim = lambda value: {"simulateTransaction": [ok({"context": {"slot": 1}, "value": value})]}
    base = {"err": None, "logs": [], "unitsConsumed": 20000}
    cases = [("ok", base, None), ("small", {**base, "unitsConsumed": 3}, None),
             ("max", {**base, "unitsConsumed": 1_400_000}, None), ("zero", {**base, "unitsConsumed": 0}, None),
             ("refused", {**base, "err": {"InstructionError": [0, {"Custom": 6}]}}, None),
             ("receipt_ok", {**base, "accounts": [{"data": [b64(expected + b"\x00" * 28), "base64"]}]}, True),
             ("receipt_changed", {**base, "accounts": [{"data": [b64(bytes(93)), "base64"]}]}, True),
             ("receipt_absent", {**base, "accounts": [None]}, True),
             ("receipt_bad", {**base, "accounts": [{"data": "x"}]}, True)]
    options = {"commitment": "processed", "minContextSlot": 9}
    for name, value, receipt in cases:
        args = {"unsigned": unsigned, "options": options, "label": "step 2",
                "receipt": [str(receipt_addr), b64(expected)] if receipt else None}
        run(f"simulate_{name}", "simulate", args, sim(value),
            lambda rpc: localnet._simulate(rpc, built, options, "step 2", (receipt_addr, expected) if receipt else None))

    dry = localnet.MessageV1.try_compile(KP.pubkey(), IX, Hash.default(), localnet.TransactionConfig(
        compute_unit_limit=localnet.MAX_CU, loaded_accounts_data_size_limit=64 * 1024 * 1024))
    dry_bytes = b64(bytes(VersionedTransaction.populate(dry, [Signature.default()])))
    for name, value in [("ok", base), ("refused", {**base, "err": "AccountNotFound"})]:
        run(f"dry_run_{name}", "dry_run", {"unsigned": dry_bytes}, sim(value), lambda rpc: localnet.dry_run(rpc, KP.pubkey(), IX))

    tx = VersionedTransaction(built, [KP])
    signature = str(tx.signatures[0])
    bargs = lambda opts: {"wire": b64(bytes(tx)), "signature": signature, "label": "step 1", "options": opts}
    seen = ok({"context": {"slot": 1}, "value": [{"slot": 1, "confirmations": 0, "err": None, "status": {"Ok": None},
                                                    "confirmationStatus": "processed"}]})
    unseen = ok({"context": {"slot": 1}, "value": [None]})
    refusal = err({"code": -32002, "message": "Transaction simulation failed", "data": {"err": "BlockhashNotFound", "logs": []}})
    behind = err({"code": -32016, "message": "Minimum context slot has not been reached"})
    confirmed_opts = {"commitment": "confirmed"}
    fast_opts = {"commitment": "processed", "minContextSlot": 5}
    for name, script, opts in [
            ("ok", {"sendTransaction": [ok(signature)]}, confirmed_opts),
            ("other_signature", {"sendTransaction": [ok(SIG)]}, confirmed_opts),
            ("refused_unseen", {"sendTransaction": [refusal], "getSignatureStatuses": [unseen]}, confirmed_opts),
            ("refused_seen", {"sendTransaction": [refusal], "getSignatureStatuses": [seen]}, confirmed_opts),
            ("refused_after_retry", {"sendTransaction": [DROP, refusal], "getSignatureStatuses": [unseen]}, confirmed_opts),
            ("behind_unseen", {"sendTransaction": [behind], "getSignatureStatuses": [unseen]}, fast_opts),
            ("behind_without_slot", {"sendTransaction": [behind]}, confirmed_opts),
            ("status_fails", {"sendTransaction": [refusal], "getSignatureStatuses": [{"status": 500, "body": ""}]}, confirmed_opts),
            ("other_error", {"sendTransaction": [err({"code": -32005, "message": "Node is unhealthy"})]}, confirmed_opts)]:
        run(f"broadcast_{name}", "broadcast", bargs(opts), script,
            lambda rpc: localnet._broadcast(rpc, tx, "step 1", dict(opts)))

    status = lambda level, error=None: {"slot": 3, "confirmations": None, "err": error, "status": {"Ok": None},
                                        "confirmationStatus": level}
    statuses = lambda *values: ok({"context": {"slot": 3}, "value": list(values)})
    submit_script = lambda waits: {"getLatestBlockhash": [ok({"value": {"blockhash": HASH, "lastValidBlockHeight": 9}})],
                                   "simulateTransaction": [ok({"value": base})], "sendTransaction": [ok("PLACEHOLDER")],
                                   "getSignatureStatuses": waits}
    probe_signature = None
    for name, waits, price in [("ok", [statuses(None), statuses(status("processed")), statuses(status("confirmed"))], 0),
                               ("priced", [statuses(status("finalized"))], 3_000_000),
                               ("failed", [statuses(status("confirmed", {"InstructionError": [0, {"Custom": 1}]}))], 0)]:
        builds.clear()
        script = submit_script(waits)
        limit = 20000 + 1000
        final = _compile(KP.pubkey(), IX, Hash.from_string(HASH), limit, localnet._priority(limit, price))
        script["sendTransaction"] = [ok(str(VersionedTransaction(final, [KP]).signatures[0]))]
        run(f"submit_{name}", "submit", {"label": "step 3", "price": price}, script,
            lambda rpc: localnet.submit(rpc, "step 3", IX, KP, price))

    sigs = [signature, SIG]
    run("wait_processed", "wait", {"signatures": sigs[:1], "processed": True},
        {"getSignatureStatuses": [statuses(None), statuses(status("processed"))]},
        lambda rpc: localnet._wait(rpc, sigs[:1], processed=True))
    run("wait_two", "wait", {"signatures": sigs, "processed": False},
        {"getSignatureStatuses": [statuses(status("confirmed"), None), statuses(status("confirmed"), status("finalized"))]},
        lambda rpc: localnet._wait(rpc, sigs))
    run("wait_bad_status", "wait", {"signatures": sigs[:1], "processed": False},
        {"getSignatureStatuses": [statuses({"slot": 3, "confirmationStatus": "rooted", "err": None})]},
        lambda rpc: localnet._wait(rpc, sigs[:1]))
    run("wait_wrong_length", "wait", {"signatures": sigs[:1], "processed": False},
        {"getSignatureStatuses": [statuses(None, None)]}, lambda rpc: localnet._wait(rpc, sigs[:1]))

    def never(rpc):
        localnet._broadcast(rpc, tx, "step 1", {"commitment": "confirmed"})
        return localnet._wait(rpc, [signature])
    run("wait_never", "broadcast_wait", {**bargs({"commitment": "confirmed"})},
        {"sendTransaction": [ok(signature)], "getSignatureStatuses": [statuses(None)]}, never, exact=False)

    account = Pubkey(bytes([4]) * 32)
    record_tx = {"meta": {"err": None, "fee": 5000, "preBalances": [100000, 10, 1], "postBalances": [96000, 20, 1]},
                 "transaction": {"signatures": [SIG], "message": {"accountKeys": [str(account), address, str(Pubkey(bytes([2]) * 32))]}}}
    for name, value, acct_key, fee_payer in [
            ("payer", record_tx, account, True), ("other", record_tx, Pubkey(bytes([3]) * 32), False),
            ("negative", record_tx, account, False), ("absent", record_tx, Pubkey(bytes([1]) * 32), False),
            ("missing", None, account, False),
            ("duplicate", {**record_tx, "transaction": {"signatures": [SIG], "message": {"accountKeys": [str(account)] * 3}}}, account, False),
            ("failed", {**record_tx, "meta": {**record_tx["meta"], "err": "X"}}, account, False)]:
        run(f"settled_{name}", "settled", {"signature": SIG, "account": str(acct_key), "fee_payer": fee_payer},
            {"getTransaction": [ok(value)]}, lambda rpc: localnet.settled(rpc, SIG, acct_key, fee_payer))

    genesis = HASH
    program = {"executable": True, "owner": network.UPGRADEABLE_LOADER, "lamports": 1, "data": ["", "base64"]}
    for name, answer, account_value in [("ok", genesis, program), ("other_network", SIG[:44], program),
                                        ("not_executable", genesis, {**program, "executable": False}),
                                        ("missing", genesis, None)]:
        run(f"verify_{name}", "verify", {"genesis": genesis},
            {"getGenesisHash": [ok(answer)], "getAccountInfo": [ok({"value": account_value})]},
            lambda rpc: network.verify(rpc, network.LOCAL), env={"PQS_LOCAL_GENESIS": genesis})
    run("verify_no_genesis", "verify", {"genesis": None}, {"getGenesisHash": [ok(genesis)]},
        lambda rpc: network.verify(rpc, network.LOCAL))


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    os.environ.pop("PQS_LOCAL_GENESIS", None)
    main()
    sys.stdout.flush()
