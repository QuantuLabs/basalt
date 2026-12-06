"""Record the send pipeline of the Python client against a scripted RPC stub. Run from the work-tree root with PYTHONPATH=client.

These flows compare the two clients' requests, timing rules and texts; their wallet requests are synthetic bytes that
the program never runs."""

import base64
import hashlib
import json
import os
import shutil
import struct
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM

import localnet
import network
import wallet

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vectors", "flows.json")
PROGRAM = Pubkey(bytes([0x60]) * 32)
DOMAIN = bytes([0x42]) * 32
SLOT = 1000
CONTEXT = b"Basalt/wallet/2"


def blob(label, n):
    return b"".join(hashlib.sha256(b"basalt-flow" + label.encode() + struct.pack("<I", k)).digest()
                    for k in range((n + 31) // 32))[:n]


KEY = blob("pq", 32)
PAYER = Keypair.from_seed(blob("payer", 32))
VAULT, BUMP = Pubkey.find_program_address([b"quantu-keep-v1", DOMAIN, KEY], PROGRAM)
RECIPIENT = Pubkey(blob("recipient", 32))
PROOF = blob("proof", 7856)


def shrink(value):
    if isinstance(value, dict):
        return {k: shrink(v) for k, v in value.items()}
    if isinstance(value, list):
        return [shrink(v) for v in value]
    if isinstance(value, str) and len(value) > 128:
        return "sha256:" + hashlib.sha256(value.encode()).hexdigest()
    return value


def answer(script, request):
    """The stub rule shared with the Rust test: per-method queues, the last answer of a queue repeats."""
    method, params = request["method"], request["params"]
    if method == "getSignatureStatuses" and len(params) > 1 and "getSignatureStatuses+history" in script:
        method = "getSignatureStatuses+history"
    queue = script.get(method)
    if not queue:
        raise AssertionError(f"unscripted {method}")
    entry = queue.pop(0) if len(queue) > 1 else queue[0]
    if "http" in entry:
        return entry["http"], None
    if entry.get("close_folder"):
        os.chmod(answer.folder, 0o500)
    if "pending_file" in entry:
        write_pending(answer.folder, entry["pending_file"])
    if entry.get("stop"):
        answer.stops.append(localnet.stop_text())
    if "rent" in entry:
        return 200, {"result": (128 + params[0]) * 6960}
    if "echo" in entry:
        tx = base64.b64decode(params[0])
        return 200, {"result": str(_signature(tx))}
    if "error" in entry:
        return 200, {"error": entry["error"]}
    return 200, {"result": entry["result"]}


answer.folder = None
answer.stops = []


def write_pending(folder, fields):
    path = os.path.join(folder, f"pending-{VAULT}")
    with open(path, "w") as file:
        file.write(f"wallet={VAULT}\nnetwork=local\nrequest={fields['request']}\nlast_slot={fields['last_slot']}\n"
                   f"last_block_height={fields['last_block_height']}\n")
    os.chmod(path, 0o600)


def _signature(tx):
    from solders.signature import Signature
    return Signature.from_bytes(tx[-64:])


class Stub:
    def __init__(self):
        self.script, self.log, self.lock = {}, [], threading.Lock()
        stub = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def do_POST(self):
                body = self.rfile.read(int(self.headers["Content-Length"]))
                request = json.loads(body)
                with stub.lock:
                    stub.log.append({"sha256": hashlib.sha256(body).hexdigest(), "body": shrink(request)})
                    status, reply = answer(stub.script, request)
                data = b"" if reply is None else json.dumps({"jsonrpc": "2.0", "id": 1, **reply}).encode()
                self.send_response(status)
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, *args):
                pass

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        os.environ["PQS_LOCAL_PORT"] = str(self.server.server_address[1])


def account(owner, data, lamports, at=SLOT):
    return {"result": {"context": {"slot": at}, "value": {
        "data": [base64.b64encode(data).decode(), "base64"], "owner": str(owner), "lamports": lamports,
        "executable": False, "rentEpoch": 0, "space": len(data)}}}


NONE = {"result": {"context": {"slot": SLOT}, "value": None}}


def vault_account(size, nonce, balance, at=SLOT):
    state = b"QKEEPV01" + DOMAIN + KEY + struct.pack("<Q", nonce) + bytes([BUMP])
    if size == 121:
        state += blob("head", 32) + struct.pack("<Q", 5000)
    return account(PROGRAM, state, balance, at)


def epoch(slot, height=1900):
    return {"result": {"absoluteSlot": slot, "blockHeight": height, "epoch": 0, "slotIndex": slot,
                       "slotsInEpoch": 432_000}}


def status(slot, conf="confirmed", err=None):
    return {"slot": slot, "confirmations": None, "err": err, "status": {"Ok": None} if err is None else {"Err": err},
            "confirmationStatus": conf}


def statuses(*values):
    return {"result": {"context": {"slot": SLOT}, "value": list(values)}}


def hashes(n):
    return [{"result": {"context": {"slot": SLOT}, "value": {
        "blockhash": str(Pubkey(blob(f"hash{i}", 32))), "lastValidBlockHeight": 2000}}} for i in range(n)]


def simulated(units, receipt=None):
    value = {"err": None, "logs": [], "unitsConsumed": units}
    if receipt is not None:
        value["accounts"] = [None if receipt is False else {
            "data": [base64.b64encode(receipt + bytes(28)).decode(), "base64"], "owner": str(PROGRAM),
            "lamports": 1, "executable": False}]
    return {"result": {"context": {"slot": SLOT}, "value": value}}


def build(address, expiry):
    nonce = build.nonce
    ix = Instruction(PROGRAM, b"\x01" + struct.pack("<QQQ", 12345, nonce, expiry), [
        AccountMeta(VAULT, False, True), AccountMeta(RECIPIENT, False, True), AccountMeta(address, False, False)])
    return [ix], b"request" + struct.pack("<QQ", nonce, expiry)


def expected_receipt(nonce, expiry):
    digest = hashlib.sha256(b"request" + struct.pack("<QQ", nonce, expiry)).digest()
    return b"\x06" + KEY + hashlib.sha256(b"\x00" + bytes([len(CONTEXT)]) + CONTEXT + digest).digest()


def receipt_owned(balance, nonce):
    return account(PROGRAM, b"\x01" + bytes(92), balance)


BASE = {"getMinimumBalanceForRentExemption": [{"rent": True}], "getFeeForMessage": [{"result": {"context": {"slot": SLOT}, "value": 5000}}],
        "getBalance": [{"result": {"context": {"slot": SLOT}, "value": 10 ** 10}}], "getSlot": [{"result": SLOT}],
        "getEpochInfo": [epoch(SLOT)], "sendTransaction": [{"echo": True}]}


def relay_case(name, vault=None, receipt=None, price=0, expiry=None, new_account_rent=0, pipeline=True, burst=True,
               pending=None, hang=False, folder_closed=False, **answers):
    nonce = 0 if vault is None else vault[1]
    script = {**{k: list(v) for k, v in BASE.items()},
              "getAccountInfo": [NONE if vault is None else vault_account(*vault), receipt or NONE,
                                 NONE if vault is None else vault_account(*vault)]}
    script.update(answers)
    return {"name": name, "kind": "relay", "vault": vault, "price": price, "expiry": expiry,
            "new_account_rent": new_account_rent, "pipeline": pipeline, "burst": burst, "nonce": nonce,
            "pending": pending, "hang": hang, "folder_closed": folder_closed, "script": script}


OK3 = statuses(status(1001), status(1001), status(1002))


def PENDING(request, last_slot, last_block_height=2000):
    return {"request": request, "last_slot": last_slot, "last_block_height": last_block_height}

EXP = expected_receipt
STOP_HERE = {"echo": True, "stop": True}
FEE_STOP = {"result": {"context": {"slot": SLOT}, "value": 5000}, "stop": True}
CASES = [
    relay_case("stop_stages_burst", vault=(81, 4, 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[OK3],
               getFeeForMessage=[FEE_STOP, BASE["getFeeForMessage"][0]],
               sendTransaction=[STOP_HERE, {"echo": True}, STOP_HERE, {"echo": True}]),
    relay_case("stop_stages_sequential", vault=(81, 2, 10 ** 9), price=1000, pipeline=False, burst=False,
               getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), simulated(400_000, EXP(2, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001)), statuses(status(1001), status(1002)),
                                     statuses(status(1003))],
               getFeeForMessage=[FEE_STOP, BASE["getFeeForMessage"][0]],
               sendTransaction=[STOP_HERE, {"echo": True}, STOP_HERE, {"echo": True}]),
    relay_case("first_burst", getLatestBlockhash=hashes(2), simulateTransaction=[simulated(90_000)],
               getSignatureStatuses=[OK3]),
    relay_case("later_burst", vault=(81, 4, 3 * 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[OK3], new_account_rent=890_880),
    relay_case("pipeline", vault=(121, 7, 10 ** 9), price=1000, getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), simulated(400_000, EXP(7, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001, "processed")),
                                     statuses(status(1001), status(1002)), statuses(status(1003))]),
    relay_case("sequential", vault=(81, 2, 10 ** 9), price=1000, pipeline=False, getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), simulated(400_000, EXP(2, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001)), statuses(status(1001), status(1002)),
                                     statuses(status(1003))]),
    relay_case("sequential_no_burst", vault=(81, 2, 10 ** 9), pipeline=False, burst=False,
               getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), simulated(400_000, EXP(2, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001)), statuses(status(1001), status(1002)),
                                     statuses(status(1003))]),
    relay_case("http429_step2", vault=(81, 3, 10 ** 9), price=10, getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), {"http": 429}, simulated(400_000, EXP(3, 1150)),
                                    simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001, "processed")),
                                     statuses(status(1001), status(1002)), statuses(status(1003))]),
    relay_case("pipeline_behind", vault=(81, 3, 10 ** 9), price=10, getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), {"error": {"code": -32016, "message": "Minimum context slot has not been reached"}},
                                    simulated(400_000, EXP(3, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001, "processed")), statuses(status(1001)),
                                     statuses(status(1002)), statuses(status(1003))]),
    relay_case("pipeline_receipt_changed", vault=(81, 3, 10 ** 9), price=10, getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), simulated(400_000, False), simulated(400_000, EXP(3, 1150)),
                                    simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001, "processed")), statuses(status(1001))]),
    relay_case("burst_retry", vault=(81, 5, 10 ** 9), getLatestBlockhash=hashes(4),
               simulateTransaction=[simulated(80_000), simulated(400_000, EXP(5, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001), status(1001, err={"InstructionError": [0, "InvalidAccountData"]}),
                                              status(1001, err={"InstructionError": [0, "InvalidAccountData"]})),
                                     statuses(status(1002)), statuses(status(1003))]),
    relay_case("burst_retry_three", vault=(81, 5, 10 ** 9), getLatestBlockhash=hashes(3),
               simulateTransaction=[simulated(80_000), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1001), status(1001),
                                              status(1001, err={"InstructionError": [0, "Custom", 9]})),
                                     statuses(status(1003))]),
    relay_case("burst_step1_failed", vault=(81, 5, 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)],
               getSignatureStatuses=[statuses(status(1001, err={"InstructionError": [1, {"Custom": 1}]}),
                                              status(1001, err="x"), status(1001, err="y"))]),
    relay_case("fee_funds_refused", vault=(81, 5, 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)],
               getBalance=[{"result": {"context": {"slot": SLOT}, "value": 10 ** 10}},
                           {"result": {"context": {"slot": SLOT}, "value": 1000}}],
               getSignatureStatuses=[statuses(status(1001), status(1001, err="x"), status(1001, err="y"))]),
    relay_case("expiry_refused", vault=(81, 5, 10 ** 9), expiry=999, getLatestBlockhash=hashes(1)),
    relay_case("expiry_passed_on_retry", vault=(81, 5, 10 ** 9), expiry=1200, getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)], getSlot=[{"result": 1000}, {"result": 1000}, {"result": 1200}],
               getSignatureStatuses=[statuses(status(1001), status(1001, err="x"), status(1001, err="y"))]),
    relay_case("expiry_passed_after_step_one", vault=(81, 2, 10 ** 9), expiry=1200, pipeline=False, burst=False,
               getLatestBlockhash=hashes(2), simulateTransaction=[simulated(80_000)],
               getSlot=[{"result": 1000}, {"result": 1000}, {"result": 1200}],
               getSignatureStatuses=[statuses(status(1001))]),
    relay_case("never_confirms", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2), hang=True,
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[statuses(None, None, None)],
               getEpochInfo=[epoch(SLOT + 151)],
               getAccountInfo=[vault_account(81, 6, 10 ** 9), NONE, vault_account(81, 6, 10 ** 9),
                               vault_account(81, 6, 10 ** 9, SLOT + 151)]),
    relay_case("never_confirms_height", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2), hang=True,
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[statuses(None, None, None)],
               getEpochInfo=[epoch(SLOT + 20, 2001)],
               getAccountInfo=[vault_account(81, 6, 10 ** 9), NONE, vault_account(81, 6, 10 ** 9),
                               vault_account(81, 6, 10 ** 9, SLOT + 20)]),
    relay_case("never_confirms_used", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2), hang=True,
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[statuses(None, None, None)],
               getAccountInfo=[vault_account(81, 6, 10 ** 9), NONE, vault_account(81, 6, 10 ** 9),
                               vault_account(81, 7, 10 ** 9)]),
    relay_case("never_confirms_landed", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2), hang=True,
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[statuses(None, None, None)],
               **{"getSignatureStatuses+history": [statuses(status(1002, "finalized"))]},
               getAccountInfo=[vault_account(81, 6, 10 ** 9), NONE, vault_account(81, 6, 10 ** 9),
                               vault_account(81, 7, 10 ** 9)]),
    relay_case("never_confirms_wallet_behind", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2), hang=True,
               simulateTransaction=[simulated(80_000)], getSignatureStatuses=[statuses(None, None, None)],
               getEpochInfo=[epoch(SLOT + 151)],
               getAccountInfo=[vault_account(81, 6, 10 ** 9), NONE, vault_account(81, 6, 10 ** 9),
                               vault_account(81, 6, 10 ** 9), vault_account(81, 7, 10 ** 9, SLOT + 151)]),
    relay_case("send_unknown", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)],
               sendTransaction=[{"error": {"code": -32005, "message": "Node is unhealthy"}}],
               getEpochInfo=[epoch(SLOT + 151)],
               getAccountInfo=[vault_account(81, 6, 10 ** 9), NONE, vault_account(81, 6, 10 ** 9),
                               vault_account(81, 6, 10 ** 9, SLOT + 151)]),
    relay_case("step1_failed_used", vault=(81, 5, 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)],
               getAccountInfo=[vault_account(81, 5, 10 ** 9), NONE, vault_account(81, 5, 10 ** 9),
                               vault_account(81, 6, 10 ** 9), vault_account(81, 6, 10 ** 9)],
               getSignatureStatuses=[statuses(status(1001, err={"InstructionError": [1, {"Custom": 1}]}),
                                              status(1001, err="x"), status(1001, err="y"))]),
    relay_case("step1_refused_earlier", vault=(81, 5, 10 ** 9),
               getAccountInfo=[vault_account(81, 5, 10 ** 9), NONE, vault_account(81, 5, 10 ** 9),
                               vault_account(81, 5, 10 ** 9), receipt_owned((128 + 93) * 6960, 5),
                               receipt_owned((128 + 93) * 6960, 5), vault_account(81, 5, 10 ** 9)],
               getLatestBlockhash=hashes(6),
               simulateTransaction=[{"result": {"context": {"slot": SLOT}, "value": {
                   "err": {"InstructionError": [0, {"Custom": 0}]}, "logs": [], "unitsConsumed": 0}}},
                   simulated(3_000), simulated(80_000), simulated(400_000, EXP(5, 1150)), simulated(600_000)],
               getSignatureStatuses=[statuses(status(1000)), statuses(status(1001, "processed")),
                                     statuses(status(1001), status(1002)), statuses(status(1003))]),
    relay_case("moved_after_approval", vault=(81, 4, 10 ** 9),
               getAccountInfo=[vault_account(81, 4, 10 ** 9), NONE, vault_account(81, 5, 10 ** 9), NONE],
               getLatestBlockhash=hashes(1)),
    relay_case("pending_used", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150),
               getAccountInfo=[vault_account(81, 4, 10 ** 9), vault_account(81, 5, 10 ** 9)]),
    relay_case("pending_expired", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150),
               getAccountInfo=[vault_account(81, 4, 10 ** 9), vault_account(81, 4, 10 ** 9),
                               vault_account(81, 4, 10 ** 9, SLOT + 151), NONE, vault_account(81, 4, 10 ** 9)],
               getEpochInfo=[epoch(SLOT), epoch(SLOT + 151)], getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(90_000)], getSignatureStatuses=[OK3]),
    relay_case("pending_far_slot_height_passed", vault=(81, 4, 10 ** 9), pending=PENDING(4, 900_000),
               getAccountInfo=[vault_account(81, 4, 10 ** 9), vault_account(81, 4, 10 ** 9),
                               vault_account(81, 4, 10 ** 9, SLOT + 1), NONE, vault_account(81, 4, 10 ** 9)],
               getEpochInfo=[epoch(SLOT, 1990), epoch(SLOT + 1, 2001)], getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(90_000)], getSignatureStatuses=[OK3]),
    relay_case("pending_endpoint_silent", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150),
               getEpochInfo=[{"error": {"code": -32005, "message": "Node is unhealthy"}}]),
    relay_case("pending_height_far_ahead", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150, 9000)),
    relay_case("pending_slot_far_ahead", vault=(81, 4, 10 ** 9), pending=PENDING(4, (1 << 63) - 1)),
    relay_case("pending_slot_ahead_of_wallet", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150),
               getEpochInfo=[epoch(SLOT + 151)],
               getAccountInfo=[vault_account(81, 4, 10 ** 9), vault_account(81, 4, 10 ** 9),
                               vault_account(81, 5, 10 ** 9, SLOT + 151)]),
    relay_case("pending_wallet_read_again", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150),
               getEpochInfo=[epoch(SLOT + 151)],
               getAccountInfo=[vault_account(81, 4, 10 ** 9), vault_account(81, 4, 10 ** 9, SLOT + 150),
                               vault_account(81, 5, 10 ** 9, SLOT + 151)]),
    relay_case("pending_height_stands_still", vault=(81, 4, 10 ** 9), pending=PENDING(4, 1150), hang=True,
               getAccountInfo=[vault_account(81, 4, 10 ** 9)]),
    relay_case("pending_wallet_behind", vault=(81, 4, 10 ** 9), pending=PENDING(5, 1150)),
    relay_case("pending_earlier_landed", vault=(81, 5, 10 ** 9), pending=PENDING(4, 1150),
               getAccountInfo=[vault_account(81, 5, 10 ** 9)]),
    relay_case("done_file_stays", vault=(81, 4, 10 ** 9), pending={}, getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(90_000)], getSignatureStatuses=[OK3],
               sendTransaction=[{"echo": True}, {"echo": True}, {"echo": True, "close_folder": True}]),
    relay_case("other_file_kept", vault=(81, 4, 10 ** 9), pending={}, getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(90_000)], getSignatureStatuses=[OK3],
               sendTransaction=[{"echo": True}, {"echo": True},
                                {"echo": True, "pending_file": PENDING(6, 7777)}]),
    relay_case("folder_closed", vault=(81, 4, 10 ** 9), pending={}, folder_closed=True,
               getLatestBlockhash=hashes(1)),
    relay_case("send_refused_unseen", vault=(81, 6, 10 ** 9), getLatestBlockhash=hashes(2),
               simulateTransaction=[simulated(80_000)],
               sendTransaction=[{"error": {"code": -32002, "message": "Transaction simulation failed",
                                           "data": {"err": "BlockhashNotFound"}}}],
               getSignatureStatuses=[statuses(None)]),
    relay_case("resume_funded", vault=(81, 8, 10 ** 9), receipt=account(SYSTEM, b"", 1000),
               getLatestBlockhash=hashes(2), simulateTransaction=[simulated(90_000)], getSignatureStatuses=[OK3]),
    relay_case("resume_funded_full", vault=(81, 8, 10 ** 9), receipt=account(SYSTEM, b"", 10 ** 7),
               getLatestBlockhash=hashes(2), simulateTransaction=[simulated(90_000)], getSignatureStatuses=[OK3]),
    relay_case("resume_owned", vault=(81, 9, 10 ** 9), receipt=receipt_owned((128 + 93) * 6960, 9),
               getAccountInfo=[vault_account(81, 9, 10 ** 9), receipt_owned((128 + 93) * 6960, 9),
                               vault_account(81, 9, 10 ** 9)],
               getLatestBlockhash=hashes(5),
               simulateTransaction=[simulated(3_000), simulated(80_000), simulated(400_000, EXP(9, 1150)),
                                    simulated(600_000)],
               getSignatureStatuses=[statuses(status(1000)), statuses(status(1001, "processed")),
                                     statuses(status(1001), status(1002)), statuses(status(1003))]),
    relay_case("resume_owned_short", vault=(81, 9, 10 ** 9), receipt=receipt_owned(1000, 9),
               getAccountInfo=[vault_account(81, 9, 10 ** 9), receipt_owned(1000, 9), vault_account(81, 9, 10 ** 9)],
               getLatestBlockhash=hashes(5),
               simulateTransaction=[simulated(3_000), simulated(80_000), simulated(400_000, EXP(9, 1150)),
                                    simulated(600_000)],
               getSignatureStatuses=[statuses(status(1000)), statuses(status(1001, "confirmed")),
                                     statuses(status(1001), status(1002)), statuses(status(1003))]),
    relay_case("resume_used", vault=(81, 9, 10 ** 9), receipt=receipt_owned(1000, 9),
               getAccountInfo=[vault_account(81, 9, 10 ** 9), receipt_owned(1000, 9), vault_account(81, 10, 10 ** 9)],
               getLatestBlockhash=hashes(1), simulateTransaction=[simulated(3_000)],
               getSignatureStatuses=[statuses(status(1000))]),
    relay_case("resume_close_failed_used", vault=(81, 9, 10 ** 9), receipt=receipt_owned(1000, 9),
               getAccountInfo=[vault_account(81, 9, 10 ** 9), receipt_owned(1000, 9), vault_account(81, 10, 10 ** 9),
                               receipt_owned(1000, 9)],
               getLatestBlockhash=hashes(1), simulateTransaction=[simulated(3_000)],
               getSignatureStatuses=[statuses(status(1000, err={"InstructionError": [0, {"Custom": 3}]}))]),
    relay_case("occupied", vault=(81, 9, 10 ** 9), receipt=account(RECIPIENT, b"\x01", 5)),
    relay_case("last_nonce", vault=(81, (1 << 64) - 1, 10 ** 9)),
    {"name": "reclaim", "kind": "reclaim", "nonce": 9, "price": 0, "script": {
        **{k: list(v) for k, v in BASE.items()}, "getAccountInfo": [receipt_owned(900_000, 9)],
        "getLatestBlockhash": hashes(2), "simulateTransaction": [simulated(3_000)],
        "getSignatureStatuses": [statuses(status(1001))],
        "getTransaction": [{"result": {"slot": 1001, "meta": {"err": None, "fee": 5000, "preBalances": [10 ** 9, 900_000],
                                                               "postBalances": [10 ** 9 + 895_000, 0]},
                                       "transaction": {"signatures": ["SIG"], "message": {"accountKeys": []}}}}]}},
    {"name": "reclaim_drops_pending", "kind": "reclaim", "nonce": 9, "price": 0, "pending": PENDING(9, 1150), "script": {
        **{k: list(v) for k, v in BASE.items()}, "getAccountInfo": [receipt_owned(900_000, 9)],
        "getLatestBlockhash": hashes(2), "simulateTransaction": [simulated(3_000)],
        "getSignatureStatuses": [statuses(status(1001))],
        "getTransaction": [{"result": None}]}},
    {"name": "reclaim_94", "kind": "reclaim", "nonce": 9, "price": 0, "script": {
        **{k: list(v) for k, v in BASE.items()}, "getAccountInfo": [account(PROGRAM, bytes(94), 900_000)],
        "getLatestBlockhash": hashes(2), "simulateTransaction": [simulated(3_000)],
        "getSignatureStatuses": [statuses(status(1001))], "getTransaction": [{"result": None}]}},
    {"name": "reclaim_protected", "kind": "reclaim", "nonce": 9, "price": 0,
     "script": {"getAccountInfo": [vault_account(81, 3, 900_000)]}},
    {"name": "reclaim_empty", "kind": "reclaim", "nonce": 3, "price": 0,
     "script": {"getAccountInfo": [account(SYSTEM, b"", 77)]}},
    {"name": "reads", "kind": "reads", "script": {
        **{k: list(v) for k, v in BASE.items()}, "getLatestBlockhash": hashes(4),
        "getAccountInfo": [vault_account(121, 11, 5 * 10 ** 6), vault_account(121, 11, 5 * 10 ** 6), NONE,
                           account(SYSTEM, b"", 10), NONE,
                           account(Pubkey.from_string("Sysvar1111111111111111111111111111111111111"), b"", 1), NONE]}},
]


class NoFloors(dict):
    """The executable keeps a floor only once it has read the endpoint's genesis hash, which these flows never ask."""

    def __setitem__(self, key, value):
        pass


localnet._FLOORS = NoFloors()


def run(stub, case):
    stub.script = json.loads(json.dumps(case["script"]))
    stub.log = []
    answer.stops = []
    localnet._SENT.clear()
    localnet.forget()
    for connection in localnet._CONNECTIONS.values():
        connection.close()
    localnet._CONNECTIONS.clear()
    rpc = localnet.connect(network.LOCAL)
    events = []
    out = {}
    folder = tempfile.mkdtemp() if case.get("pending") is not None else None
    localnet.PENDING_DIR, localnet.PENDING_NETWORK = folder, "local"
    answer.folder = folder
    if folder and case["pending"]:
        write_pending(folder, case["pending"])
    if case.get("folder_closed"):
        os.chmod(folder, 0o500)
    try:
        if case["kind"] == "relay":
            localnet.PIPELINE, localnet.BURST = case["pipeline"], case["burst"]
            vault = localnet._vault_state(rpc, PROGRAM, DOMAIN, KEY, VAULT)
            if case["name"] == "last_nonce":
                vault = localnet.Vault(VAULT, DOMAIN, KEY, vault.balance, (1 << 64) - 1, 81)
            build.nonce = vault.nonce
            out = localnet.relay(
                rpc, PROGRAM, vault, PAYER, build,
                lambda request: (hashlib.sha256(request).digest(), PROOF),
                lambda cost: events.append({"approve": cost}), lambda text: events.append({"progress": text}),
                price=case["price"], expiry=case["expiry"], new_account_rent=case["new_account_rent"])
        elif case["kind"] == "reclaim":
            out = localnet.reclaim(rpc, PROGRAM, PAYER, VAULT, case["nonce"], lambda cost: events.append({"approve": cost}),
                                   case["price"])
        else:
            stored = localnet.stored_vault(rpc, PROGRAM, VAULT)
            out["stored"] = {"balance": stored.balance, "nonce": stored.nonce, "size": stored.size,
                             "head": stored.head.hex(), "expiry": stored.expiry}
            out["fee_budget"] = localnet.fee_budget(rpc, PAYER.pubkey())
            out["sol_balance"] = localnet.sol_balance(rpc, stored)
            out["payee"] = []
            for recipient, amount in [(VAULT, 1), (RECIPIENT, 10 ** 6), (RECIPIENT, 10), (RECIPIENT, 5), (RECIPIENT, 1),
                                      (RECIPIENT, 1)]:
                try:
                    out["payee"].append(wallet.payee_cost(rpc, VAULT, PROGRAM, recipient, amount))
                except ValueError as error:
                    out["payee"].append(str(error))
            out["spendable"] = []
            for amount in (0, 1, 10 ** 9):
                try:
                    wallet.check_spendable(rpc, stored, amount)
                    out["spendable"].append(None)
                except ValueError as error:
                    out["spendable"].append(str(error))
            for funds in ((5, 5), (4, 5), (0, 1234567)):
                try:
                    localnet.check_fee_funds(*funds)
                    out.setdefault("fee_funds", []).append(None)
                except ValueError as error:
                    out.setdefault("fee_funds", []).append(str(error))
            empty = localnet.Vault(VAULT, DOMAIN, KEY, 0, 0, 0)
            for size in (None, 121):
                try:
                    wallet.check_spendable(rpc, empty, 1, size)
                except ValueError as error:
                    out["spendable"].append(str(error))
            try:
                localnet.stored_vault(rpc, PROGRAM, VAULT)
            except ValueError as error:
                out["stored_missing"] = str(error)
        result = {"ok": out}
    except ValueError as error:
        result = {"error": str(error).replace(folder or "\0", "{FOLDER}"), "refused": isinstance(error, localnet.Refused)}
    if folder:
        os.chmod(folder, 0o700)
        result["pending_left"] = sorted(os.listdir(folder))
        shutil.rmtree(folder)
    localnet.PENDING_DIR = None
    if answer.stops:
        result["stops"] = answer.stops
    log = stub.log
    if case.get("hang"):
        methods = [entry["body"]["method"] for entry in log]
        start = methods.index("getSignatureStatuses" if "getSignatureStatuses" in methods else "getEpochInfo")
        tail = {entry["sha256"]: entry for entry in log[start:]}
        log = log[:start] + [tail[key] for key in sorted(tail)]
    return {**case, "events": events, "requests": log, **result}


def main():
    stub = Stub()
    names = os.environ.get("FLOW_CASES")
    cases = [run(stub, case) for case in CASES if not names or case["name"] in names.split(",")]
    stub.server.shutdown()
    for case in cases:
        if case["name"] == "expiry_passed_after_step_one":
            assert [r["body"]["method"] for r in case["requests"]].count("sendTransaction") == 1
            assert case["error"].startswith("This request can no longer land before its last slot 1200.")
            assert "To take back its deposit: ./basalt reclaim" in case["error"]
    with open(OUT, "w") as f:
        json.dump(cases, f, separators=(",", ":"))


if __name__ == "__main__":
    main()
