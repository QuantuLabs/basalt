"""Relay Basalt withdrawals on the selected Solana test network."""

import base64
import hmac
import http.client
import json
import os
import stat
import ssl
import struct
import sys
import time
from functools import partial
from typing import Any, Callable

from solders.hash import Hash, ParseHashError
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.message import MessageV1, TransactionConfig
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM, CreateAccountParams, create_account
from solders.transaction import VersionedTransaction

from network import LOCAL, DEVNET, Profile, verify


SIGNATURE_BYTES = 7856
COMMITMENT = {"commitment": "confirmed"}
RPC_TIMEOUT = 5.0
CONFIRM_TIMEOUT = 30.0
EXPIRY_SLOTS = 150
U64_LIMIT = 1 << 64


def _rpc(profile: Profile, method: str, params: list[Any], timeout: float = RPC_TIMEOUT) -> Any:
    if profile.endpoint is None:
        connection = http.client.HTTPConnection("127.0.0.1", _local_port(), timeout=timeout)
    else:
        if profile.endpoint != DEVNET.endpoint:
            raise ValueError("unknown Basalt RPC endpoint")
        tls = ssl.create_default_context()
        # The python.org macOS installer may omit its OpenSSL CA bundle.
        if sys.platform == "darwin" and not ssl.get_default_verify_paths().cafile and os.path.isfile("/etc/ssl/cert.pem"):
            tls.load_verify_locations("/etc/ssl/cert.pem")
        connection = http.client.HTTPSConnection("api.devnet.solana.com", timeout=timeout, context=tls)
    request = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
    try:
        connection.request("POST", "/", request, {"Content-Type": "application/json"})
        with connection.getresponse() as response:
            if response.status != 200:
                raise ValueError(f"HTTP {response.status}")
            body = response.read(65537)
        if len(body) > 65536:
            raise ValueError("response exceeds 64 KiB")
        reply = json.loads(body)
        if not isinstance(reply, dict) or reply.get("id") != 1:
            raise ValueError("invalid JSON-RPC response")
        if reply.get("error") is not None:
            raise ValueError(str(reply["error"]))
        return reply["result"]
    except (OSError, http.client.HTTPException, ValueError, KeyError) as error:
        raise ValueError(f"Solana RPC {method}: {error}") from error
    finally:
        connection.close()


def _account(rpc, address: Pubkey) -> tuple[str, bytes, int] | None:
    try:
        options = {**COMMITMENT, "encoding": "base64"}
        account = rpc("getAccountInfo", [str(address), options])["value"]
        if account is None:
            return None
        encoded, encoding = account["data"]
        owner, balance = account["owner"], account["lamports"]
        if (encoding != "base64" or account["executable"] is not False
                or not isinstance(owner, str) or type(balance) is not int
                or not 0 <= balance < U64_LIMIT):
            raise ValueError("invalid account fields")
        return owner, base64.b64decode(encoded, validate=True), balance
    except (KeyError, TypeError, ValueError) as error:
        raise ValueError(f"could not read account {address}: {error}") from error


def _payer(env: str = "PQS_LOCAL_FEE_PAYER") -> Keypair:
    path = os.environ.get(env)
    if not path:
        raise ValueError(f"set {env} to an expendable test payer JSON file")
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(fd, "r", encoding="utf-8") as file:
            if not stat.S_ISREG(os.fstat(file.fileno()).st_mode):
                raise ValueError("expected a regular file")
            data = file.read(4097)
        if len(data) > 4096:
            raise ValueError("payer JSON exceeds 4 KiB")
        return Keypair.from_json(data)
    except (OSError, ValueError):
        raise ValueError(f"{env} must reference a readable Solana keypair JSON file") from None


def _submit(rpc, label: str, instructions: list[Instruction], payer: Keypair,
            stage: Keypair) -> str:
    latest = rpc("getLatestBlockhash", [COMMITMENT])
    try:
        blockhash = Hash.from_string(latest["value"]["blockhash"])
    except (KeyError, TypeError, ValueError, ParseHashError) as error:
        raise ValueError(f"{label}: invalid RPC blockhash") from error
    config = TransactionConfig(compute_unit_limit=1_400_000,
                               loaded_accounts_data_size_limit=64 * 1024 * 1024)
    message = MessageV1.try_compile(payer.pubkey(), instructions, blockhash, config)
    tx = VersionedTransaction(message, [payer, stage])
    wire = bytes(tx)
    if len(wire) > 4096:
        raise ValueError(f"{label}: V1 transaction exceeds 4,096 bytes")
    signature = str(tx.signatures[0])
    deadline = time.monotonic() + CONFIRM_TIMEOUT
    try:
        sent = rpc("sendTransaction", [base64.b64encode(wire).decode("ascii"), {
            "encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 0,
        }])
        if sent != signature:
            raise ValueError("RPC returned an unexpected signature")
        while (remaining := deadline - time.monotonic()) > 0:
            reply = rpc("getSignatureStatuses", [[signature]], min(RPC_TIMEOUT, remaining))
            status, = reply["value"]
            if status is not None and status["confirmationStatus"] in ("confirmed", "finalized"):
                failure = status["err"]
                break
            time.sleep(min(0.25, max(0, deadline - time.monotonic())))
        else:
            raise ValueError("confirmation timed out")
    except (ValueError, KeyError, TypeError, KeyboardInterrupt) as error:
        detail = str(error) or "interrupted"
        raise ValueError(f"{label}: outcome unknown for {signature} ({detail}). "
                         "Check this signature before retrying.") from error
    if failure is not None:
        raise ValueError(f"{label}: transaction {signature} failed: {failure}")
    return signature


def _local_port() -> int:
    try:
        port = int(os.environ.get("PQS_LOCAL_PORT", "8899"))
        if not 1 <= port <= 65535:
            raise ValueError
    except ValueError:
        raise ValueError("PQS_LOCAL_PORT must be a TCP port from 1 to 65535") from None
    return port


def _stage_for(payer: Keypair, vault: bytes, nonce: int) -> Keypair:
    scope = b"Basalt/local-stage/1" + vault + struct.pack("<Q", nonce)
    return Keypair.from_seed(hmac.digest(payer.secret(), scope, "sha256"))


def _close(stage_meta: AccountMeta, payer_meta: AccountMeta, stager: Pubkey) -> Instruction:
    return Instruction(stager, b"\x02", [stage_meta, payer_meta])


def reclaim(vault: bytes, nonce: int, *, _profile=LOCAL, _transport=None) -> dict:
    """Return the sponsor's rent for an interrupted upload."""
    rpc = _transport or partial(_rpc, _profile)
    verify(rpc, _profile)
    payer = _payer(_profile.payer_env)
    stager = Pubkey.from_bytes(_profile.stager)
    stage = _stage_for(payer, vault, nonce)
    address = stage.pubkey()
    account = _account(rpc, address)
    if account is None:
        return {"stage": str(address), "refunded_lamports": 0}
    owner, data, rent = account
    if owner != str(stager) or len(data) != SIGNATURE_BYTES:
        raise ValueError(f"unexpected staging account {address}")
    close = _close(AccountMeta(address, True, True), AccountMeta(payer.pubkey(), True, True), stager)
    signature = _submit(rpc, "reclaim staging rent", [close], payer, stage)
    return {"stage": str(address), "refunded_lamports": rent, "signature": signature}


def send(vault: bytes, public_key: bytes, recipient: bytes, amount: int,
         sign_intent: Callable[[int, int], bytes], *, _profile=LOCAL, _transport=None) -> dict:
    """Return the confirmed withdrawal signature, base58 recipient, amount and nonce."""
    if len(public_key) != 32 or not any(public_key):
        raise ValueError("expected a nonzero 32-byte PQ public key")
    if type(amount) is not int or not 0 < amount < U64_LIMIT:
        raise ValueError("expected a positive u64 amount in lamports")
    wallet_id, verifier_id, stager_id = (Pubkey.from_bytes(identity) for identity in
                                (_profile.wallet, _profile.verifier, _profile.stager))
    domain = _profile.domain
    vault_address = Pubkey.from_bytes(vault)
    recipient_address = Pubkey.from_bytes(recipient)
    expected_vault, bump = Pubkey.find_program_address([b"quantu-keep-v1", domain, public_key], wallet_id)
    if vault_address != expected_vault:
        raise ValueError("vault address does not match the deployment domain and PQ public key")
    if recipient_address in (vault_address, SYSTEM, wallet_id, stager_id, verifier_id):
        raise ValueError("invalid withdrawal recipient")
    rpc = _transport or partial(_rpc, _profile)
    verify(rpc, _profile)

    account = _account(rpc, vault_address)
    if account is None or account[2] == 0:
        raise ValueError("fund the vault before sending")
    owner, state, balance = account
    initialize = owner == str(SYSTEM) and not state
    nonce = 0
    if not initialize:
        if (owner != str(wallet_id) or len(state) not in (81, 121)
                or not state.startswith(b"QKEEPV01" + domain + public_key) or state[80] != bump):
            raise ValueError("vault state does not match the expected owner, layout or identity")
        nonce = struct.unpack_from("<Q", state, 72)[0]
    if nonce == U64_LIMIT - 1:
        raise ValueError("vault nonce exhausted")
    vault_rent = rpc("getMinimumBalanceForRentExemption", [len(state) or 81, COMMITMENT])
    if type(vault_rent) is not int or vault_rent < 0:
        raise ValueError("invalid RPC vault rent")
    if balance - vault_rent < amount:
        raise ValueError("vault has insufficient spendable lamports after rent")

    if _account(rpc, recipient_address) is None:
        minimum = rpc("getMinimumBalanceForRentExemption", [0, COMMITMENT])
        if amount < minimum:
            raise ValueError(f"a new recipient needs at least {minimum} lamports")

    payer = _payer(_profile.payer_env)
    payer_meta = AccountMeta(payer.pubkey(), True, True)
    stage = _stage_for(payer, vault, nonce)
    stage_address = stage.pubkey()
    if recipient_address == stage_address:
        raise ValueError("recipient cannot be the staging account")
    stage_meta = AccountMeta(stage_address, True, True)
    stage_account = _account(rpc, stage_address)
    first = []
    vault_meta = AccountMeta(vault_address, False, True)
    if initialize:
        first.append(Instruction(wallet_id, b"\x00" + domain + public_key,
                                 [payer_meta, vault_meta, AccountMeta(SYSTEM, False, False)]))
    if stage_account is None:
        stage_rent = rpc("getMinimumBalanceForRentExemption", [SIGNATURE_BYTES, COMMITMENT])
        if type(stage_rent) is not int or not 0 < stage_rent < U64_LIMIT:
            raise ValueError("invalid RPC staging rent")
        first.append(create_account(CreateAccountParams(
            from_pubkey=payer.pubkey(), to_pubkey=stage_address, lamports=stage_rent,
            space=SIGNATURE_BYTES, owner=stager_id,
        )))
    elif stage_account[0] != str(stager_id) or len(stage_account[1]) != SIGNATURE_BYTES:
        raise ValueError(f"staging account {stage_address} has unexpected owner or size")

    slot = rpc("getSlot", [COMMITMENT])
    if type(slot) is not int or not 0 <= slot < U64_LIMIT - EXPIRY_SLOTS:
        raise ValueError("invalid RPC slot")
    expiry = slot + EXPIRY_SLOTS
    fields = struct.pack("<QQQ", amount, nonce, expiry)
    proof = sign_intent(nonce, expiry)
    if len(proof) != SIGNATURE_BYTES:
        raise ValueError(f"expected a {SIGNATURE_BYTES}-byte signature")

    def write(start: int, end: int) -> Instruction:
        return Instruction(stager_id, b"\x00" + struct.pack("<H", start) + proof[start:end], [stage_meta])

    withdraw = Instruction(wallet_id, b"\x01" + fields, [
        vault_meta, AccountMeta(recipient_address, False, True),
        AccountMeta(stage_address, False, False), AccountMeta(verifier_id, False, False),
    ])
    close = _close(stage_meta, payer_meta, stager_id)
    first_tx = _submit(rpc, "staging packet 1", [*first, write(0, 3300)], payer, stage)
    second_tx = _submit(rpc, "staging packet 2", [write(3300, 6900)], payer, stage)
    final = [write(6900, SIGNATURE_BYTES), withdraw, close]
    signature = _submit(rpc, "withdrawal packet 3", final, payer, stage)
    return {"signature": signature, "transactions": [first_tx, second_tx, signature],
            "recipient": str(recipient_address), "amount": amount, "nonce": nonce + 1}
