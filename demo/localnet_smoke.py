#!/usr/bin/env python3
"""Print finalized public evidence from a fresh loopback Agave wallet smoke run."""

import base64
import http.client
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.signature import Signature
from solders.transaction import VersionedTransaction

HOST = "127.0.0.1"
WALLET_CLI = Path(__file__).resolve().parents[1] / "client" / "wallet.py"
SYSTEM, WALLET, VERIFIER, STAGER = (
    Pubkey.from_bytes(bytes([tag]) * 32) for tag in (0, 0x60, 0x50, 0x52)
)
DEPOSIT, PAYMENT = 10_000_000, 2_000_000
VAULT_SIZE, STAGE_SIZE = 81, 7856


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run_cli(label, command, timeout, env=None):
    started = time.monotonic()
    try:
        result = subprocess.run(
            command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL, text=True, timeout=timeout, env=env,
        )
    except (OSError, subprocess.TimeoutExpired):
        raise RuntimeError(f"{label} failed to launch or timed out") from None
    require(result.returncode == 0, f"{label} exited with status {result.returncode}")
    return result.stdout.strip(), round((time.monotonic() - started) * 1000)


def smoke():
    require(bool(os.environ.get("PQS_LOCAL_FEE_PAYER")), "set PQS_LOCAL_FEE_PAYER to a test keypair JSON")
    sponsor = Path(os.environ["PQS_LOCAL_FEE_PAYER"]).absolute()
    port_text = os.environ.get("PQS_LOCAL_PORT", "8899")
    require(port_text.isascii() and port_text.isdecimal() and len(port_text) <= 5,
            "PQS_LOCAL_PORT must be a valid TCP port")
    port = int(port_text)
    require(1 <= port <= 65535, "PQS_LOCAL_PORT must be a valid TCP port")
    cli = os.environ.get("SOLANA_CLI") or "solana"
    cli_env = {**os.environ, "NO_PROXY": HOST, "no_proxy": HOST}

    def rpc(method, params=None, timeout=4):
        conn = http.client.HTTPConnection(HOST, port, timeout=timeout)
        try:
            request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}
            conn.request("POST", "/", json.dumps(request), {"Content-Type": "application/json"})
            with conn.getresponse() as response:
                require(response.status == 200, f"{method} returned HTTP {response.status}")
                reply = json.load(response)
            require(reply.get("id") == 1 and not reply.get("error"), f"{method} returned an RPC error")
            return reply["result"]
        except (OSError, http.client.HTTPException):
            raise RuntimeError(f"{method} failed on loopback") from None
        finally:
            conn.close()

    def transaction(signature, commitment, deadline):
        options = {"encoding": "base64", "maxSupportedTransactionVersion": 1,
                   "commitment": commitment}
        while (remaining := deadline - time.monotonic()) > 0:
            result = rpc("getTransaction", [signature, options], min(4, remaining))
            if result is not None:
                meta = result["meta"]
                require(meta["err"] is None, f"transaction failed: {signature}")
                encoded, encoding = result["transaction"]
                require(encoding == "base64", "unexpected transaction encoding")
                wire = base64.b64decode(encoded, validate=True)
                tx = VersionedTransaction.from_bytes(wire)
                signatures = [str(item) for item in tx.signatures]
                signer_count = tx.message.header.num_required_signatures
                require(len(signatures) == signer_count and signatures[0] == signature,
                        "returned transaction signatures do not match")
                evidence = {
                    "signature": signature, "signatures": signatures, "status": commitment,
                    "slot": result["slot"], "version": result["version"], "wire_bytes": len(wire),
                    "compute_units": meta["computeUnitsConsumed"], "fee_lamports": meta["fee"],
                    "signers": [str(key) for key in tx.message.account_keys[:signer_count]],
                }
                return tx.message, meta, evidence
            time.sleep(min(0.25, max(0, deadline - time.monotonic())))
        raise RuntimeError(f"transaction did not reach {commitment}: {signature}")

    def account_state(account):
        require(account is not None, "expected account is missing")
        encoded, encoding = account["data"]
        require(encoding == "base64" and account["executable"] is False, "unexpected account form")
        return account["owner"], account["lamports"], base64.b64decode(encoded, validate=True)

    confirmed = {"commitment": "confirmed", "encoding": "base64"}
    finalized = {"commitment": "finalized", "encoding": "base64"}
    runtime = rpc("getVersion")
    genesis = rpc("getGenesisHash")
    rent = {
        name: rpc("getMinimumBalanceForRentExemption", [size, {"commitment": "finalized"}])
        for name, size in (("system_account", 0), ("vault", VAULT_SIZE), ("stage", STAGE_SIZE))
    }

    with tempfile.TemporaryDirectory() as temp:
        pem = str(Path(temp) / "wallet.pem")
        wallet = [sys.executable, str(WALLET_CLI)]
        vault, new_ms = run_cli("wallet new", [*wallet, "new", pem], 15)
        address, address_ms = run_cli("wallet address", [*wallet, "address", pem], 15)
        require(vault == str(Pubkey.from_string(vault)) == address, "wallet address mismatch")
        recipient = str(Keypair().pubkey())
        initial = rpc("getMultipleAccounts", [[vault, recipient], confirmed])["value"]
        require(initial == [None, None], "vault and recipient must start absent")

        output, transfer_ms = run_cli("solana transfer", [
            cli, "--config", "/dev/null", "--url", f"http://{HOST}:{port}",
            "--commitment", "confirmed", "--keypair", str(sponsor), "transfer", vault, "0.01",
            "--allow-unfunded-recipient", "--output", "json-compact",
        ], 45, cli_env)
        inbound_sig = str(Signature.from_string(json.loads(output)["signature"]))
        msg, _, inbound = transaction(inbound_sig, "confirmed", time.monotonic() + 5)
        require(len(inbound["signers"]) == 1, "inbound transfer must have one sender signer")
        sender, = inbound["signers"]
        keys = msg.account_keys
        require(any(
            keys[ix.program_id_index] == SYSTEM
            and [str(keys[index]) for index in ix.accounts] == [sender, vault]
            and ix.data == b"\x02\0\0\0" + DEPOSIT.to_bytes(8, "little")
            for ix in msg.instructions
        ), "inbound transaction did not transfer the exact amount from the sender")
        prefunded = rpc("getAccountInfo", [vault, confirmed])["value"]
        require(account_state(prefunded) == (str(SYSTEM), DEPOSIT, b""),
                "prefunded vault must be System-owned with zero data and 10,000,000 lamports")

        output, send_ms = run_cli("wallet send", [*wallet, "send", pem, recipient, str(PAYMENT)], 120)
        sent = json.loads(output)
        withdrawal_sigs = [str(Signature.from_string(sig)) for sig in sent["transactions"]]
        require(len(withdrawal_sigs) == 3 and len(set([inbound_sig, *withdrawal_sigs])) == 4
                and sent["signature"] == withdrawal_sigs[-1], "unexpected withdrawal signatures")

    started = time.monotonic()
    deadline = started + 43
    _, _, inbound = transaction(inbound_sig, "finalized", deadline)
    packets = [transaction(sig, "finalized", deadline) for sig in withdrawal_sigs]
    finalized_ms = round((time.monotonic() - started) * 1000)
    withdrawal = [evidence for _, _, evidence in packets]
    require(all(row["version"] == 1 and len(row["signers"]) == 2
                and row["signers"][0] == sender for row in withdrawal), "unexpected withdrawal signers")
    stage = withdrawal[0]["signers"][1]
    require(all(row["signers"][1] == stage for row in withdrawal), "staging signer changed")
    # The second signer is also the second entry in each balance array.
    stage_balances = [[meta["preBalances"][1], meta["postBalances"][1]] for _, meta, _ in packets]
    stage_rent = rent["stage"]
    require(stage_balances == [[0, stage_rent], [stage_rent, stage_rent], [stage_rent, 0]],
            "staging rent and cleanup do not match transaction metadata")

    accounts = rpc("getMultipleAccounts", [[vault, recipient, stage], finalized])
    require(accounts["context"]["slot"] >= max(row["slot"] for row in [inbound, *withdrawal]),
            "account snapshot predates the finalized transactions")
    vault_account, recipient_account, stage_account = accounts["value"]
    require(stage_account is None, "staging account still exists")
    owner, balance, state = account_state(vault_account)
    require(owner == str(WALLET) and balance == DEPOSIT - PAYMENT and len(state) == VAULT_SIZE,
            "unexpected finalized vault owner, balance or size")
    public_key = state[40:72]
    domain = b"\x42" * 32
    pda, bump = Pubkey.find_program_address([b"quantu-keep-v1", domain, public_key], WALLET)
    nonce = int.from_bytes(state[72:80], "little")
    require(state[:40] == b"QKEEPV01" + domain and any(public_key)
            and str(pda) == vault and state[80] == bump and nonce == 1,
            "unexpected finalized vault identity or nonce")
    require(account_state(recipient_account) == (str(SYSTEM), PAYMENT, b""),
            "recipient did not end with exactly 2,000,000 lamports")

    totals = ("wire_bytes", "compute_units", "fee_lamports")
    return {
        "rpc": f"http://{HOST}:{port}", "getVersion": runtime, "genesis_hash": genesis,
        "program_ids": {"system": str(SYSTEM), "wallet": str(WALLET),
                        "verifier": str(VERIFIER), "stager": str(STAGER)},
        "inbound": {**inbound, "lamports": DEPOSIT, "confirmed_vault_owner": str(SYSTEM),
                    "confirmed_vault_data_bytes": 0},
        "withdrawal": {"signature": withdrawal_sigs[-1], "transactions": withdrawal, "lamports": PAYMENT,
                       "totals": {field: sum(row[field] for row in withdrawal) for field in totals}},
        "totals": {field: sum(row[field] for row in [inbound, *withdrawal]) for field in totals},
        "finalized_account_snapshot_slot": accounts["context"]["slot"],
        "ending_balances": {"vault_lamports": balance, "recipient_lamports": PAYMENT, "stage_lamports": 0},
        "vault": {"pda": vault, "bump": bump, "owner": owner, "data_bytes": len(state),
                  "nonce": nonce, "pq_public_key_hex": public_key.hex()},
        "recipient": recipient, "stage": {"address": stage, "closed": True, "pre_post": stage_balances},
        "minimum_rent_exempt_lamports": rent,
        "wall_ms": {"wallet_new": new_ms, "wallet_address": address_ms, "solana_transfer": transfer_ms,
                    "wallet_send": send_ms, "finalization_wait": finalized_ms},
    }


if __name__ == "__main__":
    try:
        print(json.dumps(smoke(), separators=(",", ":")))
    except RuntimeError as error:
        sys.exit(f"localnet smoke failed: {error}")
    except Exception as error:
        sys.exit(f"localnet smoke failed: malformed configuration or evidence ({type(error).__name__})")
