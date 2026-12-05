#!/usr/bin/env python3
"""Exercise the Basalt CLI on Agave localnet and emit finalized evidence."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import struct
import statistics
import subprocess
import sys
import tempfile
import time

from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.message import MessageV1
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM, CreateAccountParams, create_account, transfer
from solders.transaction import Transaction, VersionedTransaction

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "client"))
import localnet
import wallet
from assets import MPL_CORE, TOKEN, TOKEN_2022, associated_address, create_ata
from network import LOCAL, verify

PROGRAM = Pubkey.from_bytes(LOCAL.program)
TOKEN_METADATA = Pubkey.from_string("metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s")
DEPOSIT, PAYMENT = 10_000_000, 2_000_000
CONFIRMED = {"commitment": "confirmed"}
FINALIZED = {"commitment": "finalized"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def rpc(method, params=None, timeout=5):
    return localnet._rpc(LOCAL, method, params or [], timeout)


def run_cli(command, *, timeout=110, error=None):
    started = time.monotonic()
    result = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=timeout)
    if error is not None:
        require(result.returncode == 2 and error in result.stderr,
                f"expected refusal {error!r}, got exit {result.returncode}: {result.stderr.strip()}")
    else:
        require(result.returncode == 0, f"{command[0]} exited {result.returncode}: {result.stderr.strip()}")
    return result.stdout.strip(), started, time.monotonic()


def account(address, commitment=FINALIZED):
    value = rpc("getAccountInfo", [str(address), {**commitment, "encoding": "base64"}])["value"]
    if value is None:
        return None
    encoded, encoding = value["data"]
    require(encoding == "base64" and value["executable"] is False, "unexpected account encoding")
    return value["owner"], value["lamports"], base64.b64decode(encoded, validate=True)


def vault_state(vault, commitment=FINALIZED):
    owner, balance, data = account(vault, commitment)
    key = data[40:72]
    address, bump = Pubkey.find_program_address([wallet.VAULT_SEED, LOCAL.domain, key], PROGRAM)
    require(owner == str(PROGRAM) and len(data) in (81, 121) and data[:40] == b"QKEEPV01" + LOCAL.domain
            and any(key) and address == vault and data[80] == bump, "unexpected vault identity or layout")
    return {"pda": str(vault), "owner": owner, "lamports": balance, "data_bytes": len(data),
            "nonce": struct.unpack_from("<Q", data, 72)[0], "bump": bump, "pq_public_key_hex": key.hex()}


def finalized_transactions(signatures, observed=None):
    observed = dict(observed or {})
    waiting = set(signatures) - observed.keys()
    deadline = time.monotonic() + 65
    while waiting and time.monotonic() < deadline:
        batch = list(waiting)
        statuses = rpc("getSignatureStatuses", [batch])["value"]
        for signature, status in zip(batch, statuses, strict=True):
            if status and status["confirmationStatus"] == "finalized":
                observed[signature] = time.monotonic()
                waiting.remove(signature)
        if waiting:
            time.sleep(0.25)
    require(not waiting, f"finalization timed out for {sorted(waiting)}")
    results = []
    for signature in signatures:
        result = rpc("getTransaction", [signature, {
            **FINALIZED, "encoding": "base64", "maxSupportedTransactionVersion": 1,
        }])
        require(result is not None, f"finalized transaction is missing: {signature}")
        meta = result["meta"]
        encoded, encoding = result["transaction"]
        require(encoding == "base64", "unexpected transaction encoding")
        wire = base64.b64decode(encoded, validate=True)
        tx = VersionedTransaction.from_bytes(wire)
        require(str(tx.signatures[0]) == signature, "unexpected transaction signature")
        message = tx.message
        signers = message.account_keys[:message.header.num_required_signatures]
        row = {"signature": signature, "signers": list(map(str, signers)), "status": "finalized",
               "slot": result["slot"], "version": result["version"], "wire_bytes": len(wire),
               "compute_units": meta["computeUnitsConsumed"], "fee_lamports": meta["fee"], "err": meta["err"]}
        results.append((tx, meta, row, observed[signature]))
    return results


def balance_delta(entry, key):
    tx, meta, _, _ = entry
    index = tx.message.account_keys.index(key)
    return [meta["preBalances"][index], meta["postBalances"][index]]


def instrument_cli(trace, mode, args):
    """Observe the normal CLI at the RPC boundary and exercise interruption or refusal."""
    require(mode in ("observe", "sequential", "pipelined", "interrupt", "changed-amount", "receipt-race", "wide",
                     "burst-retry")
            and "--local" in args and "--devnet" not in args, "instrumentation requires loopback")
    original_rpc = localnet._rpc
    original_send = localnet._send_step
    original_broadcast = localnet._broadcast
    original_wait = localnet._wait
    records = {}
    events = []
    localnet.PIPELINE = mode != "sequential"
    localnet.BURST = mode in ("observe", "wide", "burst-retry")

    def observe(profile, method, params, timeout=5):
        require(profile == LOCAL, "local smoke may only use loopback")
        if method == "sendTransaction":
            tx = VersionedTransaction.from_bytes(base64.b64decode(params[0], validate=True))
            signature = str(tx.signatures[0])
            records[signature] = {"signature": signature, "submitted": time.monotonic(),
                                  "commitment": params[1]["preflightCommitment"]}
        try:
            result = original_rpc(profile, method, params, timeout)
        except localnet.RPCError as error:
            events.append({"method": method, "code": error.code})
            raise
        if method == "getSignatureStatuses":
            now = time.monotonic()
            for signature, status in zip(params[0], result["value"], strict=True):
                if signature in records and status and status["confirmationStatus"] in ("confirmed", "finalized"):
                    records[signature].setdefault("confirmed", now)
        return result

    def send(rpc, label, instructions, payer, price, **options):
        if mode == "interrupt" and label == "step 2":
            localnet._wait(rpc, list(records))
            raise ValueError("Send stopped after step 1.")
        if mode == "receipt-race" and label == "step 2" and options.get("commitment") == "processed":
            options["min_slot"] += 500
        if mode == "burst-retry" and label == "step 2" and "limit" in options:
            options["limit"] = 20_000
        return original_send(rpc, label, instructions, payer, price, **options)

    def wait(rpc, signatures, *, processed=False):
        statuses = original_wait(rpc, signatures, processed=processed)
        if mode == "receipt-race" and processed:
            statuses = [{**status, "confirmationStatus": "processed"} for status in statuses]
        return statuses

    def broadcast(rpc, tx, label, options):
        if mode != "changed-amount" or label != "step 3":
            return original_broadcast(rpc, tx, label, options)
        message = tx.message
        keys = message.account_keys
        instructions = []
        for ix in message.instructions:
            data = ix.data
            if keys[ix.program_id_index] == PROGRAM and data[0] == 1:
                amount, = struct.unpack_from("<Q", data, 1)
                data = b"\x01" + struct.pack("<Q", amount + 1) + data[9:]
            accounts = [AccountMeta(keys[i], message.is_signer(i), message.is_maybe_writable(i)) for i in ix.accounts]
            instructions.append(Instruction(keys[ix.program_id_index], data, accounts))
        payer = localnet._payer()
        changed = MessageV1.try_compile(payer.pubkey(), instructions, message.recent_blockhash, message.config)
        tx = VersionedTransaction(changed, [payer])

        def send_changed(method, params, timeout=5):
            if method == "sendTransaction":
                params[1]["skipPreflight"] = True
            return rpc(method, params, timeout)

        return original_broadcast(send_changed, tx, label, options)

    if mode == "wide":
        original_execute_builder = wallet.execute_builder

        def wide(vault, program, payer, call, setup=()):
            extra = [AccountMeta(Keypair().pubkey(), False, False) for _ in range(48 - len(call.accounts))]
            return original_execute_builder(vault, program, payer,
                                            Instruction(call.program_id, call.data, [*call.accounts, *extra]), setup)

        wallet.execute_builder = wide

    localnet._rpc = observe
    localnet._send_step = send
    localnet._wait = wait
    localnet._broadcast = broadcast
    try:
        wallet.main(args)
    finally:
        Path(trace).write_text(json.dumps({"records": list(records.values()), "events": events}))


def smoke(state, elf, fixture, prefund_key):
    verify(rpc, LOCAL)
    runtime = rpc("getVersion")
    require(runtime["solana-core"] == "4.2.1", "expected Agave 4.2.1")
    sponsor_key = localnet._payer()
    sponsor = sponsor_key.pubkey()
    url = f"http://127.0.0.1:{localnet._local_port()}"
    sponsor_path = str(Path(os.environ[LOCAL.payer_env]).absolute())
    state.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="smoke-", dir=state))
    config = str(work / "solana-cli.yml")
    launcher = [str(ROOT / "basalt"), "--local", "--verbose"]
    run_cli(["solana", "--config", config, "config", "set", "--url", url,
             "--keypair", sponsor_path, "--commitment", "confirmed"])
    program_hashes = {}
    for program, artifact in ((PROGRAM, elf), (MPL_CORE, fixture)):
        dumped = work / f"{program}.so"
        run_cli(["solana", "--config", config, "program", "dump", str(program), str(dumped)])
        loaded, original = dumped.read_bytes(), artifact.read_bytes()
        require(loaded.startswith(original) and not any(loaded[len(original):]),
                f"loaded program does not match the ELF for {program}")
        program_hashes[str(program)] = hashlib.sha256(original).hexdigest()
    rent = {name: rpc("getMinimumBalanceForRentExemption", [size, FINALIZED])
            for name, size in (("fee_address", 0), ("wallet", 81), ("plan", 121), ("receipt", 93),
                               ("previous_buffer", 7856), ("token", 165), ("token_2022", 170),
                               ("token_2022_with_fee", 182))}
    rate, remainder = divmod(rent["fee_address"], 128)
    require(not remainder and all(rent[name] == (size + 128) * rate for name, size in (
        ("wallet", 81), ("plan", 121), ("receipt", 93), ("previous_buffer", 7856),
        ("token", 165), ("token_2022", 170), ("token_2022_with_fee", 182))), "inconsistent local rent rate")
    journal = work / "progress.jsonl"
    groups = {}
    used = {}
    final_seen = {}
    cost_totals = ("wire_bytes", "compute_units", "fee_lamports")

    def record(label, rows, started, confirmed, result=None, *, extras=None):
        require(label not in groups, f"duplicate measurement name {label}")
        signatures = [row["signature"] for row in rows]
        for row in rows:
            used.setdefault(row["signature"], row)
        group = {"signatures": signatures, "confirmation_seconds": round(confirmed - started, 3),
                 "result": result, "details": extras or {}}
        groups[label] = (group, started)
        with journal.open("a") as out:
            print(json.dumps({"action": label, **group}), file=out)
        waiting = list(used.keys() - final_seen.keys())
        statuses = rpc("getSignatureStatuses", [waiting])["value"]
        now = time.monotonic()
        for signature, status in zip(waiting, statuses, strict=True):
            if status and status["confirmationStatus"] == "finalized":
                final_seen[signature] = now
        return group

    def cli(*args, fees=sponsor_path, error=None):
        return run_cli([*launcher, "--fees", str(fees), *map(str, args)], error=error)[0]

    def action(label, pem, *args, fees=sponsor_path, mode="observe", error=None):
        trace = work / f"{label}.json"
        output, started, confirmed = run_cli([sys.executable, str(Path(__file__).resolve()), "_wallet",
                                             str(trace), mode, "--local", "--verbose", "--fees", str(fees),
                                             "--key", str(pem), *map(str, args)], error=error)
        observed = json.loads(trace.read_text())
        rows = observed["records"]
        if mode == "interrupt":
            require(len(rows) == 1, "interruption submitted more than step 1")
        result = json.loads(output.splitlines()[-1]) if error is None else None
        return record(label, rows, started, confirmed, result, extras={"rpc_events": observed["events"]})

    def new(label, fees=sponsor_path):
        key = work / f"{label}.pem"
        output = cli("new", "--key", key, fees=fees)
        details = json.loads(output.splitlines()[-1])
        address = Pubkey.from_string(details["wallet"])
        require(str(address) == cli("address", "--key", key, fees=fees)
                and key.stat().st_mode & 0o777 == 0o600, "new and address disagree or key permissions are unsafe")
        require("Wallet address " + str(address) in output and "cover " in output, "new omitted user funding details")
        return key, address, details

    def external(label, instructions, payer=sponsor_key, signers=()):
        started = time.monotonic()
        blockhash = Hash.from_string(rpc("getLatestBlockhash", [CONFIRMED])["value"]["blockhash"])
        tx = Transaction.new_signed_with_payer(instructions, payer.pubkey(), [payer, *signers], blockhash)
        signature = localnet._broadcast(rpc, tx, label, CONFIRMED)
        localnet._confirmed(rpc, signature, label)
        confirmed = time.monotonic()
        return record(label, [{"signature": signature, "submitted": started, "confirmed": confirmed}],
                      started, confirmed)

    def fund(label, address, amount=DEPOSIT):
        return external(label, [transfer(dict(from_pubkey=sponsor, to_pubkey=address, lamports=amount))])

    def final_state(vault, recipient, total, amount, number):
        vault_result = vault_state(vault, CONFIRMED)
        require((vault_result["lamports"], vault_result["nonce"]) == (total, number)
                and account(recipient, CONFIRMED) == (str(SYSTEM), amount, b""), "incorrect SOL payment balances")
        return vault_result

    # A wallet with freshly generated keys, ordinary deposits and the exact fee funding floor.
    fresh_fees = work / "fresh-fees.json"
    pem, vault, created = new("wallet", fresh_fees)
    fee_address = Pubkey.from_string(created["fee_address"])
    require(fresh_fees.stat().st_mode & 0o777 == 0o600 and fee_address != sponsor
            and created["fee_balance"] == created["sends"] == 0, "new did not create an empty private fee key")
    fee_key = localnet.read_fee_key(fresh_fees)
    fund("receive_sol", vault)
    recipient = Keypair().pubkey()
    cli("send", recipient, "0.002", "--key", pem, "--yes", fees=fresh_fees, error=f"Add {created['minimum']:,}")
    fund("fund_fee_address", fee_address, created["minimum"])
    cli("send", recipient, "0.002", "--key", pem, fees=fresh_fees, error="Add --yes")
    require(account(vault, CONFIRMED) == (str(SYSTEM), DEPOSIT, b"")
            and account(recipient, CONFIRMED) is None, "refusal mutated the new wallet")
    first = action("first_sol", pem, "send", recipient, "0.002", "--yes", fees=fresh_fees)
    require(first["result"]["cost"]["vault_top_up"] == 0
            and first["result"]["balances"]["fee_lamports"] == created["minimum"] - 15000,
            "first send needed more than the displayed minimum or topped up a funded wallet")
    end = final_state(vault, recipient, DEPOSIT - PAYMENT, PAYMENT, 1)
    fund("top_up_fee_address", fee_address, 15000)
    later = action("later_sol", pem, "send", recipient, PAYMENT, "--raw", "--yes", fees=fresh_fees)
    final_state(vault, recipient, DEPOSIT - 2 * PAYMENT, 2 * PAYMENT, 2)
    fund("top_up_for_send_fees", fee_address, 15000)
    to_fees = action("send_to_fees", pem, "send", "fees", "0.001", "--yes", fees=fresh_fees)
    require(to_fees["result"]["balances"]["fee_lamports"] == created["minimum"] + 1_000_000 - 15000,
            "the fees recipient alias did not pay the fee address")
    priority = action("priority_fee", pem, "send", recipient, "0.001", "--priority-fee", "1000", "--yes",
                      fees=fresh_fees)
    require(priority["result"]["cost"]["priority_max"] == 4200, "incorrect priority preview")
    print("Confirmed new, funded wallet, SOL sends and fee funding", file=sys.stderr, flush=True)

    def recovery(label, reclaim_first):
        key, address, _ = new(label)
        fund(f"{label}_deposit", address)
        payee = Keypair().pubkey()
        _, receipt = localnet.receipt_address(sponsor_key, address, 0, PROGRAM)
        action(f"{label}_interrupted", key, "send", payee, "0.002", "--yes", mode="interrupt",
               error="Send stopped after step 1")
        owner, balance, data = account(receipt, CONFIRMED)
        require((owner, balance, len(data), data[0]) == (str(PROGRAM), rent["receipt"], 93, 1)
                and account(payee, CONFIRMED) is None and vault_state(address, CONFIRMED)["nonce"] == 0,
                "interrupted send did not leave the expected receipt")
        if reclaim_first:
            result = action("reclaim", key, "reclaim", "--yes")["result"]
            require(result["refunded_lamports"] == rent["receipt"] and result["settled"]
                    and result["receipt"] == str(receipt)
                    and account(receipt, CONFIRMED) is None, "reclaim failed to clear the original receipt")
        retried = action(f"{label}_retry", key, "send", payee, "0.002", "--yes")["result"]
        require(retried["receipt"] == str(receipt)
                and retried["cost"]["receipt_top_up"] == (rent["receipt"] if reclaim_first else 0)
                and retried["cost"].get("receipt_held", 0) == (0 if reclaim_first else rent["receipt"])
                and account(receipt, CONFIRMED) is None, "retry did not reuse and close the receipt")
        final_state(address, payee, DEPOSIT - PAYMENT, PAYMENT, 1)
        return {"wallet": str(address), "recipient": str(payee), "receipt": str(receipt)}

    restarted = recovery("restart", False)
    reclaimed = recovery("recover", True)
    prefund_wallet = Pubkey.from_string(cli("address", "--key", prefund_key))
    _, prefund_receipt = localnet.receipt_address(sponsor_key, prefund_wallet, 0, PROGRAM)
    require(account(prefund_receipt, CONFIRMED) == (str(SYSTEM), 1, b""), "expected one lamport before sending")
    fund("prefund_wallet_deposit", prefund_wallet)
    prefund_recipient = Keypair().pubkey()
    prefund = action("prefunded_receipt", prefund_key, "send", prefund_recipient, "0.002", "--yes")["result"]
    require(prefund["receipt"] == str(prefund_receipt) and prefund["cost"]["receipt_top_up"] == rent["receipt"] - 1
            and account(prefund_receipt, CONFIRMED) is None, "prefunded address did not settle and close")
    final_state(prefund_wallet, prefund_recipient, DEPOSIT - PAYMENT, PAYMENT, 1)
    print("Confirmed restart, reclaim, and the 1-lamport receipt", file=sys.stderr, flush=True)

    # Inbound transfers use the ordinary token CLI, then each send uses ./basalt send.
    token_pem, token_vault, _ = new("tokens")
    token_recipient = Keypair().pubkey()

    def spl(label, program, *args):
        output, started, confirmed = run_cli(["spl-token", "--config", config, "--fee-payer", sponsor_path,
                                              "--program-id", str(program),
                                              "--output", "json-compact", *map(str, args)])
        response = json.loads(output)
        result = response.get("commandOutput", response)
        signature = result.get("transactionData", result)["signature"]
        record(label, [{"signature": signature, "submitted": started, "confirmed": confirmed}], started, confirmed)
        return result

    def token_fixture(label, program, decimals, supply, *flags):
        mint = Pubkey.from_string(spl(f"{label}_mint", program, "create-token", "--decimals", decimals,
                                      *flags)["address"])
        source = associated_address(sponsor, mint, program)
        spl(f"{label}_source", program, "create-account", mint)
        spl(f"{label}_issue", program, "mint", mint, supply, source)
        return mint, source

    def token_balance(address):
        value = rpc("getTokenAccountBalance", [str(address), CONFIRMED])["value"]
        return int(value["amount"]), value["decimals"]

    def token_send(label, program, mint, amount, decimals, remaining, received, *, raw=False, mode="observe",
                   destination_rent=None):
        source = associated_address(token_vault, mint, program)
        destination = associated_address(token_recipient, mint, program)
        existed = account(destination, CONFIRMED) is not None
        result = action(label, token_pem, "send", token_recipient, amount, "--token", mint, "--yes",
                        *(("--raw",) if raw else ()), mode=mode)["result"]
        destination_account = account(destination, CONFIRMED)
        require(token_balance(source) == (remaining, decimals)
                and token_balance(destination) == (received, decimals), "token balances disagree with the send")
        expected = 0 if existed else destination_rent or rent["token_2022" if program == TOKEN_2022 else "token"]
        require(result["cost"]["new_account_rent"] == expected, "recipient account rent disagrees with quote")
        groups[label][0]["details"].update(mint=str(mint), source=str(source), destination=str(destination),
                                            recipient_rent=destination_account[1], had_account=existed)
        return result

    legacy, _ = token_fixture("spl", TOKEN, 2, 10)
    token22, _ = token_fixture("t22", TOKEN_2022, 3, 10)
    spl("receive_token", TOKEN, "transfer", legacy, "10", token_vault, "--fund-recipient", "--allow-unfunded-recipient")
    spl("receive_token_2022", TOKEN_2022, "transfer", token22, "10", token_vault,
        "--fund-recipient", "--allow-unfunded-recipient")
    listing = json.loads(cli("assets", "--key", token_pem).splitlines()[-1])
    require(listing["sol"]["total_lamports"] == 0
            and {(row["mint"], row["amount"], row["decimals"]) for row in listing["tokens"]}
            == {(str(legacy), 1000, 2), (str(token22), 10000, 3)}, "assets did not show both received tokens")
    token_first = token_send("send_token_new", TOKEN, legacy, "2.5", 2, 750, 250)
    require(token_first["cost"]["vault_top_up"] == rent["wallet"], "asset-only wallet top-up was not measured")
    token_send("send_token_existing", TOKEN, legacy, "250", 2, 500, 500, raw=True)
    token_send("send_token_2022", TOKEN_2022, token22, "3", 3, 7000, 3000)
    fee_mint = Pubkey.from_string(spl("fee_token_mint", TOKEN_2022, "create-token", "--decimals", 2,
                                      "--transfer-fee-basis-points", 100, "--transfer-fee-maximum-fee", "0.1")["address"])
    fee_source = associated_address(token_vault, fee_mint, TOKEN_2022)
    spl("fee_token_account", TOKEN_2022, "create-account", fee_mint, "--owner", token_vault)
    spl("fee_token_issue", TOKEN_2022, "mint", fee_mint, 10, fee_source)
    token_send("send_token_2022_with_fee", TOKEN_2022, fee_mint, "2.5", 2, 750, 247,
               destination_rent=rent["token_2022_with_fee"])
    token_send("wide_execute", TOKEN, legacy, "2", 2, 300, 700, mode="wide")
    token_send("empty_token", TOKEN, legacy, "3", 2, 0, 1000)
    source = associated_address(token_vault, legacy, TOKEN)
    before = account(token_vault, CONFIRMED)[1]
    closed = action("close_token", token_pem, "close-token", legacy, "--yes")["result"]
    require(closed["returned_lamports"] == rent["token"] and closed["settled"] and account(source, CONFIRMED) is None
            and account(token_vault, CONFIRMED)[1] == before + rent["token"], "token account rent was not returned")

    nft, _ = token_fixture("nft", TOKEN, 0, 1)
    spl("nft_disable_mint", TOKEN, "authorize", nft, "mint", "--disable")
    spl("receive_nft", TOKEN, "transfer", nft, "1", token_vault, "--fund-recipient",
        "--allow-unfunded-recipient", "--allow-non-system-account-recipient")
    token_send("send_nft", TOKEN, nft, "1", 0, 0, 1)
    hook = Pubkey.from_string(spl("hook_mint", TOKEN_2022, "create-token", "--decimals", 0,
                                  "--transfer-hook", PROGRAM)["address"])
    cli("send", token_recipient, "1", "--token", hook, "--key", token_pem, "--yes", error="needs an extra approval")
    receive = ("--fund-recipient", "--allow-unfunded-recipient", "--allow-non-system-account-recipient")
    described, _ = token_fixture("t22_nft", TOKEN_2022, 0, 1, "--enable-metadata")
    spl("t22_nft_metadata", TOKEN_2022, "initialize-metadata", described, "Basalt local NFT", "BSLT",
        "https://example.invalid/nft.json")
    spl("receive_t22_nft", TOKEN_2022, "transfer", described, "1", token_vault, *receive)
    token_send("send_t22_nft", TOKEN_2022, described, "1", 0, 0, 1)
    cold, _ = token_fixture("frozen", TOKEN, 0, 1, "--enable-freeze")
    spl("receive_frozen", TOKEN, "transfer", cold, "1", token_vault, *receive)
    spl("freeze_account", TOKEN, "freeze", associated_address(token_vault, cold, TOKEN))
    cli("send", token_recipient, "1", "--token", cold, "--key", token_pem, "--yes", error="frozen")
    idle, _ = token_fixture("idle", TOKEN, 0, 1, "--enable-freeze")
    unused = associated_address(token_vault, idle, TOKEN)
    spl("idle_account", TOKEN, "create-account", idle, "--owner", token_vault)
    spl("freeze_idle_account", TOKEN, "freeze", unused)
    action("close_frozen_token", token_pem, "close-token", idle, "--yes")
    require(account(unused, CONFIRMED) is None, "the frozen empty token account was not closed")
    metaplex_nft = None
    if os.environ.get("BASALT_MPL_TOKEN_METADATA_ELF"):
        text = b"".join(struct.pack("<I", len(part)) + part
                        for part in (b"Basalt local NFT", b"BSLT", b"https://example.invalid/nft.json"))

        def records(mint):
            seeds = [b"metadata", bytes(TOKEN_METADATA), bytes(mint)]
            return (Pubkey.find_program_address(seeds, TOKEN_METADATA)[0],
                    Pubkey.find_program_address([*seeds, b"edition"], TOKEN_METADATA)[0], seeds)

        def supply_one(mint, holder):
            return [
                create_account(CreateAccountParams(from_pubkey=sponsor, to_pubkey=mint, lamports=(82 + 128) * rate,
                                                   space=82, owner=TOKEN)),
                Instruction(TOKEN, bytes([20, 0]) + bytes(sponsor) + b"\x01" + bytes(sponsor),
                            [AccountMeta(mint, False, True)]),
                create_ata(sponsor, holder, mint, TOKEN),
                Instruction(TOKEN, bytes([7]) + struct.pack("<Q", 1), [
                    AccountMeta(mint, False, True), AccountMeta(associated_address(holder, mint, TOKEN), False, True),
                    AccountMeta(sponsor, True, False)])]

        def original(label, holder, prints=0, collection=None):
            # Supply 1 with metadata and a master edition, optionally a verified member of a collection.
            minted = Keypair()
            mint = minted.pubkey()
            metadata, edition, _ = records(mint)
            member = b"\x00" if collection is None else b"\x01\x00" + bytes(collection)
            instructions = [
                *supply_one(mint, holder),
                Instruction(TOKEN_METADATA, bytes([33]) + text + bytes(3) + member + b"\x00\x01\x00", [
                    AccountMeta(metadata, False, True), AccountMeta(mint, False, False),
                    AccountMeta(sponsor, True, False), AccountMeta(sponsor, True, True),
                    AccountMeta(sponsor, False, False), AccountMeta(SYSTEM, False, False)]),
                Instruction(TOKEN_METADATA, bytes([17, 1]) + struct.pack("<Q", prints), [
                    AccountMeta(edition, False, True), AccountMeta(mint, False, True),
                    AccountMeta(sponsor, True, False), AccountMeta(sponsor, True, False),
                    AccountMeta(sponsor, True, True), AccountMeta(metadata, False, True),
                    AccountMeta(TOKEN, False, False), AccountMeta(SYSTEM, False, False)])]
            if collection is not None:
                parent, parent_edition, _ = records(collection)
                instructions.append(Instruction(TOKEN_METADATA, bytes([18]), [
                    AccountMeta(metadata, False, True), AccountMeta(sponsor, True, True),
                    AccountMeta(sponsor, True, True), AccountMeta(collection, False, False),
                    AccountMeta(parent, False, False), AccountMeta(parent_edition, False, False)]))
            external(label, instructions, signers=(minted,))
            require(account(edition, CONFIRMED)[0] == str(TOKEN_METADATA), "master edition was not created")
            return mint

        metaplex_nft = original("receive_metaplex_nft", token_vault)
        token_send("send_metaplex_nft", TOKEN, metaplex_nft, "1", 0, 0, 1)
        collection = original("create_metaplex_collection", sponsor)
        member = original("receive_metaplex_collection_nft", token_vault, collection=collection)
        require(b"\x01\x01" + bytes(collection) in account(records(member)[0], CONFIRMED)[2],
                "the NFT is not a verified member of its collection")
        token_send("send_metaplex_collection_nft", TOKEN, member, "1", 0, 0, 1)
        master = original("create_metaplex_master", sponsor, prints=1)
        printed = Keypair()
        copy = printed.pubkey()
        metadata, edition, seeds = records(master)
        copy_metadata, copy_edition, _ = records(copy)
        mark = Pubkey.find_program_address([*seeds, b"edition", b"0"], TOKEN_METADATA)[0]
        external("receive_metaplex_print", [
            *supply_one(copy, token_vault),
            Instruction(TOKEN_METADATA, bytes([11]) + struct.pack("<Q", 1), [
                AccountMeta(copy_metadata, False, True), AccountMeta(copy_edition, False, True),
                AccountMeta(edition, False, True), AccountMeta(copy, False, True),
                AccountMeta(mark, False, True), AccountMeta(sponsor, True, False),
                AccountMeta(sponsor, True, True), AccountMeta(sponsor, True, False),
                AccountMeta(associated_address(sponsor, master, TOKEN), False, False),
                AccountMeta(sponsor, False, False), AccountMeta(metadata, False, False),
                AccountMeta(TOKEN, False, False), AccountMeta(SYSTEM, False, False)])], signers=(printed,))
        require(account(copy_edition, CONFIRMED)[2][:1] == b"\x01", "the printed edition was not created")
        token_send("send_metaplex_print", TOKEN, copy, "1", 0, 0, 1)
    print("Confirmed SPL Token, Token-2022, NFT and empty account closure", file=sys.stderr, flush=True)

    # The fixture receives a newly issued asset. Transfer gives the new owner its existing account.
    asset = Keypair()
    core_recipient = Keypair().pubkey()
    name, uri = b"Basalt local asset", b"https://example.invalid/basalt"
    data = b"\x00\x00" + struct.pack("<I", len(name)) + name + struct.pack("<I", len(uri)) + uri + b"\x00"
    create = Instruction(MPL_CORE, data, [
        AccountMeta(asset.pubkey(), True, True), AccountMeta(MPL_CORE, False, False),
        AccountMeta(MPL_CORE, False, False), AccountMeta(sponsor, True, True),
        AccountMeta(token_vault, False, False), AccountMeta(MPL_CORE, False, False),
        AccountMeta(SYSTEM, False, False), AccountMeta(MPL_CORE, False, False),
    ])
    external("receive_core", [create], signers=(asset,))
    asset_before = account(asset.pubkey(), CONFIRMED)
    require(asset_before[0] == str(MPL_CORE) and asset_before[2][:33] == b"\x01" + bytes(token_vault),
            "Core asset did not start in the wallet")
    action("send_core", token_pem, "send", core_recipient, "--asset", asset.pubkey(), "--yes")
    asset_after = account(asset.pubkey(), CONFIRMED)
    require(asset_after[0] == str(MPL_CORE) and asset_after[2][:33] == b"\x01" + bytes(core_recipient),
            "Core asset ended with the wrong owner")

    def core_asset(label, plugins=b"\x00", collection=None):
        item = Keypair()
        external(label, [Instruction(MPL_CORE, data[:-1] + plugins, [
            AccountMeta(item.pubkey(), True, True), AccountMeta(collection or MPL_CORE, False, collection is not None),
            AccountMeta(sponsor if collection else MPL_CORE, collection is not None, False),
            AccountMeta(sponsor, True, True), AccountMeta(token_vault, False, False),
            AccountMeta(MPL_CORE, False, False), AccountMeta(SYSTEM, False, False),
            AccountMeta(MPL_CORE, False, False)])], signers=(item,))
        return item.pubkey()

    def core_owner(item):
        return account(item, CONFIRMED)[2][1:33]

    # The client reads the collection from the asset. A frozen asset is refused before anything is sent.
    group = Keypair()
    external("core_collection", [Instruction(MPL_CORE, b"\x01" + data[2:], [
        AccountMeta(group.pubkey(), True, True), AccountMeta(MPL_CORE, False, False),
        AccountMeta(sponsor, True, True), AccountMeta(SYSTEM, False, False)])], signers=(group,))
    collected = core_asset("receive_core_collected", collection=group.pubkey())
    cli("send", core_recipient, "--asset", collected, "--collection", asset.pubkey(), "--key", token_pem, "--yes",
        error="not in that collection")
    action("send_core_collected", token_pem, "send", core_recipient, "--asset", collected, "--yes")
    require(core_owner(collected) == bytes(core_recipient), "collected Core asset ended with the wrong owner")
    one_plugin = b"\x01" + struct.pack("<I", 1)
    royalties = b"\x00" + struct.pack("<HI", 500, 1) + bytes(sponsor) + b"\x64\x00"
    for label, plugin, moves in (("core_royalties", royalties + b"\x00", True),
                                 ("core_transfer_delegate", b"\x03\x01\x03" + bytes(sponsor), True),
                                 ("core_frozen", b"\x01\x01\x00", False),
                                 ("core_permanently_frozen", b"\x05\x01\x00", False)):
        item = core_asset(f"receive_{label}", plugins=one_plugin + plugin)
        if moves:
            action(f"send_{label}", token_pem, "send", core_recipient, "--asset", item, "--yes")
        else:
            cli("send", core_recipient, "--asset", item, "--key", token_pem, "--yes",
                error="refused by the token or asset program")
        require(core_owner(item) == bytes(core_recipient if moves else token_vault), f"{label} has the wrong owner")

    plan_pem, plan_vault, _ = new("plan")
    fund("fund_plan_wallet", plan_vault)
    payees = [(Keypair().pubkey(), amount) for amount in (1_100_000, 1_300_000, 1_700_000)]
    pay_flags = [piece for address, amount in payees for piece in ("--pay", f"{address}:{amount}")]
    cli("plan", "--key", plan_pem, *pay_flags, "--expires", 1, "--yes", error="can no longer land")
    cli("plan", "--key", plan_pem, "--pay", f"{Keypair().pubkey()}:1", "--yes", error="Send at least")
    cli("plan", "--key", plan_pem, "--pay", "SysvarC1ock11111111111111111111111111111111:1000000", "--yes",
        error="cannot receive SOL")
    plan = action("install_plan", plan_pem, "plan", *pay_flags, "--yes")["result"]
    require(vault_state(plan_vault, CONFIRMED)["data_bytes"] == 121, "plan did not extend the wallet")
    for number, (item, (payee, amount)) in enumerate(zip(plan["payments"], payees, strict=True), 1):
        # The second payment runs from the wallet address alone, without the wallet key.
        action(f"plan_payment_{number}", work / "absent.pem" if number == 2 else plan_pem, "claim",
               item["recipient"], item["amount"], "--request", item["nonce"], "--next", item["next"], "--yes",
               *(("--wallet", plan_vault) if number == 2 else ()))
        require(account(payee, CONFIRMED) == (str(SYSTEM), amount, b""), "plan paid an incorrect amount")
    require(vault_state(plan_vault, CONFIRMED)["nonce"] == 4 and account(plan_vault, CONFIRMED)[2][81:113] == bytes(32),
            "plan did not complete all three payments")
    print("Confirmed Core asset and ordered plan", file=sys.stderr, flush=True)

    wrong_pem, wrong_vault, _ = new("wrong-key")
    cli("sign", "--key", wrong_pem, "--vault", bytes(vault).hex(), "--recipient", recipient, "--sponsor", sponsor,
        "--amount", PAYMENT, "--request", 0, "--expires", 10, error="does not match this key")
    cli("sign", "--key", wrong_pem, "--recipient", recipient, "--amount", PAYMENT, "--sponsor", sponsor,
        "--request", 0, "--expires", 10, "--digest", "00" * 32, error="unrecognized arguments")
    cli("plan", "--key", wrong_pem, "--cancel", "--request", 0, "--expires", 10, error="Set --sponsor")
    cli("send", "--key", wrong_pem, recipient, "0.002", "--yes", error="Fund the wallet address")
    require(account(wrong_vault, CONFIRMED) is None, "unfunded wallet refusal enrolled it")
    before = account(vault, CONFIRMED)
    target_before = account(recipient, CONFIRMED)
    action("changed_amount", pem, "send", recipient, "0.002", "--yes", mode="changed-amount",
           error="Step 3 failed")
    action("changed_amount_reclaim", pem, "reclaim", "--yes")
    require(account(vault, CONFIRMED) == before and account(recipient, CONFIRMED) == target_before,
            "refused amount changed the wallet or recipient")
    race = action("receipt_race", pem, "send", recipient, "0.002", "--yes", mode="receipt-race")
    require({"method": "simulateTransaction", "code": -32016} in race["details"]["rpc_events"],
            "the retry fixture did not exercise a real lagging-node refusal")
    print("Confirmed refusals and safe step 2 retry", file=sys.stderr, flush=True)

    # Same enrolled wallet and existing recipient for both timing paths.
    bench_key, bench_wallet, _ = new("bench")
    fund("bench_deposit", bench_wallet, 100_000_000)
    bench_recipient = Keypair().pubkey()
    action("bench_warmup", bench_key, "send", bench_recipient, "0.001", "--yes")
    bench = {"sequential": [], "pipelined": [], "burst": []}
    for iteration in range(10):
        order = list(bench)
        if iteration % 2:
            order.reverse()
        for path in order:
            label = f"{path}_{iteration + 1:02d}"
            action(label, bench_key, "send", bench_recipient, "0.001", "--yes",
                   mode="observe" if path == "burst" else path)
            bench[path].append(label)
    retry = action("burst_retry", bench_key, "send", bench_recipient, "0.001", "--yes", mode="burst-retry")
    require(len(retry["signatures"]) == 5 and retry["signatures"][1:3] == retry["result"]["failed_transactions"],
            "the burst fixture did not resend steps 2 and 3")
    require(account(bench_recipient, CONFIRMED)[1] == 32_000_000, "benchmark sends did not all deliver SOL")
    print("Confirmed ten sends in each timing mode. Waiting for finalization", file=sys.stderr, flush=True)

    finalized = {entry[2]["signature"]: entry for entry in finalized_transactions(list(used), final_seen)}
    v1_labels = {label for label, (group, _) in groups.items()
                 if group["result"] is not None or len(group["signatures"]) == 3 or label.endswith("_interrupted")}
    for label, (group, started) in groups.items():
        entries = [finalized[signature] for signature in group["signatures"]]
        rows = []
        for index, (tx, meta, row, finish) in enumerate(entries):
            trace = used[row["signature"]]
            expected = {"InstructionError": [1, {"Custom": 1}]} if label == "changed_amount" and index == 2 else None
            if label == "burst_retry" and index in (1, 2):
                require(row["err"] is not None, "the burst fixture's first steps 2 and 3 succeeded")
            else:
                require(row["err"] == expected, f"{label} step {index + 1} had unexpected result {row['err']}")
            row["fee_payer_pre_post"] = balance_delta((tx, meta, row, finish), tx.message.account_keys[0])
            if label in v1_labels:
                payer = fee_address if label in {"first_sol", "later_sol", "send_to_fees", "priority_fee"} else sponsor
                require(row["version"] == 1 and row["signers"] == [str(payer)]
                        and row["wire_bytes"] <= localnet.V1_LIMIT, f"{label} did not meet the one-signature V1 limit")
                limit = tx.message.config.compute_unit_limit
                require(row["compute_units"] <= limit < localnet.MAX_CU, f"{label} did not use a simulated CU limit")
                row["cu_limit"] = limit
                price = 1000 if label == "priority_fee" else 0
                require(row["fee_lamports"] == 5000 + localnet._priority(limit, price), f"{label} fee differs from quote")
            row["confirmation_seconds"] = round(trace["confirmed"] - trace["submitted"], 3)
            row["finalization_seconds"] = round(finish - trace["submitted"], 3)
            if meta.get("preTokenBalances") or meta.get("postTokenBalances"):
                row["token_balances"] = {
                    point: [{**item, "address": str(tx.message.account_keys[item["accountIndex"]])}
                            for item in meta[f"{point}TokenBalances"]]
                    for point in ("pre", "post")
                }
            rows.append(row)
        group["transactions"] = rows
        group["finalization_seconds"] = round(max(entry[3] for entry in entries) - started, 3)
        group["totals"] = {name: sum(row[name] for row in rows) for name in cost_totals}

        result = group["result"] or {}
        if result.get("receipt"):
            receipt = Pubkey.from_string(result["receipt"])
            steps = [balance_delta(entry, receipt) for entry in entries]
            require(steps[-1][1] == 0 and account(receipt) is None, f"{label} receipt did not close")
            group["receipt_pre_post"] = steps
            if len(entries) == 3:
                require(group["signatures"] == result["transactions"], f"{label} CLI and validator signatures differ")
                pre = (1 if label == "prefunded_receipt" else rent["receipt"] if label == "restart_retry" else 0)
                require(steps == [[pre, rent["receipt"]], [rent["receipt"], rent["receipt"]], [rent["receipt"], 0]],
                        f"{label} temporary account balances differ: {steps}")
    prefund_tx = finalized[groups["prefunded_receipt"][0]["signatures"][0]][0]
    require([struct.unpack_from("<I", ix.data)[0] for ix in prefund_tx.message.instructions
             if prefund_tx.message.account_keys[ix.program_id_index] == SYSTEM] == [2, 9, 10],
            "prefunded receipt did not use top-up, allocate and assign")
    wide = finalized[groups["wide_execute"][0]["signatures"][-1]][0]
    require(any(ix.data[0] == 4 and ix.data[17] == 48 for ix in wide.message.instructions
                if wide.message.account_keys[ix.program_id_index] == PROGRAM), "32-account transfer was not executed")
    require(account(bench_recipient)[1] == 32_000_000 and account(source) is None
            and account(asset.pubkey())[2][1:33] == bytes(core_recipient)
            and vault_state(plan_vault)["nonce"] == 4, "terminal finalized state differs from confirmation")

    def timing(labels):
        seconds = [groups[label][0]["confirmation_seconds"] for label in labels]
        return {"finalized_sends": len(labels), "median_seconds": statistics.median(seconds),
                "min_seconds": min(seconds), "max_seconds": max(seconds), "sample_labels": labels,
                "processed_step_2": sum(used[groups[label][0]["signatures"][1]]["commitment"] == "processed"
                                        for label in labels)}

    files = sorted((ROOT / "client").glob("*.py")) + [ROOT / "client" / "requirements.txt", ROOT / "basalt"]
    return {"schema_version": 3, "rpc": url, "getVersion": runtime, "genesis_hash": rpc("getGenesisHash"),
            "program_ids": {"system": str(SYSTEM), "wallet": str(PROGRAM), "spl_token": str(TOKEN),
                            "token_2022": str(TOKEN_2022), "metaplex_core": str(MPL_CORE),
                            "metaplex_token_metadata": str(TOKEN_METADATA) if metaplex_nft else None},
            "elf_sha256": program_hashes[str(PROGRAM)], "loaded_elf_sha256": program_hashes,
            "client_sha256": {str(src.relative_to(ROOT)): hashlib.sha256(src.read_bytes()).hexdigest() for src in files},
            "rate": rate, "minimum_rent_exempt_lamports": rent, "fresh_wallet": created,
            "first_sol_state": end, "restart": restarted, "recovery": reclaimed,
            "prefund": {"wallet": str(prefund_wallet), "initial_lamports": 1, "receipt": str(prefund_receipt)},
            "token_metadata_fixture_sha256": metaplex_nft and hashlib.sha256(
                Path(os.environ["BASALT_MPL_TOKEN_METADATA_ELF"]).read_bytes()).hexdigest(),
            "core": {"asset": str(asset.pubkey()), "fixture_sha256": hashlib.sha256(fixture.read_bytes()).hexdigest(),
                     "pre_post_rent": [asset_before[1], asset_after[1]], "asset_data_bytes": len(asset_after[2])},
            "timings": {mode: timing(labels) for mode, labels in bench.items()},
            "steps": {label: group for label, (group, _) in groups.items()},
            "finalized_account_snapshot_slot": rpc("getSlot", [FINALIZED])}


if __name__ == "__main__":
    if sys.argv[1:2] == ["_wallet"]:
        instrument_cli(sys.argv[2], sys.argv[3], sys.argv[4:])
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--state", type=Path, required=True, help="directory for generated keys and traces")
        parser.add_argument("--prefund-key", type=Path, required=True, help="test key for the genesis-funded receipt")
        args = parser.parse_args()
        elf = Path(os.environ.get("BASALT_LOCAL_ELF", ROOT / "target/wallet/basalt.so"))
        fixture = os.environ.get("BASALT_MPL_CORE_ELF")
        os.environ["NO_DNA"] = "1"
        os.environ["NO_PROXY"] = os.environ["no_proxy"] = "127.0.0.1"
        try:
            require(fixture and Path(fixture).is_file(), "set BASALT_MPL_CORE_ELF to the Core fixture")
            print(json.dumps(smoke(args.state, elf, Path(fixture), args.prefund_key), indent=2))
        except (RuntimeError, ValueError, OSError, subprocess.TimeoutExpired) as error:
            sys.exit(f"wallet smoke failed: {error}")
