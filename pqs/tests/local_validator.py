#!/usr/bin/env python3
"""Replay detached-signature fixtures through a loopback Agave test validator."""
import argparse
import base64
import json
from pathlib import Path
import socket
import subprocess
import time
import urllib.request

from solders.compute_budget import set_compute_unit_limit
from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.transaction import Transaction

from host_test import read_cases

PROGRAM = Pubkey.from_bytes(bytes([0x60]) * 32)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("state", type=Path, help="new directory for the validator ledger and logs")
    parser.add_argument("corpus", nargs="+", type=Path)
    parser.add_argument("--validator", default="solana-test-validator")
    parser.add_argument("--port", type=int, required=True, help="free RPC port and successor on loopback")
    parser.add_argument("--dynamic-ports", required=True, help="free UDP port range for this validator")
    args = parser.parse_args()
    args.state.mkdir()
    accounts = args.state / "accounts"
    accounts.mkdir()
    cases = [case for path in args.corpus for case in read_cases(path)]
    payer = Keypair()

    fixtures = {}
    for _, _, _, _, _, sig in cases:
        if sig in fixtures:
            continue
        account = fixtures[sig] = Pubkey.new_unique()
        (accounts / f"{account}.json").write_text(json.dumps({
            "pubkey": str(account),
            "account": {"owner": str(PROGRAM), "lamports": 100_000_000, "executable": False,
                        "rentEpoch": 0, "data": [base64.b64encode(sig).decode(), "base64"]},
        }))

    url = f"http://127.0.0.1:{args.port}"
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def rpc(method, params=()):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
        request = urllib.request.Request(url, body, {"Content-Type": "application/json"})
        with opener.open(request, timeout=4) as response:
            return json.load(response)["result"]

    with socket.socket() as faucet:
        faucet.bind(("127.0.0.1", 0))
        faucet_port = faucet.getsockname()[1]
    with (args.state / "validator.stdout").open("wb") as log:
        validator = subprocess.Popen([
            args.validator, "--quiet", "--bind-address", "127.0.0.1",
            "--ledger", "ledger", "--rpc-port", str(args.port),
            "--gossip-port", args.dynamic_ports.split("-")[0],
            "--faucet-port", str(faucet_port), "--dynamic-port-range", args.dynamic_ports,
            "--mint", str(payer.pubkey()), "--account-dir", str(accounts.resolve()),
            "--upgradeable-program", str(PROGRAM), str(args.elf.resolve()), "none",
        ], cwd=args.state, stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 40
            commitment = {"commitment": "processed"}
            while True:
                try:
                    version = rpc("getVersion")["solana-core"]
                    if rpc("getSlot", [commitment]) >= 2:
                        blockhash = Hash.from_string(rpc("getLatestBlockhash", [commitment])["value"]["blockhash"])
                        break
                except (OSError, KeyError):
                    pass
                if validator.poll() is not None or time.monotonic() >= deadline:
                    raise RuntimeError(f"validator failed to start, exit={validator.poll()}")
                time.sleep(0.25)
            if version != "4.2.1":
                raise RuntimeError(f"expected validator 4.2.1, got {version}")
            print(json.dumps({"validator": version, "pid": validator.pid}), flush=True)

            for label, valid, pk, context, message, sig in cases:
                data = b"\x05" + pk + bytes([len(context)]) + context + message
                ix = Instruction(PROGRAM, data, [AccountMeta(fixtures[sig], False, False)])
                tx = Transaction.new_signed_with_payer(
                    [set_compute_unit_limit(1_400_000), ix], payer.pubkey(), [payer], blockhash,
                )
                wire = base64.b64encode(bytes(tx)).decode()
                result = rpc("simulateTransaction", [wire, {
                    **commitment, "encoding": "base64", "sigVerify": True,
                }])["value"]
                if valid:
                    expected = None
                elif len(message) > 256:
                    expected = "InvalidInstructionData"
                elif len(sig) != 7856:
                    expected = "InvalidAccountData"
                else:
                    expected = {"Custom": 1}
                error = None if expected is None else {"InstructionError": [1, expected]}
                record = {"label": label, "error": result["err"], "expected": error,
                          "cu": result["unitsConsumed"], "logs": result["logs"]}
                print(json.dumps(record), flush=True)
                if result["err"] != error:
                    raise AssertionError(f"{label}: unexpected Agave verdict")
            print(json.dumps({"passed": len(cases)}), flush=True)
        finally:
            if validator.poll() is None:
                validator.terminate()
                try:
                    validator.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    validator.kill()
                    validator.wait()


if __name__ == "__main__":
    main()
