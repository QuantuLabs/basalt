#!/usr/bin/env python3
"""Replay recorded fixtures through the stub RPC and report the first difference.

Usage: replay_check.py [--client CMD] [FIXTURE.json ...]   (default: the Python client, every fixture)

The client runs with --local against 127.0.0.1:$PQS_LOCAL_PORT, HOME and cwd set to a fresh work directory,
and honours BASALT_TEST_SIGNATURES and BASALT_TEST_GENPKEY (see pyclient.py).
A Python recording names its launcher ./basalt; the executable's output is compared with basalt in its place.
"""

import argparse
import base64
import glob
import json
import os
import shlex

from stub import PYCLIENT, ROOT, Stub, prepare, run_client

STATE = os.environ.get("CLIFIX_STATE", os.path.join(ROOT, "..", "state", "CLIFIX"))


WIRE = ("sendTransaction", "simulateTransaction", "getFeeForMessage")


def byte_difference(want, got):
    want, got = base64.b64decode(want), base64.b64decode(got)
    at = next((i for i, (a, b) in enumerate(zip(want, got)) if a != b), min(len(want), len(got)))
    return (f"transaction bytes differ at offset {at} of {len(want)} (got {len(got)}): "
            f"expected {want[at:at + 16].hex()} got {got[at:at + 16].hex()}")


def replay(command, fixture, python):
    expected = fixture["exchanges"]
    position = [0]
    differences = []

    def respond(method, params):
        index = position[0]
        position[0] += 1
        if differences:
            return 500, None
        if index >= len(expected):
            differences.append(f"request {index}: extra {method} {json.dumps(params)[:200]}")
            return 500, None
        want = expected[index]
        if (method, params) != (want["method"], want["params"]):
            if method == want["method"] and method in WIRE and params[1:] == want["params"][1:]:
                differences.append(f"request {index}: {method} {byte_difference(want['params'][0], params[0])}")
                return 500, None
            differences.append(f"request {index}: expected {want['method']} {json.dumps(want['params'])[:300]}"
                               f"\n  got {method} {json.dumps(params)[:300]}")
            return 500, None
        if want["status"] != 200:
            return want["status"], None
        return 200, {key: want[key] for key in ("result", "error") if key in want}

    work = os.path.join(STATE, "replay", "work")
    env = prepare(work, fixture)
    if fixture["signatures"]:
        path = os.path.join(STATE, "replay", "signatures.txt")
        with open(path, "w") as file:
            file.write("\n".join(fixture["signatures"]) + "\n")
        env["BASALT_TEST_SIGNATURES"] = path
    stub = Stub(respond)
    try:
        stdout, stderr, code = run_client(command, fixture["argv"], env, stub.port, work, fixture.get("stdin"))
    finally:
        stub.close()
    if not differences and position[0] < len(expected):
        differences.append(f"request {position[0]}: missing {expected[position[0]]['method']}")
    for label, got, want in (("stdout", stdout, fixture["stdout"].replace("{HOME}", work)),
                             ("stderr", stderr, (fixture["stderr"] if python else fixture.get("stderr_basalt", fixture["stderr"])).replace("{HOME}", work)),
                             ("exit code", code, fixture["exit_code"])):
        if not python and isinstance(want, str):
            want = want.replace("./basalt", "basalt")
        if not differences and got != want:
            if isinstance(got, str):
                got_lines, want_lines = got.splitlines(), want.splitlines()
                line = next((i for i, (a, b) in enumerate(zip(got_lines, want_lines)) if a != b),
                            min(len(got_lines), len(want_lines)))
                got, want = got_lines[line:line + 1], want_lines[line:line + 1]
                label = f"{label} line {line + 1}"
            differences.append(f"{label}: expected {want!r}\n  got {got!r}")
    return differences


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--client", help="client command line (default: the Python reference client)")
    parser.add_argument("fixtures", nargs="*")
    args = parser.parse_args()
    command = shlex.split(args.client) if args.client else PYCLIENT
    paths = args.fixtures or sorted(glob.glob(os.path.join(ROOT, "cli", "fixtures", "*.json")))
    failed = skipped = 0
    for path in paths:
        with open(path) as file:
            fixture = json.load(file)
        if command is PYCLIENT and fixture.get("reference") == "basalt":
            skipped += 1
            print(f"skip {fixture['name']} (the Python client lacks this behaviour)")
            continue
        differences = replay(command, fixture, command is PYCLIENT)
        print(f"{'ok  ' if not differences else 'DIFF'} {fixture['name']}")
        if differences:
            failed += 1
            print("  " + differences[0])
    print(f"{len(paths) - failed - skipped}/{len(paths) - skipped} match")
    raise SystemExit(1 if failed else 0)


if __name__ == "__main__":
    main()
