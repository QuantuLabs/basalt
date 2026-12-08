#!/usr/bin/env python3
"""Record the Python client's help texts and argument errors into tests/vectors."""

import json
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
COMMANDS = ["new", "address", "assets", "keygen", "send", "reclaim", "close-token", "sign", "plan", "claim", "encrypt", "decrypt"]
A = "US517G5965aydkZ46HS38QLi7UQiSojurfbQfKCELFx"
H = "00" * 32
CASES = [
    [], ["bogus"], ["send"], ["--yes", "send"], ["send", "--key"], ["sign"], ["plan"], ["claim"],
    ["send", A, "--token", A, "--asset", A], ["send", "--raw=1", A], ["--key=foo", "--keyx", "address"],
    ["reclaim", "abc"], ["claim", "x", "0", "--request", "1", "--next", H], ["new", "extra", "--zz"],
    ["plan", "--pay", "a:b", "--cancel"], ["plan", "--cancel", "--pay", A + ":5"], ["send", A, "1", "2"],
    ["send", A, "--priority-fee", "x"], ["send", A, "--priority-fee", "99999999999999999999999"],
    ["send", A, "--token", "0" * 45], ["send", A, "--token", "0OIl"], ["send", A, "--collection"],
    ["claim", A, "0", "--request", "1", "--next", H], ["claim", A, "5", "--request", "1", "--next", "zz"],
    ["claim", A, "5"], ["claim", A, "5", "--request", "1"], ["sign", "--request", "1", "--expires", "2", "--recipient", A],
    ["sign", "--amount", "0"], ["plan", "--pay", "abc"], ["plan", "--pay", A + ":0"], ["plan", "--domain", "12"],
    ["reclaim", A, "-1"], ["reclaim", A, "1", "2"], ["close-token"], ["address", "--verbose", "--devnet", "x"],
    ["send", "--asset"], ["--local", "--fees"], ["send", "--", A, "5"], ["send", A, "--nonce", "1"],
    ["sign", "--nonce", "x"], ["sign", "--sponsor", "bad"], ["plan", "--cancel", "--sponsor", "x"], ["claim", "--wallet", "bad"], ["-x"], ["--help", "bogus"],
]


def run(argv):
    env = {"PATH": os.environ["PATH"], "HOME": "/nonexistent-basalt-home", "LANG": "C.UTF-8", "COLUMNS": "80",
           "BASALT_RPC": "http://127.0.0.1:9"}
    done = subprocess.run(["/usr/local/bin/python3", "./basalt", *argv], cwd=ROOT, env=env,
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
    return {"argv": argv, "stdout": done.stdout.decode(), "stderr": done.stderr.decode(), "exit_code": done.returncode}


def main():
    for name in ["basalt", *COMMANDS]:
        argv = ["--help"] if name == "basalt" else [name, "--help"]
        with open(os.path.join(HERE, "vectors", "help", f"{name}.txt"), "w") as file:
            file.write(run(argv)["stdout"])
    with open(os.path.join(HERE, "vectors", "parse.json"), "w") as file:
        json.dump([run(argv) for argv in CASES], file, indent=1)


if __name__ == "__main__":
    main()
