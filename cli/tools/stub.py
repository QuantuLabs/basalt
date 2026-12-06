"""Local JSON-RPC stub and client runner shared by record.py and replay_check.py."""

import base64
import json
import os
import shutil
import subprocess
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(TOOLS, "..", ".."))
PYTHON = "/usr/local/bin/python3"
PYCLIENT = [PYTHON, os.path.join(TOOLS, "pyclient.py")]
GENESIS = "4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY"


class Stub:
    """Serves each request with responder(method, params) -> (status, reply) and logs the exchange."""

    def __init__(self, responder):
        self.responder = responder
        self.exchanges = []
        self.lock = threading.Lock()
        stub = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def do_POST(self):
                body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                with stub.lock:
                    status, reply = stub.responder(body["method"], body["params"])
                    stub.exchanges.append({"method": body["method"], "params": body["params"],
                                           "status": status, **(reply or {})})
                data = json.dumps({"jsonrpc": "2.0", "id": body["id"], **reply}).encode() if status == 200 else b""
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, *args):
                pass

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.port = self.server.server_address[1]
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()

    def close(self):
        self.server.shutdown()
        self.server.server_close()


def prepare(work, fixture):
    """Fresh work directory holding the fixture's files and hook inputs; returns the client environment."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    for name, text in fixture["files"].items():
        folder = work
        for part in os.path.dirname(name).split("/") if os.path.dirname(name) else ():
            folder = os.path.join(folder, part)
            os.makedirs(folder, mode=0o700, exist_ok=True)
        with open(os.path.join(work, name), "w") as file:
            file.write(text)
        os.chmod(os.path.join(work, name), 0o600)
    env = {"PATH": os.environ.get("PATH", ""), "HOME": work, "PQS_LOCAL_GENESIS": GENESIS,
           "PQS_OPENSSL": "/opt/homebrew/opt/openssl@3/bin/openssl", "LANG": "C.UTF-8"}
    if fixture.get("genpkey"):
        path = os.path.join(work, "..", "genpkey.pem")
        with open(path, "w") as file:
            file.write(fixture["genpkey"])
        env["BASALT_TEST_GENPKEY"] = os.path.abspath(path)
    if fixture.get("stdin") is not None:
        env["BASALT_TEST_SESSION"] = "1"
    if fixture.get("feekey"):
        path = os.path.join(work, "..", "feekey.json")
        with open(path, "w") as file:
            file.write(fixture["feekey"])
        os.chmod(path, 0o600)
        env["BASALT_TEST_FEEKEY"] = os.path.abspath(path)
    return env


def run_client(command, argv, env, port, cwd, stdin=None):
    env = {**env, "PQS_LOCAL_PORT": str(port)}
    argv = [word.replace("{RPC}", f"http://127.0.0.1:{port}") for word in argv]
    done = subprocess.run([*command, *argv], cwd=cwd, env=env, input=stdin.encode() if stdin else None,
                          stdin=None if stdin else subprocess.DEVNULL, capture_output=True, timeout=120)
    return done.stdout.decode(), done.stderr.decode(), done.returncode


def decode_transaction(wire):
    from solders.transaction import VersionedTransaction

    tx = VersionedTransaction.from_bytes(base64.b64decode(wire))
    message = tx.message
    keys = message.account_keys
    return {
        "signature": str(tx.signatures[0]),
        "blockhash": str(message.recent_blockhash),
        "instructions": [{
            "program": str(keys[ix.program_id_index]),
            "accounts": [[str(keys[i]), message.is_signer(i), message.is_maybe_writable(i)] for i in ix.accounts],
            "data": base64.b64encode(bytes(ix.data)).decode(),
        } for ix in message.instructions],
    }


def fail(text):
    print(text, file=sys.stderr)
    raise SystemExit(1)
