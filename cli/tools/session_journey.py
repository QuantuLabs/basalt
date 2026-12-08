#!/usr/bin/env python3
"""The interactive wallet driven through a pseudo-terminal on a local validator, checked against the chain.

Run: python3 cli/tools/session_journey.py BASALT_BINARY WORK_DIR, with the validator and environment of journey.sh
(PQS_LOCAL_PORT, PQS_LOCAL_FEE_PAYER, PQS_LOCAL_GENESIS; solana, solana-keygen, spl-token on PATH), plus
VALIDATOR_PID, the validator process paused for one refresh.
KEEP_GOING=1 runs every step and reports all failures; otherwise the first failure stops the run.
JOURNEY_NETWORK=devnet|mainnet runs the same steps on the public endpoint, with JOURNEY_FUNDER and
JOURNEY_CHECK_RPC_FILE as journey.sh takes them; JOURNEY_BUDGET_ONLY=1 prints the budget and stops.
"""
import fcntl
import hashlib
import json
import os
import re
import select
import shutil
import signal
import stat
import struct
import subprocess
import sys
import termios
import threading
import http.server
import time
import urllib.error
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import journey_net  # noqa: E402

BASALT, WORK = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
NETWORK = os.environ.get("JOURNEY_NETWORK", "local")
if NETWORK == "local":
    PORT, PAYER, GENESIS = (os.environ[k] for k in ("PQS_LOCAL_PORT", "PQS_LOCAL_FEE_PAYER", "PQS_LOCAL_GENESIS"))
    RPC = f"http://127.0.0.1:{PORT}"
    SEND, SENT, HELD22, HELDF = "0.01", 10_000_000, "50", "99"
else:
    if os.environ.get("JOURNEY_BUDGET_ONLY") == "1":
        funder = os.environ["JOURNEY_FUNDER"]
        if os.path.isfile(funder):
            funder = subprocess.run(["solana-keygen", "pubkey", funder], capture_output=True, text=True).stdout.strip()
        journey_net.budget(NETWORK, funder, "session_journey.py")
        sys.exit(0)
    PAYER = os.path.abspath(os.environ["JOURNEY_FUNDER"])
    RPC = journey_net.check_url()
    SEND, SENT, HELD22, HELDF = "0.001", 1_000_000, "20", "10"
TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
ANSI = re.compile(rb"\x1b\[[0-9;?]*[A-Za-z]|\x1b[78]|\r")
KEEP_GOING = os.environ.get("KEEP_GOING") == "1"
WAIT = 60.0


class Failed(Exception):
    """An assertion of a step that did not hold."""


def check(ok, text):
    """Fails the current step with `text` unless `ok`."""
    if not ok:
        raise Failed(text)


def call(method, params):
    """One JSON-RPC call to the local validator."""
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    request = urllib.request.Request(RPC, body, {"content-type": "application/json"})
    reply = json.load(urllib.request.urlopen(request, timeout=30, context=journey_net.TLS))
    if "error" in reply:
        raise Failed(f"{method}: {reply['error']}")
    return reply["result"]


def lamports(address, commitment="confirmed"):
    """The SOL balance of an address in lamports."""
    return call("getBalance", [address, {"commitment": commitment}])["value"]


def token_units(account, commitment="confirmed"):
    """The raw token amount of a token account, 0 when absent."""
    info = call("getAccountInfo", [account, {"commitment": commitment, "encoding": "base64"}])["value"]
    if info is None:
        return 0
    return int(call("getTokenAccountBalance", [account, {"commitment": commitment}])["value"]["amount"])


def spendable(address):
    """The lamports of the wallet above its rent-exempt minimum."""
    info = call("getAccountInfo", [address, {"commitment": "confirmed", "encoding": "base64"}])["value"]
    size = len(__import__("base64").b64decode(info["data"][0])) if info else 0
    size = size or 81
    return lamports(address) - call("getMinimumBalanceForRentExemption", [size])


def exists(address, commitment="confirmed"):
    """Whether an account exists."""
    return call("getAccountInfo", [address, {"commitment": commitment, "encoding": "base64"}])["value"] is not None


def history(address):
    """The signatures that touched an address."""
    rows = call("getSignaturesForAddress", [address, {"limit": 1000, "commitment": "confirmed"}])
    return {r["signature"] for r in rows}


def transaction(signature):
    """The confirmed transaction with its metadata."""
    for _ in range(30):
        tx = call("getTransaction", [signature, {"encoding": "json", "commitment": "confirmed",
                                                  "maxSupportedTransactionVersion": 1}])
        if tx:
            return tx
        time.sleep(0.5)
    raise Failed(f"no metadata for {signature}")


def delta(tx, address):
    """The change of an address's lamports in one transaction."""
    meta, keys = tx["meta"], tx["transaction"]["message"]["accountKeys"]
    loaded = meta.get("loadedAddresses", {})
    keys = keys + loaded.get("writable", []) + loaded.get("readonly", [])
    return sum(meta["postBalances"][i] - meta["preBalances"][i] for i, k in enumerate(keys) if k == address)


def run(*argv, env=None, ok=True):
    """Runs a helper command and returns its standard output."""
    done = subprocess.run(argv, capture_output=True, text=True, env=env, stdin=subprocess.DEVNULL)
    if ok and done.returncode != 0:
        raise Failed(f"{' '.join(argv)} exited {done.returncode}: {done.stderr.strip()}")
    return done.stdout


def endpoint():
    """The endpoint options of solana and spl-token: the check endpoint through a config file off the network."""
    return ["--url", RPC] if NETWORK == "local" else ["--config", os.path.join(WORK, "check.yml")]


def sol(*args):
    """The Solana CLI paid by the validator payer."""
    config = ["--config", "/dev/null"] if NETWORK == "local" else []
    return run("solana", *config, *endpoint(), "--keypair", PAYER, "--commitment", "confirmed", *args)


def spl(*args):
    """spl-token paid by the validator payer."""
    return run("spl-token", *endpoint(), "--fee-payer", PAYER, *args, env=dict(os.environ, HOME=WORK))


def closed(address, *args):
    """A cleanup command of spl-token that closes `address`, repeated until the account is gone."""
    for _ in range(4):
        try:
            return spl(*args)
        except Failed:
            time.sleep(5)
            if call("getAccountInfo", [address, {"commitment": "confirmed", "encoding": "base64"}])["value"] is None:
                return ""
    return spl(*args)


def fresh(name):
    """A new keypair file in WORK and its address."""
    path = os.path.join(WORK, f"{name}.json")
    run("solana-keygen", "new", "--config", "/dev/null", "--no-bip39-passphrase", "--silent", "--force",
        "--outfile", path)
    return run("solana-keygen", "pubkey", path).strip()


def associated(mint, owner, program=None):
    """The associated token account of an owner."""
    extra = ["--program-id", program] if program else []
    out = spl("address", *extra, "--token", mint, "--owner", owner, "--verbose")
    return re.search(r"Associated token address: *(\S+)", out).group(1)


def token_to_wallet(wallet, decimals, amount, program=None, fee_bps=None):
    """A new mint with `amount` tokens moved to the wallet; returns the mint."""
    extra = ["--program-id", program] if program else []
    if fee_bps:
        extra += ["--transfer-fee-basis-points", str(fee_bps), "--transfer-fee-maximum-fee", "1000"]
    payer = run("solana-keygen", "pubkey", PAYER).strip()
    if NETWORK != "local" and program:
        extra += ["--enable-close"]
    mint = re.search(r"Address: *(\S+)", spl("create-token", *extra, "--mint-authority", payer,
                                             "--decimals", str(decimals))).group(1)
    if NETWORK != "local":
        spl("create-account", mint, "--owner", wallet)
        spl("mint", mint, str(amount), associated(mint, wallet, program), "--mint-authority", PAYER)
        return mint
    spl("create-account", mint, "--owner", PAYER)
    spl("mint", mint, str(amount), "--mint-authority", PAYER)
    spl("transfer", "--owner", PAYER, mint, str(amount), wallet, "--fund-recipient", "--allow-unfunded-recipient",
        "--allow-non-system-account-recipient")
    return mint


class Relay(http.server.ThreadingHTTPServer):
    """An RPC relay to the validator that lets one sendTransaction through and holds the next ones."""

    daemon_threads = True

    def __init__(self):
        self.sent, self.held = 0, threading.Event()
        super().__init__(("127.0.0.1", 0), RelayHandler)
        threading.Thread(target=self.serve_forever, daemon=True).start()


class RelayHandler(http.server.BaseHTTPRequestHandler):
    """Forwards one JSON-RPC request."""

    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def do_POST(self):
        body = self.rfile.read(int(self.headers["content-length"]))
        if b'"sendTransaction"' in body:
            if self.server.sent >= 1:
                self.server.held.wait()
                return
            self.server.sent += 1
        request = urllib.request.Request(RPC, body, {"content-type": "application/json"})
        reply = urllib.request.urlopen(request, timeout=30).read()
        self.send_response(200)
        self.send_header("content-type", "application/json")
        self.send_header("content-length", str(len(reply)))
        self.end_headers()
        self.wfile.write(reply)


class Tty:
    """The basalt session in a pseudo-terminal of 80 columns and 40 rows."""

    def __init__(self, log, env, args=None):
        args = NET_ARGS if args is None else args
        master, slave = os.openpty()
        fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 80, 0, 0))
        self.proc = subprocess.Popen([BASALT, *args], stdin=slave, stdout=slave, stderr=slave, env=env,
                                     start_new_session=True, close_fds=True)
        os.close(slave)
        self.fd, self.raw, self.at, self.log = master, b"", 0, log

    def text(self):
        """Everything shown so far, without colours or carriage returns."""
        return ANSI.sub(b"", self.raw).decode("utf-8", "replace")

    def pump(self, timeout):
        """Reads what the program wrote within `timeout` seconds; False at end of output."""
        ready, _, _ = select.select([self.fd], [], [], timeout)
        if not ready:
            return True
        try:
            chunk = os.read(self.fd, 65536)
        except OSError:
            chunk = b""
        if not chunk:
            return False
        self.raw += chunk
        with open(self.log, "ab") as out:
            out.write(chunk)
        return True

    def expect(self, pattern, wait=WAIT):
        """Waits until `pattern` appears after the last match; returns the text up to and including it."""
        deadline = time.time() + wait
        while True:
            text = self.text()
            found = re.search(pattern, text[self.at:])
            if found:
                seen = text[self.at:self.at + found.end()]
                self.at += found.end()
                return seen
            left = deadline - time.time()
            alive = left > 0 and self.pump(min(0.5, left))
            if not alive and (left <= 0 or self.proc.poll() is not None):
                raise Failed(f"waited for {pattern!r}; the screen shows: {text[self.at:][-600:]!r}")

    def type(self, line):
        """Types one line and Enter."""
        with open(self.log, "ab") as out:
            out.write(f"\n<<typed {line!r}>>\n".encode())
        os.write(self.fd, line.encode() + b"\r")

    def esc(self):
        """Presses Esc: one step back."""
        with open(self.log, "ab") as out:
            out.write(b"\n<<Esc>>\n")
        os.write(self.fd, b"\x1b")

    def main(self):
        """Waits for the main screen and its prompt; returns the screen."""
        seen = self.expect(r"  q  Quit\n\n  ↑↓ choose · Enter select\n  > ")
        J.screen = seen[max(seen.rfind("Basalt"), seen.rfind("B A S A L T")):]
        return J.screen

    def close(self, wait=15):
        """Closes the terminal and returns the exit code, None when the program does not stop."""
        try:
            os.close(self.fd)
        except OSError:
            pass
        try:
            return self.proc.wait(wait)
        except subprocess.TimeoutExpired:
            os.killpg(self.proc.pid, signal.SIGKILL)
            self.proc.wait()
            return None

    def finish(self, wait=15):
        """Waits for the program to exit on its own, reading its output."""
        deadline = time.time() + wait
        while self.proc.poll() is None and time.time() < deadline:
            self.pump(0.2)
        while self.pump(0.1) and select.select([self.fd], [], [], 0)[0]:
            pass
        return self.proc.poll()


def screen_value(screen, label, nth=0):
    """The value after a label at the start of a line of the main screen."""
    found = re.findall(rf"^  {label} +(\S+)", screen, re.M)
    check(len(found) > nth, f"no {label!r} line on the screen:\n{screen}")
    return found[nth]


def units(amount, decimals=9):
    """A decimal amount as the integer of its smallest units."""
    whole, _, frac = amount.partition(".")
    return int(whole) * 10 ** decimals + int((frac + "0" * decimals)[:decimals] or 0)


class Journey:
    """The steps, their counters and the final checks."""

    def __init__(self):
        shutil.rmtree(WORK, ignore_errors=True)
        os.makedirs(os.path.join(WORK, "bin"))
        self.home = os.path.join(WORK, "home")
        os.makedirs(self.home)
        self.opened = os.path.join(WORK, "opened.txt")
        for name in ("open", "xdg-open"):
            stub = os.path.join(WORK, "bin", name)
            with open(stub, "w") as out:
                out.write(f'#!/bin/sh\nfor a; do last=$a; done\nprintf "%s\\n" "$last" >> "{self.opened}"\n')
            os.chmod(stub, 0o755)
        os.makedirs(os.path.join(WORK, ".config", "solana"))
        os.symlink(PAYER, os.path.join(WORK, ".config", "solana", "id.json"))
        self.relay = None
        if NETWORK != "local":
            with open(os.devnull, "w") as quiet, open(os.path.join(WORK, "check.yml.path"), "w") as out:
                sys.stdout, saved = quiet, sys.stdout
                journey_net.write_config(WORK)
                sys.stdout = saved
            journey_net.genesis(NETWORK, os.path.join(WORK, "check.yml"))
            self.relay = journey_net.Relay(NETWORK, os.path.join(WORK, "relay.jsonl"))
            self.relay.label = lambda: getattr(self, "current", "-")
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(("BASALT_", "PQS_LOCAL_FEE_PAYER"))}
        self.env.update(HOME=self.home, TERM="xterm-256color", PATH=os.path.join(WORK, "bin") + ":" + os.environ["PATH"],
                        COLUMNS="80", LINES="40")
        self.env.pop("NO_COLOR", None)
        self.rows, self.failures, self.sigs, self.finals, self.dests = [], [], {}, [], []
        self.tty = None
        self.fee = self.wallet = None

    def open(self, step):
        """A new session whose output goes to the step's transcript."""
        self.tty = Tty(os.path.join(WORK, f"{step}.raw"), self.env)
        return self.tty

    def step(self, name, body, session=True):
        """Runs one step, counting the fee key's new transactions and their fees."""
        log = os.path.join(WORK, f"{name}.raw")
        self.current = name
        if self.tty:
            self.tty.log = log
        before = history(self.fee) if self.fee else set()
        start, result = time.time(), "ok"
        try:
            if session and self.fee:
                self.back()
            body()
        except (Failed, OSError, urllib.error.URLError, subprocess.SubprocessError) as error:
            result = "FAILED"
            self.failures.append((name, str(error), log))
            print(f"FAILED {name}: {error}\ntranscript {log}", file=sys.stderr)
        seconds = time.time() - start
        sigs = sorted(self.listed() - before) if self.fee else []
        self.sigs[name] = sigs
        fees = sum(transaction(s)["meta"]["fee"] for s in sigs)
        self.rows.append((name, len(sigs), fees, seconds, result))
        print(f"{result} {name}")
        if result != "ok":
            if not KEEP_GOING:
                self.report()
                sys.exit(1)
            if self.tty:
                self.tty.close(5)
            self.tty = None
        return sigs

    def listed(self):
        """The fee key's history, once it lists every transaction the endpoint accepted in this step."""
        seen = history(self.fee)
        if NETWORK != "local":
            for _ in range(30):
                if set(journey_net.sent(os.path.join(WORK, "relay.jsonl"), self.current)) <= seen:
                    break
                time.sleep(1)
                seen = history(self.fee)
        return seen

    def back(self):
        """A new session on its main screen when none is open."""
        if self.tty is None or self.tty.proc.poll() is not None:
            self.tty = Tty(os.path.join(WORK, f"{self.current}.raw"), self.env)
            self.tty.main()

    def txs(self, name, count):
        """The step sent exactly `count` transactions from the fee key."""
        got = len(self.listed() - self.mark)
        check(got == count, f"{name}: the fee key signed {got} transactions, expected {count}")

    def report(self):
        """The table, the binary hash and the failures."""
        digest = hashlib.sha256(open(BASALT, "rb").read()).hexdigest()
        print(f"\nbinary sha256 {digest}")
        print(f"{'step':<28} {'txs':>4} {'fees':>8} {'seconds':>8}  result")
        for name, count, fees, seconds, result in self.rows:
            print(f"{name:<28} {count:>4} {fees:>8} {seconds:>8.1f}  {result}")
        for name, text, log in self.failures:
            print(f"\nFAILED {name}: {text}\ntranscript {log}")


J = Journey()
NET_ARGS = ("--local",)
HINT = "basalt --local"
if NETWORK != "local":
    # The network and endpoint chosen by environment: the session refuses a send when they are given as options.
    NET_ARGS, HINT = (), f"basalt --network {NETWORK}"
    J.env.update(BASALT_NETWORK=NETWORK, BASALT_RPC=f"http://127.0.0.1:{J.relay.server_port}")
FUND_TEXT = "Send test SOL to the wallet address to start." if NETWORK == "devnet" else \
    "Send SOL to the wallet address to start."


def start_mark():
    J.mark = history(J.fee) if J.fee else set()


def first_start():
    tty = J.open("first-start")
    seen = tty.expect(r"  q      Quit\n\n  ↑↓ choose · Enter select\n  > ")
    check("B A S A L T" in seen and "post-quantum wallet" in seen, f"no stone banner:\n{seen}")
    check("No wallet on this computer yet." in seen, f"no first-start text:\n{seen}")
    check(re.search(r"^  2  Import a wallet from a backup$", seen, re.M), f"no import choice:\n{seen}")
    tty.type("")
    tty.expect(r"Encrypt its key with a password\? \[Y/n\] > ")
    tty.type("n")
    seen = tty.expect(r"Press Enter to continue\n  > ")
    folder = os.path.join(J.home, ".basalt")
    wallets = os.path.join(folder, "wallets")
    check("Your wallet is ready." in seen, f"no ready line:\n{seen}")
    check(re.search(rf"^  Folder +{re.escape(folder)}$", seen, re.M), f"the key folder is not shown:\n{seen}")
    check("~/.basalt/wallets/wallet-1.pem" in seen and "~/.basalt/fees.json" in seen, f"key paths not shown:\n{seen}")
    for name in ("wallets/wallet-1.pem", "fees.json"):
        mode = stat.S_IMODE(os.stat(os.path.join(folder, name)).st_mode)
        check(mode == 0o600, f"{name} mode {oct(mode)}, expected 0o600")
    for path in (folder, wallets):
        mode = stat.S_IMODE(os.stat(path).st_mode)
        check(mode == 0o700, f"{path} mode {oct(mode)}, expected 0o700")
    tty.type("")
    screen = tty.main()
    J.wallet = screen_value(screen, "Wallet")
    J.fee = screen_value(screen, "Fee key")
    check(screen_value(screen, "SOL") == "0", "the wallet is not shown at 0")
    check(FUND_TEXT in screen, "no funding hint for the wallet")
    rent = call("getMinimumBalanceForRentExemption", [93]) + call("getMinimumBalanceForRentExemption", [0])
    minimum = 3 * 5000 + rent
    hint = re.search(r"Add at least (\S+) SOL to the fee key before your first send\.", screen)
    check(hint is not None, "no funding hint for the fee key")
    check(units(hint.group(1)) == minimum, f"fee key hint {hint.group(1)} SOL, computed {minimum} lamports")
    check(not history(J.fee) and not history(J.wallet), "something was sent")


def fund_and_refresh():
    if NETWORK == "local":
        wallet, fee = 10 ** 9, 10 ** 8
    else:
        rent = lambda size: call("getMinimumBalanceForRentExemption", [size])
        J.funder = run("solana-keygen", "pubkey", PAYER).strip()
        J.funder_start, J.funder_before = lamports(J.funder), history(J.funder)
        journey_net.budget(NETWORK, J.funder, "session_journey.py")
        # The wallet: its account, the SOL send, the fee key top-up, the plan payment and the stopped
        # send. The fee key: what one send needs, the four
        # recipient token accounts it opens, and the fees.
        wallet = rent(121) + 4 * SENT
        fee = 3 * 5000 + rent(93) + rent(0) + 2 * rent(165) + rent(170) + rent(178) + 500_000
    J.fee_funded = fee
    sol("transfer", J.wallet, f"{wallet / 1e9:.9f}", "--allow-unfunded-recipient")
    sol("transfer", J.fee, f"{fee / 1e9:.9f}", "--allow-unfunded-recipient")
    J.tty.type("3")
    screen = J.tty.main()
    shown, expected = units(screen_value(screen, "SOL", 0)), spendable(J.wallet)
    check(shown == expected, f"wallet shows {shown} lamports, chain {expected}:\n{screen}")
    check(units(screen_value(screen, "SOL", 1)) == fee, f"fee key SOL not {fee} lamports:\n{screen}")
    check("Add at least" not in screen, "funding hint still shown")


def receive():
    J.tty.type("2")
    seen = J.tty.expect(r"Press Enter to continue")
    derived = run(BASALT, *NET_ARGS, "address", env=J.env).strip().split()[-1]
    check(derived == J.wallet, f"address command {derived}, screen {J.wallet}")
    check(re.search(rf"^  {J.wallet}$", seen, re.M), "the receive screen does not show the wallet address")
    J.tty.type("")
    J.tty.main()


def open_send(asset="1"):
    """Send on the main screen, then the asset typed at the list; returns the text up to the amount prompt."""
    J.tty.type("1")
    J.tty.expect(r"Asset +> ")
    J.tty.type(asset)
    return J.tty.expect(r"Amount +\(up to [0-9.]+\) > ")


def more(label):
    """Opens More and types the number of the entry with this label."""
    J.tty.type("4")
    menu = J.tty.expect(r"  > ")
    entry = re.search(rf"^  (\d+)  {re.escape(label)}$", menu, re.M)
    check(entry is not None, f"no {label!r} entry:\n{menu}")
    J.tty.type(entry.group(1))


def fee_top_up():
    """More → Refill the fee key from the wallet: the wallet pays the fee key, which pays only the network fees."""
    start_mark()
    J.tty.type("3")
    J.tty.main()
    wallet, fee = spendable(J.wallet), lamports(J.fee)
    more("Refill the fee key from the wallet")
    J.tty.expect(r"Amount +\(up to [0-9.]+\) > ")
    J.tty.type(SEND)
    seen = J.tty.expect(r"Send now\? \[y/N\] ")
    check(re.search(rf"^  To +your fee key {J.fee}$", seen, re.M), f"the review does not name the fee key:\n{seen}")
    check(re.search(rf"^  From +{J.wallet}$", seen, re.M), f"the review does not name the paying wallet:\n{seen}")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    J.tty.main()
    sigs = sorted(J.listed() - J.mark)
    charged = sum(transaction(s)["meta"]["fee"] for s in sigs)
    check(spendable(J.wallet) == wallet - SENT, f"wallet {spendable(J.wallet)}, expected {wallet - SENT}")
    check(lamports(J.fee) == fee + SENT - charged, f"fee key {lamports(J.fee)}, expected {fee + SENT - charged}")
    J.txs("fee-top-up", 3)


def plan_from_screen():
    """More → Payment plans: install two payments, pay the first by pasting its printed claim line, cancel."""
    start_mark()
    J.p1, p2 = fresh("p1"), fresh("p2")
    more("Payment plans")
    J.tty.expect(r"Esc back\n  > ")
    J.tty.type("1")
    for to in (J.p1, p2):
        J.tty.expect(r"Pay \d to  (\(Enter to finish\) )?> ")
        J.tty.type(to)
        J.tty.expect(r"Amount +> ")
        J.tty.type(SEND)
    J.tty.expect(r"Pay 3 to  \(Enter to finish\) > ")
    J.tty.type("")
    seen = J.tty.expect(r"Continue\? \[y/N\] ")
    check(f"From wallet {J.wallet}." in seen, f"the plan does not name the paying wallet:\n{seen}")
    J.tty.type("y")
    seen = J.tty.expect(r"Press Enter to continue")
    claims = re.findall(r"^  (basalt .* claim .*)$", seen, re.M)
    check(len(claims) == 2, f"the plan printed {len(claims)} claim lines:\n{seen}")
    J.tty.type("")
    J.tty.main()
    J.txs("plan-install", 3)
    start_mark()
    more("Payment plans")
    J.tty.expect(r"Esc back\n  > ")
    J.tty.type("2")
    J.tty.expect(r"Paste the claim command > ")
    J.tty.type(claims[0])
    J.tty.expect(r"Continue\? \[y/N\] ")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    J.tty.main()
    check(lamports(J.p1) == SENT, f"first payee holds {lamports(J.p1)}, expected {SENT}")
    J.txs("plan-claim", 1)
    start_mark()
    more("Payment plans")
    J.tty.expect(r"Esc back\n  > ")
    J.tty.type("3")
    seen = J.tty.expect(r"Continue\? \[y/N\] ")
    check(f"From wallet {J.wallet}." in seen, f"the cancel does not name the paying wallet:\n{seen}")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    J.tty.main()
    J.txs("plan-cancel", 3)
    check(lamports(p2) == 0, "the second payee was paid")
    J.finals.append(("plan-from-screen", J.p1, SENT, None))


def send_sol():
    start_mark()
    J.r1 = fresh("r1")
    before = units(screen_value(J.screen, "SOL"))
    open_send()
    J.tty.type(SEND)
    J.tty.expect(r"To +> ")
    J.tty.type(J.r1)
    seen = J.tty.expect(r"Send now\? \[y/N\] ")
    check(SEND in seen and J.r1 in seen.split("To ")[-1], f"the question does not show amount and recipient:\n{seen}")
    check(re.search(rf"^  From +{J.wallet}$", seen, re.M), f"the review does not name the paying wallet:\n{seen}")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    screen = J.tty.main()
    after = units(screen_value(screen, "SOL"))
    check(after == before - SENT == spendable(J.wallet), f"wallet shows {after}, before {before}:\n{screen}")
    check(lamports(J.r1) == SENT, f"recipient not credited {SEND}")
    J.txs("send-sol", 3)
    J.finals.append(("send-sol", J.r1, SENT, None))


def declined():
    start_mark()
    for answer in ("n", ""):
        open_send()
        J.tty.type(SEND)
        J.tty.expect(r"To +> ")
        J.tty.type(J.r1)
        J.tty.expect(r"Send now\? \[y/N\] ")
        J.tty.type(answer)
        seen = J.tty.expect(r"Press Enter to continue")
        check(re.search(r"^  Cancelled\. Nothing was sent\.$", seen, re.M), f"answer {answer!r}: no cancel line:\n{seen}")
        check("Error" not in seen, f"answer {answer!r}: the word Error is shown:\n{seen}")
        J.tty.type("")
        J.tty.main()
    J.txs("send-declined", 0)


def bad_input():
    start_mark()
    open_send()
    J.tty.type("1000")
    J.tty.expect(r"To +> ")
    J.tty.type(J.r1)
    seen = J.tty.expect(r"Press Enter to continue")
    check("Send now? [y/N]" not in seen and "Confirmed" not in seen, f"amount above the balance went on:\n{seen}")
    check(re.search(r"\b(enough|more than|only|add)\b", seen, re.I), f"no clear refusal for 1000 SOL:\n{seen}")
    J.tty.type("")
    J.tty.main()
    open_send()
    J.tty.type(SEND)
    J.tty.expect(r"To +> ")
    J.tty.type("not-an-address")
    J.tty.expect(r"This is not a Solana address\.")
    J.tty.expect(r"To +> ")
    J.tty.type("")
    went_back("To", r"Amount +\(up to [0-9.]+\) > ")
    went_back("Amount", r"Asset +> ")
    went_back("Asset", None)
    open_send()
    J.tty.type("abc")
    J.tty.expect(r"Type an amount such as 0\.5\.")
    J.tty.expect(r"Amount +\(up to [0-9.]+\) > ")
    J.tty.type("")
    went_back("Amount", r"Asset +> ")
    went_back("Asset", None)
    J.tty.type("1")
    J.tty.expect(r"Asset +> ")
    J.tty.esc()
    went_back("Asset", None)
    J.txs("send-bad-input", 0)


def went_back(prompt, before):
    """An empty answer or Esc at this Send prompt asks the one before it again, or shows the main screen after the list;
    nothing is said to be sent or cancelled."""
    seen = J.tty.main() if before is None else J.tty.expect(before)
    check("Cancelled" not in seen and "Press Enter" not in seen, f"empty {prompt}: more than a step back:\n{seen}")
    if before is not None:
        J.tty.esc()


def send_token(name, mint, decimals, amount, held, program=None, fee_bps=None):
    """Sends `amount` of a token picked by its number; returns the recipient's token account."""
    start_mark()
    J.tty.type("3")
    J.tty.main()
    to = fresh(name)
    J.tty.type("1")
    listing = J.tty.expect(r"Asset +> ")
    short = f"{mint[:4]}…{mint[-3:]}"
    row = re.search(rf"^  (\d+)  Token +(\S+) +{re.escape(short)}$", listing, re.M)
    check(row is not None, f"{short} not in the list:\n{listing}")
    check(row.group(2) == held, f"list shows {row.group(2)}, expected {held}")
    J.tty.type(row.group(1))
    if amount is None:
        seen = J.tty.expect(r"To +> ")
        check("Amount" not in seen, f"amount asked for a single unit:\n{seen}")
    else:
        J.tty.expect(rf"Amount +\(up to {re.escape(held)}\) > ")
        J.tty.type(amount)
        J.tty.expect(r"To +> ")
    J.tty.type(to)
    seen = J.tty.expect(r"Send now\? \[y/N\] ")
    received = units(amount or "1", decimals)
    if fee_bps:
        received -= min(1000, -(-received * fee_bps // 10_000))
        check(re.search(rf"^  Receives +{received / 10 ** decimals:g} \(the token charges ", seen, re.M),
              f"fee not shown:\n{seen}")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    J.tty.main()
    dest = associated(mint, to, program)
    check(token_units(dest) == received, f"recipient holds {token_units(dest)}, expected {received}")
    J.txs(name, 3)
    J.finals.append((name, dest, received, "token"))
    J.dests.append((name, dest))
    return dest


def tokens_setup():
    J.spl = token_to_wallet(J.wallet, 6, 100)
    J.t22 = token_to_wallet(J.wallet, 2, int(HELD22), TOKEN_2022)
    J.t22f = token_to_wallet(J.wallet, 2, 100 if NETWORK == "local" else int(HELDF), TOKEN_2022, 100)
    J.nft = token_to_wallet(J.wallet, 0, 1)


def stopped_and_return():
    start_mark()
    before = lamports(J.fee)
    J.tty.close(5)
    if NETWORK == "local":
        relay = Relay()
        J.tty = Tty(os.path.join(WORK, "stopped-send-and-return.raw"), dict(J.env, PQS_LOCAL_PORT=str(relay.server_port)))
    else:
        relay = J.relay
        relay.passed, relay.hold_sends_after = [], 1
        J.tty = Tty(os.path.join(WORK, "stopped-send-and-return.raw"), J.env)
    try:
        J.tty.main()
        open_send()
        J.tty.type("0.001")
        J.tty.expect(r"To +> ")
        J.tty.type(J.funder if NETWORK != "local" else fresh("stopped"))
        J.tty.expect(r"Send now\? \[y/N\] ")
        J.tty.type("y")
        deadline = time.time() + WAIT
        while not ((relay.sent if NETWORK == "local" else relay.passed) and history(J.fee) - J.mark):
            check(time.time() < deadline and J.tty.proc.poll() is None, "no first transaction")
            J.tty.pump(0.1)
        os.killpg(J.tty.proc.pid, signal.SIGKILL)
        J.tty.close(5)
    finally:
        if NETWORK == "local":
            relay.held.set()
            relay.shutdown()
            relay.server_close()
        else:
            relay.hold_sends_after = None
            relay.released.set()
            time.sleep(1)
            relay.released.clear()
    settled = history(J.fee)
    for _ in range(10):
        time.sleep(2)
        now = history(J.fee)
        if now == settled:
            break
        settled = now
    stopped = sorted(settled - J.mark)
    check(stopped, "the stopped send left no transaction")
    created = [k for s in stopped for k, d in deltas(transaction(s)).items() if d > 0 and k not in (J.r1, J.wallet)]
    check(created, "no deposit found in the stopped send")
    receipt = created[0]
    deposit = sum(delta(transaction(s), receipt) for s in stopped)
    tty = J.open("stopped-send-and-return")
    screen = tty.main()
    line = re.search(r"r  Return the waiting deposit \(([0-9,]+) lamports\)", screen)
    check(line is not None, f"the waiting deposit is not shown:\n{screen}")
    check(int(line.group(1).replace(",", "")) == deposit, f"shown {line.group(1)}, chain {deposit}")
    mark = history(J.fee)
    tty.type("r")
    tty.expect(r"Continue\? \[y/N\] ")
    tty.type("y")
    tty.expect(r"Returned ")
    tty.expect(r"Press Enter to continue")
    tty.type("")
    screen = tty.main()
    check("Return the waiting deposit" not in screen, "deposit still offered")
    back = []
    for _ in range(60):
        back = sorted(history(J.fee) - mark)
        if back:
            break
        time.sleep(1)
    charged = sum(transaction(s)["meta"]["fee"] for s in stopped + back)
    refund = -sum(delta(transaction(s), receipt) for s in back)
    check(refund == deposit, f"refund {refund}, deposit {deposit}")
    expected = before - charged - deposit + refund
    check(lamports(J.fee) == expected, f"fee key {lamports(J.fee)}, computed {expected}")
    check(not exists(receipt), "receipt still open")
    J.finals.append(("stopped-send-and-return", J.fee, expected, None))
    J.finals.append(("stopped-send-and-return", receipt, None, "absent"))


def deltas(tx):
    """Every account's lamport change in one transaction."""
    meta, keys = tx["meta"], tx["transaction"]["message"]["accountKeys"]
    return {k: meta["postBalances"][i] - meta["preBalances"][i] for i, k in enumerate(keys)}


def close_token():
    start_mark()
    source = associated(J.spl, J.wallet)
    rent = lamports(source)
    vault = lamports(J.wallet)
    more("Close an empty token account")
    listing = J.tty.expect(r"  > ")
    row = re.search(rf"^  (\d+)  {J.spl}$", listing, re.M)
    check(row is not None, f"{J.spl} not offered:\n{listing}")
    J.tty.type(row.group(1))
    J.tty.expect(r"Continue\? \[y/N\] ")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    J.tty.main()
    check(not exists(source), "token account still open")
    check(lamports(J.wallet) == vault + rent, f"wallet {lamports(J.wallet)}, expected {vault} + {rent} rent")
    J.finals.append(("close-token", source, None, "absent"))


def keys_changed():
    start_mark()
    other = os.path.join(WORK, "homeB")
    os.makedirs(other)
    env = dict(J.env, HOME=other)
    run(BASALT, *NET_ARGS, "new", env=env)
    b = run(BASALT, *NET_ARGS, "address", env=env).strip().split()[-1]
    key = os.path.join(J.home, ".basalt", "wallets", "wallet-1.pem")
    saved = open(key, "rb").read()
    J.tty.type("3")
    J.tty.main()
    try:
        with open(key, "wb") as out:
            out.write(open(os.path.join(other, ".basalt", "wallets", "wallet-1.pem"), "rb").read())
        open_send()
        J.tty.type(SEND)
        J.tty.expect(r"To +> ")
        J.tty.type(J.r1)
        seen = J.tty.expect(r"  q  Quit\n\n  ↑↓ choose · Enter select\n  > ")
        check("The key files changed" in seen, f"no key-files-changed line:\n{seen}")
        check("Send now? [y/N]" not in seen, "asked to send after the change")
        screen = seen[seen.rfind("Basalt"):]
        check(screen_value(screen, "Wallet") == b, f"screen does not show wallet B {b}:\n{screen}")
        J.txs("keys-changed", 0)
    finally:
        with open(key, "wb") as out:
            out.write(saved)
    J.tty.type("3")
    check(screen_value(J.tty.main(), "Wallet") == J.wallet, "wallet A not shown after the key file returned")


def stale_refresh():
    start_mark()
    if NETWORK == "local":
        pid = int(os.environ["VALIDATOR_PID"])
        os.kill(pid, signal.SIGSTOP)
    else:
        J.relay.holding = True
    try:
        J.tty.type("3")
        seen = J.tty.expect(r"  q  Quit\n\n  ↑↓ choose · Enter select\n  > ", wait=120)
    finally:
        if NETWORK == "local":
            os.kill(pid, signal.SIGCONT)
        else:
            J.relay.holding = False
            J.relay.released.set()
            time.sleep(1)
            J.relay.released.clear()
    check("Error" in seen, f"no error shown:\n{seen}")
    check("Not refreshed: these balances are from the last successful read." in seen, f"no stale line:\n{seen}")
    time.sleep(2)
    J.tty.type("3")
    screen = J.tty.main()
    check("Not refreshed" not in screen, f"stale line still shown:\n{screen}")
    J.txs("stale-refresh", 0)


def backup():
    J.tty.type("4")
    menu = J.tty.expect(r"  > ")
    entry = re.search(r"^  (\d+)  Back up your keys$", menu, re.M)
    check(entry is not None, f"no backup entry:\n{menu}")
    J.tty.type(entry.group(1))
    seen = J.tty.expect(r"Press Enter to continue\n  > ")
    folder = os.path.join(J.home, ".basalt")
    shown = [p.replace("~", J.home, 1) for p in re.findall(r"(~?/\S+)", seen)]
    for path in (os.path.join(folder, "wallets", "wallet-1.pem"), os.path.join(folder, "fees.json")):
        check(path in shown and os.path.exists(path), f"{path} not shown:\n{seen}")
    check(any(p.rstrip("/") == folder for p in shown), f"the key folder is not shown:\n{seen}")
    check(re.search(r"^  o +Open the folder with both files$", seen, re.M), f"no key o to open the folder:\n{seen}")
    J.tty.type("o")
    seen = J.tty.expect(r"Esc back\n  > ")
    check("Could not open the folder" not in seen, f"the folder was not opened:\n{seen}")
    J.tty.esc()
    J.tty.main()
    deadline = time.time() + 10
    while not os.path.exists(J.opened) and time.time() < deadline:
        time.sleep(0.1)
    recorded = open(J.opened).read().split() if os.path.exists(J.opened) else []
    check(recorded and recorded[-1].rstrip("/") == folder, f"opened {recorded}, expected {folder}")


def restore():
    start_mark()
    J.tty.type("3")
    before = J.tty.main()
    folder = os.path.join(J.home, ".basalt")
    saved = os.path.join(WORK, "my backup")
    whole = os.path.join(WORK, "basalt-folder")
    for path in (saved, whole):
        shutil.rmtree(path, ignore_errors=True)
    shutil.copytree(folder, whole)
    os.makedirs(saved)
    shutil.copy(os.path.join(folder, "wallets", "wallet-1.pem"), os.path.join(saved, "key.pem"))
    shutil.copy(os.path.join(folder, "fees.json"), os.path.join(saved, "fees.json"))
    try:
        J.tty.type("q")
        check(J.tty.finish() == 0, "q did not close the session")
        shutil.rmtree(folder)
        tty = J.open("restore-from-backup")
        tty.expect(r"  q      Quit\n\n  ↑↓ choose · Enter select\n  > ")
        tty.type("2")
        tty.expect(r"Folder or key file > ")
        tty.type(saved.replace(" ", "\\ "))
        seen = tty.expect(r"Press Enter to continue\n  > ")
        check(re.search(r"Wallet key +~/\.basalt/wallets/wallet-1\.pem +imported", seen), f"wallet key not imported:\n{seen}")
        check(re.search(r"Fee key +~/\.basalt/fees\.json +imported", seen), f"fee key not imported:\n{seen}")
        check(f"Wallet address {J.wallet}" in seen and f"Fee address {J.fee}" in seen, f"addresses differ:\n{seen}")
        tty.type("")
        after = tty.main()
        for label, nth in (("Wallet", 0), ("Fee key", 0), ("SOL", 0), ("SOL", 1)):
            check(screen_value(after, label, nth) == screen_value(before, label, nth),
                  f"{label} {nth} differs after the import:\n{after}")
        check(os.path.exists(os.path.join(saved, "key.pem")), "the backup copy was changed")
    finally:
        if not os.path.exists(os.path.join(folder, "wallets", "wallet-1.pem")):
            shutil.rmtree(folder, ignore_errors=True)
            shutil.copytree(whole, folder)
        for path in (saved, whole):
            shutil.rmtree(path, ignore_errors=True)
    J.txs("restore-from-backup", 0)


def quit_and_end():
    start_mark()
    J.tty.type("q")
    code = J.tty.finish()
    check(code == 0, f"q exited {code}")
    tty = J.open("quit-and-end-of-input")
    tty.main()
    tty.type("1")
    tty.expect(r"Asset +> ")
    code = tty.close()
    check(code is not None, "the session did not stop after the terminal closed")
    J.tty = None
    J.txs("quit-and-end-of-input", 0)


def no_terminal():
    home = os.path.join(WORK, "home15")
    os.makedirs(home)
    env = dict(J.env, HOME=home)
    log = os.path.join(WORK, "no-terminal.raw")
    with open(log, "w") as out:
        code = subprocess.run([BASALT, *NET_ARGS], stdin=subprocess.DEVNULL, stdout=out, stderr=out, env=env,
                              timeout=60).returncode
    text = open(log).read()
    check(code == 0, f"exited {code}")
    check(re.search(rf"Run {re.escape(HINT)} new to create your wallet\.", text), f"no hint:\n{text}")
    check(os.listdir(home) == [], f"created {os.listdir(home)}")


def final():
    """Balances and absent accounts at finalized, and every signature finalized without error."""
    for step, address, expected, kind in J.finals:
        for _ in range(90):
            if kind == "absent":
                got = exists(address, "finalized")
                good = not got
            elif kind == "token":
                got = token_units(address, "finalized")
                good = got == expected
            else:
                got = lamports(address, "finalized")
                good = got == expected
            if good:
                break
            time.sleep(1)
        check(good, f"{step}: {address} at finalized is {got}, expected {expected if kind != 'absent' else 'absent'}")
    sigs = [s for v in J.sigs.values() for s in v]
    early = set()
    for name in os.listdir(WORK):
        if name.endswith(".raw"):
            with open(os.path.join(WORK, name), errors="replace") as raw:
                for line in re.findall(r"arlier attempts? paid a fee: ([1-9A-HJ-NP-Za-km-z ]+)", raw.read()):
                    early.update(line.split())
    if early:
        print(f"steps that ran too early and were sent again: {' '.join(sorted(early))}")
    for _ in range(90):
        statuses = call("getSignatureStatuses", [sigs, {"searchTransactionHistory": True}])["value"] if sigs else []
        check(all(s is None or s["err"] is None or sig in early for sig, s in zip(sigs, statuses)),
              "a listed transaction failed")
        if all(s and s["confirmationStatus"] == "finalized" for s in statuses):
            print(f"{len(sigs)} listed signatures finalized without error")
            return
        time.sleep(1)
    raise Failed("not all listed signatures are finalized")


def stress_refresh():
    """Refresh 15 times back to back: when the endpoint starts refusing and what the screen shows."""
    lines = []
    for i in range(1, 16):
        start = time.time()
        J.tty.type("3")
        seen = J.tty.main()
        error = re.search(r"^.*(Error|Not refreshed).*$", seen, re.M)
        lines.append(f"stress refresh {i:>2} {time.time() - start:5.1f} s {error.group(0).strip() if error else 'ok'}")
    with open(os.path.join(WORK, "stress.txt"), "w") as out:
        out.write("\n".join(lines) + "\n")
    print("\n".join(lines))


def close_rest():
    """The wallet's emptied token accounts close from the command line, their rent back to the wallet."""
    for mint in (J.t22, J.t22f, J.nft):
        run(BASALT, *NET_ARGS, "close-token", mint, "--yes", env=J.env)
    for mint, program in ((J.t22, TOKEN_2022), (J.t22f, TOKEN_2022), (J.nft, None)):
        check(not exists(associated(mint, J.wallet, program)), f"wallet token account of {mint} still open")


def send_back():
    """The last scenario: everything the wallet can spend goes back to the funder by an ordinary send."""
    J.tty.type("3")
    J.tty.main()
    seen = open_send()
    most = re.search(r"up to ([0-9.]+)", seen).group(1)
    J.tty.type(most)
    J.tty.expect(r"To +> ")
    J.tty.type(J.funder)
    J.tty.expect(r"Send now\? \[y/N\] ")
    J.tty.type("y")
    J.tty.expect(r"Confirmed [1-9A-HJ-NP-Za-km-z]{64,88}")
    J.tty.expect(r"Press Enter to continue")
    J.tty.type("")
    J.tty.main()
    info = call("getAccountInfo", [J.wallet, {"commitment": "confirmed", "encoding": "base64"}])["value"]
    size = len(__import__("base64").b64decode(info["data"][0])) if info else 0
    J.keep = call("getMinimumBalanceForRentExemption", [size or 81])
    check(lamports(J.wallet) == J.keep, f"wallet kept {lamports(J.wallet)}, expected its rent {J.keep}")
    J.tty.type("q")
    J.tty.finish()
    J.tty = None


def cleanup():
    """Recipients' token accounts and the Token-2022 mints closed, the fee key emptied, all to the funder."""
    for name, dest in J.dests:
        owner = os.path.join(WORK, f"{name}.json")
        if name == "send-token-2022-fee":
            spl("withdraw-withheld-tokens", dest, dest, "--withdraw-withheld-authority", PAYER)
        spl("burn", dest, "ALL", "--owner", owner)
        closed(dest, "close", "--address", dest, "--owner", owner, "--recipient", J.funder)
    for mint in (J.t22, J.t22f):
        closed(mint, "close-mint", mint, "--close-authority", PAYER, "--recipient", J.funder)
    if lamports(J.p1):
        sol("transfer", "--from", os.path.join(WORK, "p1.json"), J.funder, "ALL", "--allow-unfunded-recipient")
    if lamports(J.r1):
        sol("transfer", "--from", os.path.join(WORK, "r1.json"), J.funder, "ALL", "--allow-unfunded-recipient")
    sol("transfer", "--keypair", os.path.join(J.home, ".basalt", "fees.json"), J.funder, "ALL",
        "--allow-unfunded-recipient")
    for account in [d for _, d in J.dests] + [J.t22, J.t22f, J.fee, J.r1, J.p1]:
        check(not exists(account), f"{account} still open after the cleanup")
    end = lamports(J.funder)
    funder_sigs = sorted(history(J.funder) - J.funder_before)
    with open(os.path.join(WORK, "signatures.txt"), "w") as out:
        for step, sigs in J.sigs.items():
            out.writelines(f"{step} {sig}\n" for sig in sigs)
        out.writelines(f"funder {sig}\n" for sig in funder_sigs)
    print(f"\nwallet {J.wallet} keeps {J.keep} lamports (its account rent); funder {J.funder}: {J.funder_start} "
          f"before, {end} after, {J.funder_start - end} lamports not back")
    print(f"addresses: wallet {J.wallet} fee key {J.fee} mints {J.spl} {J.t22} {J.t22f} {J.nft} recipients {J.r1} "
          + " ".join(d for _, d in J.dests))
    print(f"signatures: {os.path.join(WORK, 'signatures.txt')}")


J.step("first-start", first_start)
J.step("fund-and-refresh", fund_and_refresh)
J.step("receive", receive)
J.step("send-sol", send_sol)
J.step("send-declined", declined)
J.step("send-bad-input", bad_input)
J.step("fee-top-up", fee_top_up)
J.step("plan-from-screen", plan_from_screen)
J.step("send-spl", lambda: tokens_setup() or send_token("send-spl", J.spl, 6, "100", "100"))
J.step("send-token-2022", lambda: send_token("send-token-2022", J.t22, 2, "20", HELD22, TOKEN_2022))
J.step("send-token-2022-fee",
       lambda: send_token("send-token-2022-fee", J.t22f, 2, "10", HELDF, TOKEN_2022, 100))
J.step("send-nft-like", lambda: send_token("send-nft-like", J.nft, 0, None, "1"))
J.step("close-token", close_token)
J.step("stopped-send-and-return", stopped_and_return)
J.step("keys-changed", keys_changed)
J.step("stale-refresh", stale_refresh)
J.step("backup", backup)
J.step("restore-from-backup", restore)
J.step("quit-and-end-of-input", quit_and_end)
J.step("no-terminal", no_terminal, False)
J.step("finalized", final, False)
if NETWORK != "local":
    if NETWORK == "devnet":
        J.step("stress-refresh", stress_refresh)
    J.step("close-rest", close_rest, False)
    J.step("send-back", send_back)
    J.current = "-"
    J.sigs["send-back-finalized"] = []
    check(not J.failures, "a step failed: no cleanup")
    cleanup()
if J.tty:
    J.tty.close(5)
J.report()
if NETWORK != "local":
    print()
    journey_net.report(os.path.join(WORK, "relay.jsonl"))
sys.exit(1 if J.failures else 0)
