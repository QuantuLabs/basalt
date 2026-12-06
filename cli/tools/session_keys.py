#!/usr/bin/env python3
"""The interactive wallet on a pseudo-terminal, answered key by key, against the stub serving a recorded wallet.

Run: python3 cli/tools/session_keys.py BASALT_BINARY
Reads with the arrows, Enter and Esc; after Ctrl-C at a menu, the terminal settings are the ones before the start.
"""
import fcntl
import json
import os
import re
import select
import struct
import subprocess
import sys
import termios
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stub import ROOT, Stub, prepare  # noqa: E402

BASALT = os.path.abspath(sys.argv[1])
FIXTURE = os.path.join(ROOT, "cli", "fixtures", "session_back_steps.json")
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]|\x1b[78]|\r")
DOWN, UP, ESC = "\x1b[B", "\x1b[A", "\x1b"
MAIN_HINT = "  ↑↓ choose · Enter select\n"
MENU_HINT = "  ↑↓ choose · Enter select · Esc back\n"


def main():
    with open(FIXTURE) as file:
        fixture = json.load(file)
    replies = {}
    for one in fixture["exchanges"]:
        replies.setdefault(json.dumps([one["method"], one["params"]]), one)

    def respond(method, params):
        one = replies.get(json.dumps([method, params]))
        if one is None or one["status"] != 200:
            return 500, None
        return 200, {key: one[key] for key in ("result", "error") if key in one}

    work = os.path.join(ROOT, "..", "state", "session_keys", "work")
    fixture["stdin"] = None
    env = prepare(work, fixture)
    stub = Stub(respond)
    env.update(PQS_LOCAL_PORT=str(stub.port), TERM="xterm-256color")
    master, slave = os.openpty()
    fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 80, 0, 0))
    before = termios.tcgetattr(master)
    proc = subprocess.Popen([BASALT, *fixture["argv"]], stdin=slave, stdout=slave, stderr=slave, env=env,
                            cwd=work, start_new_session=True, close_fds=True,
                            preexec_fn=lambda: fcntl.ioctl(0, termios.TIOCSCTTY, 0))
    raw = [b""]
    at = [0]

    def expect(pattern, wait=30):
        deadline = time.time() + wait
        while True:
            text = ANSI.sub("", raw[0].decode("utf-8", "replace"))
            found = re.search(pattern, text[at[0]:])
            if found:
                seen = text[at[0]:at[0] + found.end()]
                at[0] += found.end()
                return seen
            if time.time() > deadline or proc.poll() is not None:
                raise SystemExit(f"FAILED waiting for {pattern!r}; the screen shows:\n{text[at[0]:][-800:]}")
            if select.select([master], [], [], 0.2)[0]:
                try:
                    raw[0] += os.read(master, 65536)
                except OSError:
                    pass

    def keys(*parts):
        for part in parts:
            os.write(master, part.encode())
            time.sleep(0.25)

    def check(ok, text):
        print(("ok      " if ok else "FAILED  ") + text)
        if not ok:
            raise SystemExit(1)

    main_screen = r"  q  Quit\n\n" + re.escape(MAIN_HINT) + "  > "
    more = r"  More\n\n(?:.|\n)*?" + re.escape(MENU_HINT) + "  > "
    try:
        expect(main_screen)
        waiting = termios.tcgetattr(master)
        check(not waiting[3] & termios.ICANON and not waiting[3] & termios.ECHO and waiting[3] & termios.ISIG,
              "main screen waits in per-key mode with signals kept")
        keys(DOWN, DOWN, DOWN, UP, DOWN, "\r")
        check("Refill the fee key" in expect(more), "Down Down Down Up Down Enter on the main screen: More")
        keys(ESC)
        expect(main_screen)
        check(True, "Esc at More: the main screen")
        keys(ESC, "\r")
        seen = expect(r"  Send\n\n(?:.|\n)*?" + re.escape(MENU_HINT) + r"  Asset    > ")
        check("More" not in seen, "Esc on the main screen does nothing; Enter chooses the first row: Send")
        keys(ESC)
        expect(main_screen)
        check(True, "Esc at the Send list: the main screen")
        keys("4\r")
        expect(more)
        check(True, "typed 4 and Enter: More")
        keys("1\r")
        expect(r"Refill the fee key from the wallet\n\n  Esc to go back\n  Amount   \(up to [0-9.]+\) > ")
        check(True, "typed 1 and Enter: a question without rows says Esc to go back")
        keys("0.5", "\x7f\x7f\x7f")
        keys(ESC)
        expect(more)
        check(True, "typed then erased, Esc: More again")
        keys(ESC)
        expect(main_screen)
        keys("2\r")
        expect(r"Press Enter to continue")
        keys(ESC)
        expect(main_screen)
        check(True, "Receive, then Esc at its pause: the main screen")
        keys("1", DOWN, "\r")
        seen = expect(r"  Send\n\n(?:.|\n)*?" + re.escape(MENU_HINT) + r"  Asset    > ")
        check(True, "typed 1, Down, Enter on the main screen: Send")
        keys(ESC)
        expect(main_screen)
        keys("4\r")
        shown = expect(more)
        plans = re.search(r"(\d+)\s+Payment plans", shown).group(1)
        to = "So11111111111111111111111111111111111111112"
        keys(plans + "\r")
        expect(r"Payment plans\n(?:.|\n)*?  > ")
        keys("1\r")
        expect(r"Pay 1 to  > ")
        keys(to + "\r")
        expect(r"Amount    > ")
        keys("0.001\r")
        expect(r"Pay 2 to  \(Enter to finish\) > ")
        keys(ESC)
        check(to in expect(r"Payment 1: [1-9A-HJ-NP-Za-km-z]+\n  Amount    > "),
              "Esc at Pay 2 to: the amount of payment 1 again, its address shown")
        keys("0.002\r")
        expect(r"Pay 2 to  \(Enter to finish\) > ")
        keys("\r")
        check("Amount" not in expect(r"Press Enter to continue"), "Enter at Pay 2 to: the list is finished")
        keys("\r")
        expect(main_screen)
        keys("5\r")
        seen = expect(r"  Wallets\n(?:.|\n)*?" + re.escape(MENU_HINT) + "  > ")
        check("n  Create a new wallet" in seen and "i  Import a wallet key from a backup" in seen,
              "typed 5 on the main screen: Wallets with its create and import entries")
        keys(ESC)
        expect(main_screen)
        check(True, "Esc at Wallets: the main screen")
        keys("4\r")
        expect(more)
        keys(DOWN, "\x03")
        code = proc.wait(15)
        check(code == -2, f"Ctrl-C at More ends the program by its signal (exit {code})")
        check(termios.tcgetattr(master) == before, "terminal settings after Ctrl-C are the ones before the start")
    finally:
        if proc.poll() is None:
            proc.kill()
        stub.close()
    print("session_keys: all checks passed")


if __name__ == "__main__":
    main()
