#!/usr/bin/env python3
"""Verify and emit one published BoringSSL EVP case as a TSV row."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SOURCE_SHA256 = "f7d5c6d229021ff17089bc87be21a25bedc57006af8cadc7eb392d3295627648"
KEY_NAME = "SLH-DSA-SHA2-128s-Valid"
SPKI_PREFIX = bytes.fromhex("3030300b0609608648016503040314032100")
LABEL = "openssl-ref-boringssl-5aa397a5-hello-world"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--openssl", default="openssl")
    args = parser.parse_args()
    raw = sys.stdin.buffer.read()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise SystemExit("BoringSSL source failed pinned SHA-256")
    source = raw.decode("ascii")
    pk, = re.findall(
        rf"^Key = {KEY_NAME}\nAlgorithm = SLH-DSA-SHA2-128s\nBits = 256\n"
        r"RawPublic = ([0-9a-f]{64})$",
        source, re.MULTILINE,
    )
    # The complete case has no Context, Digest, or Error field.
    (message, signature), = re.findall(
        rf"^VerifyMessage = {KEY_NAME}\nInput = ([0-9a-f]+)\nOutput = ([0-9a-f]+)\n\n",
        source, re.MULTILINE,
    )
    msg, sig = bytes.fromhex(message), bytes.fromhex(signature)
    if msg != b"Hello world" or len(sig) != 7856:
        raise SystemExit("Unexpected BoringSSL message or signature size")

    scratch = Path(__file__).resolve().parents[1] / ".work" / "official-vectors"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        pub, msg_file, sig_file = (Path(directory) / name for name in ("pub.der", "msg", "sig"))
        pub.write_bytes(SPKI_PREFIX + bytes.fromhex(pk))
        msg_file.write_bytes(msg)
        sig_file.write_bytes(sig)
        subprocess.run([
            args.openssl, "pkeyutl", "-verify", "-rawin", "-pubin", "-keyform", "DER",
            "-inkey", pub, "-in", msg_file, "-sigfile", sig_file,
            "-pkeyopt", "message-encoding:1",
        ], check=True, stdout=subprocess.DEVNULL)
    print(LABEL, "valid", pk, "", message, signature, sep="\t")


if __name__ == "__main__":
    main()
