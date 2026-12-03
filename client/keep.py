#!/usr/bin/env python3
"""Generate alpha test keys and sign Quantu Keep withdrawal intents offline."""

import argparse
import hashlib
import json
import os
import re
import stat
import struct
import subprocess


SCHEME = "SLH-DSA-SHA2-128s"
PQS_ID = bytes([0x50]) * 32
SIGNATURE_BYTES = 7856
HOMEBREW_OPENSSL = "/opt/homebrew/opt/openssl@3/bin/openssl"
# DER SubjectPublicKeyInfo header for id-slh-dsa-sha2-128s and a 32-byte key.
PUBLIC_KEY_HEADER = bytes.fromhex("3030300b0609608648016503040314032100")


def openssl(*args, data=b"", pass_fds=()):
    executable = os.environ.get("PQS_OPENSSL") or (
        HOMEBREW_OPENSSL if os.path.isfile(HOMEBREW_OPENSSL) else "openssl"
    )
    result = subprocess.run(
        [executable, *args], input=data, stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL, pass_fds=pass_fds,
    )
    if result.returncode:
        raise ValueError(f"OpenSSL {args[0]} failed (requires {SCHEME})")
    return result.stdout


def public_key(pem):
    der = openssl("pkey", "-passin", "pass:", "-pubout", "-outform", "DER", data=pem)
    if len(der) != len(PUBLIC_KEY_HEADER) + 32 or not der.startswith(PUBLIC_KEY_HEADER):
        raise ValueError(f"expected a {SCHEME} key")
    key = der[len(PUBLIC_KEY_HEADER):]
    if not any(key):
        raise ValueError("public key must be nonzero")
    return key


def keygen(path):
    pem = openssl("genpkey", "-algorithm", SCHEME)
    key = public_key(pem)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as file:
        os.fchmod(file.fileno(), 0o600)
        file.write(pem)
    return {"public_key": key.hex()}


def hex32(value):
    if not re.fullmatch(r"[0-9a-fA-F]{64}", value):
        raise argparse.ArgumentTypeError("expected exactly 64 hex digits")
    return bytes.fromhex(value)


def uint64(value):
    if not re.fullmatch(r"[0-9]+", value):
        raise argparse.ArgumentTypeError("expected an unsigned 64-bit decimal integer")
    digits = value.lstrip("0") or "0"
    if len(digits) > 20 or int(digits) >= 1 << 64:
        raise argparse.ArgumentTypeError("value exceeds unsigned 64-bit range")
    return int(digits)


def sign(args):
    if not any(args.domain) or not args.amount or not args.expiry_slot:
        raise ValueError("domain, amount and expiry slot must be nonzero")
    fd = os.open(args.key, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as file:
        if not stat.S_ISREG(os.fstat(file.fileno()).st_mode):
            raise ValueError("key must be a regular file")
        pem = file.read()
    key = public_key(pem)
    digest = hashlib.sha256(
        b"QuantuKeep/withdraw/1" + args.domain + args.program + args.vault
        + key + args.recipient + PQS_ID
        + struct.pack("<QQQ", args.amount, args.nonce, args.expiry_slot)
    ).digest()

    # Reuse the same PEM bytes for signing. The digest travels over a separate pipe.
    read_fd, write_fd = os.pipe()
    try:
        with os.fdopen(write_fd, "wb") as message:
            message.write(digest)
        signature = openssl(
            "pkeyutl", "-sign", "-rawin", "-inkey", "/dev/stdin", "-passin", "pass:",
            "-in", f"/dev/fd/{read_fd}", data=pem, pass_fds=(read_fd,),
        )
    finally:
        os.close(read_fd)
    if len(signature) != SIGNATURE_BYTES:
        raise ValueError(f"expected a {SIGNATURE_BYTES}-byte signature")
    return {"public_key": key.hex(), "digest": digest.hex(), "signature": signature.hex()}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("keygen", allow_abbrev=False).add_argument("key", metavar="KEY.pem")
    signing = commands.add_parser("sign", allow_abbrev=False)
    signing.add_argument("key", metavar="KEY.pem")
    for field in ("domain", "program", "vault", "recipient"):
        signing.add_argument(f"--{field}", required=True, type=hex32)
    for field in ("amount", "nonce", "expiry-slot"):
        signing.add_argument(f"--{field}", required=True, type=uint64)
    args = parser.parse_args()
    try:
        result = keygen(args.key) if args.command == "keygen" else sign(args)
    except OSError as error:
        parser.error(error.strerror)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
