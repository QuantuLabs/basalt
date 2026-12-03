#!/usr/bin/env python3
"""Generate PQS wallet test keys and sign exact SOL withdrawals offline."""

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


def payment(value):
    recipient, separator, amount = value.partition(":")
    if not separator:
        raise argparse.ArgumentTypeError("expected RECIPIENT_HEX:LAMPORTS")
    amount = uint64(amount)
    if not amount:
        raise argparse.ArgumentTypeError("payment amount must be positive")
    return hex32(recipient), amount


def payment_plan(args, key):
    payments = args.pay or []
    if args.nonce + 1 + len(payments) >= 1 << 64:
        raise ValueError("nonce exhausted before the plan could finish")
    scope = args.domain + args.program + args.vault + key + PQS_ID
    deadline = struct.pack("<Q", args.expiry_slot)
    head = bytes(32)
    claims = []
    for index in reversed(range(len(payments))):
        recipient, amount = payments[index]
        if recipient == args.vault:
            raise ValueError("the vault cannot pay itself")
        nonce = args.nonce + 1 + index
        fields = struct.pack("<QQ", amount, nonce)
        claims.append({"recipient": recipient.hex(), "amount": amount, "nonce": nonce,
                       "next": head.hex(), "claim_data": (b"\x03" + fields + head).hex()})
        head = hashlib.sha256(
            b"PQS-Wallet/pay/1" + scope + recipient + fields + deadline + head
        ).digest()
    fields = struct.pack("<QQ", args.nonce, args.expiry_slot) + head
    digest = hashlib.sha256(b"PQS-Wallet/plan/1" + scope + fields).digest()
    return digest, {"head": head.hex(), "authorize_data": (b"\x02" + fields).hex(),
                    "payments": list(reversed(claims))}


def sign(args):
    if not any(args.domain) or not args.expiry_slot:
        raise ValueError("domain and expiry slot must be nonzero")
    fd = os.open(args.key, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as file:
        if not stat.S_ISREG(os.fstat(file.fileno()).st_mode):
            raise ValueError("key must be a regular file")
        pem = file.read()
    key = public_key(pem)
    extra = {}
    if args.command == "plan":
        digest, extra = payment_plan(args, key)
    else:
        if not args.amount:
            raise ValueError("amount must be nonzero")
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
    return {"public_key": key.hex(), "digest": digest.hex(), "signature": signature.hex(), **extra}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("keygen", allow_abbrev=False).add_argument("key", metavar="KEY.pem")
    single = commands.add_parser("sign", allow_abbrev=False)
    plan = commands.add_parser("plan", allow_abbrev=False)
    for command in (single, plan):
        command.add_argument("key", metavar="KEY.pem")
        for field in ("domain", "program", "vault"):
            command.add_argument(f"--{field}", required=True, type=hex32)
        for field in ("nonce", "expiry-slot"):
            command.add_argument(f"--{field}", required=True, type=uint64)
    single.add_argument("--recipient", required=True, type=hex32)
    single.add_argument("--amount", required=True, type=uint64)
    choice = plan.add_mutually_exclusive_group(required=True)
    choice.add_argument("--pay", action="append", type=payment, metavar="RECIPIENT_HEX:LAMPORTS",
                        help="append an exact payment in execution order")
    choice.add_argument("--cancel", action="store_true", help="sign revocation of the active plan")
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
