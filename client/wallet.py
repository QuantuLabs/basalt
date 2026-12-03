#!/usr/bin/env python3
"""Create a Basalt address and authorize SOL withdrawals."""

import argparse
import hashlib
import json
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile


SCHEME = "SLH-DSA-SHA2-128s"
PQS_ID = bytes([0x50]) * 32
SIGNATURE_BYTES = 7856
HOMEBREW_OPENSSL = "/opt/homebrew/opt/openssl@3/bin/openssl"
# DER SubjectPublicKeyInfo header for id-slh-dsa-sha2-128s and a 32-byte key.
PUBLIC_KEY_HEADER = bytes.fromhex("3030300b0609608648016503040314032100")
VAULT_SEED = b"quantu-keep-v1"
DEMO_DOMAIN = bytes([0x42]) * 32
DEMO_PROGRAM = bytes([0x60]) * 32
SOLDERS_REQUIRED = "requires solders==0.29.0 (see client/requirements.txt)"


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


def read_key(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as file:
        if not stat.S_ISREG(os.fstat(file.fileno()).st_mode):
            raise ValueError("key must be a regular file")
        return file.read()


def create_key(path, render):
    if not os.path.basename(path):
        raise ValueError("expected a key filename")
    if os.path.lexists(path):
        raise ValueError("key path already exists")
    pem = openssl("genpkey", "-algorithm", SCHEME)
    result = render(public_key(pem))
    with tempfile.NamedTemporaryFile(dir=os.path.dirname(path) or ".") as file:
        os.fchmod(file.fileno(), 0o600)
        file.write(pem)
        file.flush()
        os.fsync(file.fileno())
        # Publish the synced file exclusively, including when path is a symlink.
        os.link(file.name, path, follow_symlinks=False)
    return result


def keygen(path):
    return create_key(path, lambda key: {"public_key": key.hex()})


def solana_pubkey():
    try:
        from solders.pubkey import Pubkey
    except ImportError as error:
        raise ValueError(SOLDERS_REQUIRED) from error
    return Pubkey


def vault_address(key, domain=DEMO_DOMAIN, program=DEMO_PROGRAM):
    pubkey = solana_pubkey()
    address, _ = pubkey.find_program_address([VAULT_SEED, domain, key], pubkey.from_bytes(program))
    return address


def hex32(value):
    if not re.fullmatch(r"[0-9a-fA-F]{64}", value):
        raise argparse.ArgumentTypeError("expected exactly 64 hex digits")
    return bytes.fromhex(value)


def recipient_address(value):
    if re.fullmatch(r"[a-fA-F0-9]{64}", value):
        return bytes.fromhex(value)
    try:
        return bytes(solana_pubkey().from_string(value))
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from error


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
        raise argparse.ArgumentTypeError("expected RECIPIENT:LAMPORTS")
    amount = uint64(amount)
    if not amount:
        raise argparse.ArgumentTypeError("payment amount must be positive")
    return recipient_address(recipient), amount


def payment_plan(args, key):
    payments = args.pay or []
    if args.nonce + 1 + len(payments) >= 1 << 64:
        raise ValueError("nonce exhausted before the plan could finish")
    scope = args.domain + args.program + args.vault + key + getattr(args, "verifier", PQS_ID)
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


def withdrawal_digest(domain, program, vault, key, recipient, amount, nonce, expiry, verifier=PQS_ID):
    fields = struct.pack("<QQQ", amount, nonce, expiry)
    return hashlib.sha256(
        b"QuantuKeep/withdraw/1" + domain + program + vault + key + recipient + verifier + fields
    ).digest()


def sign(args):
    if not any(args.domain) or not args.expiry_slot:
        raise ValueError("domain and expiry slot must be nonzero")
    pem = read_key(args.key)
    key = public_key(pem)
    vault = bytes(vault_address(key, args.domain, args.program))
    if args.vault is not None and args.vault != vault:
        raise ValueError("vault does not match the key, domain, and program")
    args.vault = vault
    extra = {}
    if args.command == "plan":
        digest, extra = payment_plan(args, key)
    else:
        if not args.amount:
            raise ValueError("amount must be nonzero")
        digest = withdrawal_digest(args.domain, args.program, vault, key, args.recipient,
                                   args.amount, args.nonce, args.expiry_slot, getattr(args, "verifier", PQS_ID))
    return {"public_key": key.hex(), "digest": digest.hex(), "signature": sign_digest(pem, digest).hex(), **extra}


def sign_digest(pem, digest):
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
    return signature


def send_funds(args, *, _profile=None, _transport=None):
    from localnet import send
    from network import LOCAL

    profile = _profile or getattr(args, "profile", LOCAL)

    pem = read_key(args.key)
    key = public_key(pem)
    vault = bytes(vault_address(key, profile.domain, profile.wallet))

    def authorize(nonce, expiry):
        digest = withdrawal_digest(profile.domain, profile.wallet, vault, key, args.recipient,
                                   args.amount, nonce, expiry, profile.verifier)
        return sign_digest(pem, digest)

    return send(vault, key, args.recipient, args.amount, authorize,
                _profile=profile, _transport=_transport)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--devnet", action="store_true", help="use pinned public devnet (TEST SOL only)")
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("keygen", "new", "address"):
        commands.add_parser(name, allow_abbrev=False).add_argument("key", metavar="KEY.pem")
    send = commands.add_parser("send", help="send test SOL from the vault", allow_abbrev=False)
    send.add_argument("key", metavar="KEY.pem")
    send.add_argument("recipient", type=recipient_address, metavar="RECIPIENT")
    send.add_argument("amount", type=uint64, metavar="LAMPORTS")
    reclaim = commands.add_parser("reclaim-staging", help="refund an interrupted upload to its sponsor", allow_abbrev=False)
    reclaim.add_argument("vault", type=recipient_address, metavar="VAULT")
    reclaim.add_argument("nonce", type=uint64, metavar="NONCE")
    single = commands.add_parser("sign", allow_abbrev=False)
    plan = commands.add_parser("plan", allow_abbrev=False)
    for command in (single, plan):
        command.add_argument("key", metavar="KEY.pem")
        command.add_argument("--domain", default=None, type=hex32, help="defaults to the selected network domain")
        command.add_argument("--program", default=None, type=hex32, help="defaults to the selected wallet program")
        command.add_argument("--vault", type=hex32, help="defaults to the PDA derived from the key and context")
        for field in ("nonce", "expiry-slot"):
            command.add_argument(f"--{field}", required=True, type=uint64)
    single.add_argument("--recipient", required=True, type=recipient_address, help="Solana base58 address or 64 hex digits")
    single.add_argument("--amount", required=True, type=uint64)
    choice = plan.add_mutually_exclusive_group(required=True)
    choice.add_argument("--pay", action="append", type=payment, metavar="RECIPIENT:LAMPORTS",
                        help="append a payment in execution order (base58 or hex recipient)")
    choice.add_argument("--cancel", action="store_true", help="sign revocation of the active plan")
    args = parser.parse_args()
    try:
        # Import profiles lazily so the original keygen CLI remains dependency-free.
        if args.devnet:
            from network import DEVNET
            args.profile = DEVNET
            for field, expected in (("domain", DEVNET.domain), ("program", DEVNET.wallet)):
                value = getattr(args, field, None)
                if value is not None and value != expected:
                    raise ValueError(f"--devnet conflicts with --{field}")
            args.domain, args.program, args.verifier = DEVNET.domain, DEVNET.wallet, DEVNET.verifier
            print("Solana devnet — TEST SOL only", file=sys.stderr)
        else:
            args.domain = getattr(args, "domain", None) or DEMO_DOMAIN
            args.program = getattr(args, "program", None) or DEMO_PROGRAM
            args.verifier = PQS_ID
            if args.command not in ("new", "address", "keygen"):
                print("Local alpha fixture (fictitious SOL only)", file=sys.stderr)
        if args.command in ("new", "address"):
            if args.command == "new":
                result = create_key(args.key, lambda key: vault_address(key, args.domain, args.program))
            else:
                result = vault_address(public_key(read_key(args.key)), args.domain, args.program)
            if not args.devnet:
                print("Local alpha fixture (fictitious SOL only)", file=sys.stderr)
            print(result)
            return
        if args.command == "send":
            result = send_funds(args)
        elif args.command == "reclaim-staging":
            from localnet import reclaim
            result = reclaim(args.vault, args.nonce, **({"_profile": args.profile} if args.devnet else {}))
        elif args.command == "keygen":
            result = keygen(args.key)
        else:
            result = sign(args)
    except OSError as error:
        parser.error(error.strerror)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
