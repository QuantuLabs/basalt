#!/usr/bin/env python3
"""Build a no-header TSV and check it against OpenSSL and the C host verifier."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile
from host_test import load_verify, verify_case

ROOT = Path(__file__).resolve().parents[1]
ALGORITHM = "SLH-DSA-SHA2-128s"
PREFIX = bytes.fromhex("3030300b0609608648016503040314032100")
ACVP_COMMIT = "203f667c26e10a1be89dfe8da7a54498fde2d848"
ACVP_HASHES = {
    "prompt": "6465232621dbfeeb1badbc45d9e89b5f01bc825dcd2642706b0df77d5500f258",
    "expectedResults": "824dffe920c4e20c8270f89ff8601d2bd8654fc8ca0f0f1ffccad609c0c54092",
}


def acvp_cases(directory):
    documents = {}
    for name, digest in ACVP_HASHES.items():
        raw = (directory / f"{name}.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"{name}.json failed pinned SHA-256 for {ACVP_COMMIT}")
        documents[name] = json.loads(raw)
    prompt, expected = (documents[name] for name in ACVP_HASHES)
    expected_by_id = {}
    for group in expected["testGroups"]:
        for test in group["tests"]:
            key = group["tgId"], test["tcId"]
            verdict = test["testPassed"]
            if key in expected_by_id or type(verdict) is not bool:
                raise ValueError(f"Invalid ACVP expected result for {key}")
            expected_by_id[key] = verdict

    for group in prompt["testGroups"]:
        if (group.get("parameterSet"), group.get("signatureInterface"), group.get("preHash")) != (
            ALGORITHM, "external", "pure"
        ):
            continue
        for test in group["tests"]:
            pk, msg, sig, context = (
                bytes.fromhex(test[field]) for field in ("pk", "message", "signature", "context")
            )
            gid, tid = group["tgId"], test["tcId"]
            verdict = expected_by_id[gid, tid]
            if len(pk) == 32 and len(msg) <= 256 and len(context) <= 255:
                if verdict and len(sig) != 7856:
                    raise ValueError(f"ACVP valid case {gid}/{tid} has wrong signature size")
                yield f"acvp-{ACVP_COMMIT[:8]}-g{gid}-t{tid}", verdict, pk, context, msg, sig


def write_corpus(output, cases):
    labels = [case[0] for case in cases]
    if not cases or len(set(labels)) != len(labels):
        raise ValueError("Empty corpus or duplicate labels")
    # Publish a complete file exclusively. A concurrent reader keeps its cohort.
    with tempfile.NamedTemporaryFile(mode="w", encoding="ascii", dir=output.parent) as staged:
        for label, valid, pk, context, msg, sig in cases:
            expect = "valid" if valid else "invalid"
            staged.write(f"{label}\t{expect}\t{pk.hex()}\t{context.hex()}\t{msg.hex()}\t{sig.hex()}\n")
        staged.flush()
        os.link(staged.name, output)


def build(args, target, *sources, flags=()):
    prefix = args.openssl_prefix
    subprocess.run([
        "cc", "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
        *flags, "-I", str(prefix / "include"), *map(str, sources),
        "-L", str(prefix / "lib"), "-lcrypto", "-o", str(target),
    ], check=True)


def openssl_cases(args, temp, official):
    message_file, sig_file, pub_file = (temp / name for name in ("msg", "sig", "pub.der"))
    empty = temp / "empty"
    build(args, empty, ROOT / "tests/conformance_empty.c")
    checked = Counter()

    def cli(*command, data=None):
        return subprocess.run([args.openssl, *command], input=data, capture_output=True, check=True).stdout

    def key(algorithm):
        private = cli("genpkey", "-algorithm", algorithm)
        der = cli("pkey", "-pubout", "-outform", "DER", data=private)
        return private, der

    def context_options(context):
        return ("-pkeyopt", "context-string:" + context.decode("ascii")) if context else ()

    def sign(private, message, context=b""):
        if not message:
            if context:
                raise ValueError("Empty EVP helper supports pure empty context")
            return subprocess.run([empty], input=private, capture_output=True, check=True).stdout
        message_file.write_bytes(message)
        return cli("pkeyutl", "-sign", "-rawin", "-inkey", "/dev/stdin",
                   "-in", str(message_file), *context_options(context), data=private)

    def verify(case, der=None):
        label, valid, pk, context, message, signature = case
        pub_file.write_bytes(PREFIX + pk if der is None else der)
        sig_file.write_bytes(signature)
        if message:
            message_file.write_bytes(message)
            command = [args.openssl, "pkeyutl", "-verify", "-rawin", "-pubin",
                       "-keyform", "DER", "-inkey", pub_file, "-in", message_file,
                       "-sigfile", sig_file, *context_options(context)]
        else:
            if context or len(signature) > 7856:
                raise ValueError(f"{label}: outside empty EVP helper scope")
            command = [empty, pub_file, sig_file]
        result = subprocess.run(command, capture_output=True)
        if result.returncode != (0 if valid else 1) or (
            not valid and message and b"Signature Verification Failure" not in result.stdout
        ):
            raise RuntimeError(f"{label}: expected {valid}, OpenSSL exit {result.returncode}: "
                               f"{result.stdout!r} {result.stderr!r}")
        checked["accept" if valid else "reject"] += 1

    for case in official:
        verify(case)

    rng = random.Random(205)
    lengths = (0, 1, 2, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 254, 255, 256)
    cases = []
    if args.contexts:
        private, der = key(ALGORITHM)
        if not der.startswith(PREFIX) or len(der) != len(PREFIX) + 32:
            raise ValueError("Unexpected SHA2-128s public key DER")
        pk = der[len(PREFIX):]
        for label, context, message in (
            ("one", b"x", b"\0"),
            ("wallet", b"Basalt/wallet/2", bytes(range(32))),
            ("max", b"x" * 255, bytes(range(256))),
        ):
            signature = sign(private, message, context)
            cases.extend([
                (f"openssl-ctx-{label}", True, pk, context, message, signature),
                (f"openssl-ctx-{label}-empty", False, pk, b"", message, signature),
                (f"openssl-ctx-{label}-changed", False, pk, b"y" + context[1:], message, signature),
            ])
        for case in cases:
            verify(case)
    if not args.samples:
        print(json.dumps({"openssl_verified": dict(checked)}), flush=True)
        return cases, []

    messages = set()
    signatures = set()
    primary = None
    for i in range(args.samples):
        if i % 32 == 0:
            private, der = key(ALGORITHM)
            if not der.startswith(PREFIX) or len(der) != len(PREFIX) + 32:
                raise ValueError("Unexpected SHA2-128s public key DER")
        pk = der[len(PREFIX):]
        size = lengths[i] if i < len(lengths) else lengths[2 + (i % (len(lengths) - 2))]
        message = b"" if not size else (b"\0" if i == 1 else i.to_bytes(2, "big") + rng.randbytes(size - 2))
        if i == 4:
            message = message[:8] + b"\0" + message[9:]
        signature = sign(private, message)
        if len(signature) != 7856 or signature in signatures or message in messages:
            raise ValueError(f"OpenSSL sample {i}: invalid size or duplicate data")
        messages.add(message)
        signatures.add(signature)
        case = f"openssl-valid-{i:03d}-len{size}", True, pk, b"", message, signature
        verify(case)
        cases.append(case)
        if i == 15:
            primary = case

    # Small sample runs still use a full-length, independently verified mutation source.
    if primary is None:
        message = bytes(range(256))
        signature = sign(private, message)
        primary = "openssl-valid-mutation-base", True, pk, b"", message, signature
        verify(primary)
        cases.append(primary)
    _, _, pk, _, message, signature = primary

    def flip(data, offset):
        return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]

    mutations = [
        ("pk-seed", flip(pk, 0), message, signature),
        ("pk-root", flip(pk, 16), message, signature),
        ("msg-bit", pk, flip(message, 128), signature),
        ("msg-empty", pk, b"", signature),
        ("msg-short", pk, message[:-1], signature),
        ("sig-short", pk, message, signature[:-1]),
        ("sig-long", pk, message, signature + b"\0"),
    ]
    # R (16), FORS (14 × 13 × 16), then seven (WOTS 560 + auth 144) layers.
    for name, offset in [("r", 0), ("fors-secret", 16), ("fors-auth", 32),
                         ("wots", 2928), ("tree-auth", 3488), ("top-auth", 7855)]:
        mutations.append((name, pk, message, flip(signature, offset)))

    context = b"corpus"
    context_msg = b"SLH-DSA context separation"
    context_sig = sign(private, context_msg, context)
    current_pk = der[len(PREFIX):]
    verify(("openssl-context-source", True, current_pk, context, context_msg, context_sig))
    mutations.append(("wrong-context", current_pk, context_msg, context_sig))

    variant_private, variant_der = key("SLH-DSA-SHAKE-128s")
    variant_prefix = bytes.fromhex("3030300b060960864801650304031a032100")
    if len(variant_der) != len(variant_prefix) + 32 or not variant_der.startswith(variant_prefix):
        raise ValueError("Unexpected SHAKE-128s public key DER")
    variant_pk = variant_der[len(variant_prefix):]
    variant_sig = sign(variant_private, context_msg)
    verify(("openssl-variant-source", True, variant_pk, b"", context_msg, variant_sig), der=variant_der)
    mutations.append(("wrong-variant-shake-128s", variant_pk, context_msg, variant_sig))

    for name, bad_pk, bad_msg, bad_sig in mutations:
        case = f"openssl-invalid-{name}", False, bad_pk, b"", bad_msg, bad_sig
        verify(case)
        cases.append(case)
    too_long = bytes(range(256)) + b"\0"
    long_sig = sign(private, too_long)
    verify(("openssl-long-message-source", True, current_pk, b"", too_long, long_sig))
    # OpenSSL accepts this authentic signature; the program caps messages at 256.
    cases.append(("openssl-invalid-msg-257", False, current_pk, b"", too_long, long_sig))
    host_only = [
        ("openssl-host-pk-short", False, pk[:-1], b"", message, signature),
        ("openssl-host-pk-long", False, pk + b"\0", message, signature),
    ]
    print(json.dumps({"openssl_version": cli("version").decode().strip(),
                      "openssl_verified": dict(checked),
                      "distinct_generated_positive_messages": len(messages),
                      "distinct_generated_positive_signatures": len(signatures)}), flush=True)
    return cases, host_only


def verify_host(args, temp, cases):
    library = temp / "qsign-host.so"
    build(args, library, ROOT / "src/qsign.c", ROOT / "src/host_sha.c", flags=("-fPIC", "-shared"))
    verify = load_verify(library)
    totals = Counter()
    mismatches = []
    for label, valid, *inputs in cases:
        got, _ = verify_case(verify, *inputs)
        if got != int(valid):
            mismatches.append({"label": label, "expected": int(valid), "received": got})
        else:
            totals["accept" if valid else "reject"] += 1
    print(json.dumps({"host_verified": dict(totals), "host_mismatches": mismatches}), flush=True)
    if mismatches:
        raise RuntimeError("C host disagrees with corpus")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--acvp-dir", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--samples", type=int, default=128, help="number of empty-context positives")
    parser.add_argument("--contexts", action="store_true", help="include OpenSSL nonempty-context cases")
    parser.add_argument("--openssl", default="/opt/homebrew/opt/openssl@3/bin/openssl")
    parser.add_argument("--openssl-prefix", type=Path, default=Path("/opt/homebrew/opt/openssl@3"))
    args = parser.parse_args()
    if not 0 <= args.samples <= 65536:
        parser.error("--samples must be between 0 and 65536")
    if args.output.exists():
        parser.error("--output already exists")
    cases = list(acvp_cases(args.acvp_dir))
    with tempfile.TemporaryDirectory(dir=args.output.parent) as temp:
        host_only = []
        if args.samples or args.contexts:
            openssl, host_only = openssl_cases(args, Path(temp), cases)
            cases.extend(openssl)
        write_corpus(args.output, cases)
        verify_host(args, Path(temp), cases + host_only)
    print(json.dumps({
        "rows": len(cases),
        "counts": dict(Counter(f"{label.split('-')[0]}_{'valid' if valid else 'invalid'}"
                               for label, valid, *_ in cases)),
        "distinct_signatures": len({case[-1] for case in cases}),
        "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
