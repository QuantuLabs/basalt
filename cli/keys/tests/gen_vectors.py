"""Write cli/keys/tests/vectors/*.json from the Python client and OpenSSL.

Run from the work-tree root: PYTHONPATH=client python3 cli/keys/tests/gen_vectors.py
"""

import base64
import hashlib
import json
import os
import random
import tempfile

import localnet
import wallet

OUT = os.path.join(os.path.dirname(__file__), "vectors")
rng = random.Random(205)


def rand(n):
    return bytes(rng.randrange(256) for _ in range(n))


def error(call, *args):
    try:
        call(*args)
    except ValueError as e:
        return str(e)
    raise AssertionError("expected a refusal")


def requests(key):
    domain, program = rand(32), rand(32)
    vault = bytes(wallet.vault_address(key, domain, program))
    scope = domain + program + vault + key
    sponsor = rand(32)
    good = [
        wallet.withdraw_message(scope, sponsor, rand(32), rng.randrange(1, 1 << 64), rng.randrange((1 << 64) - 1),
                                rng.randrange(1, 1 << 64)),
        wallet.plan_message(scope, sponsor, rng.randrange((1 << 64) - 1), 1, rand(32)),
        wallet.execute_message(scope, sponsor, rng.randrange((1 << 64) - 1), (1 << 64) - 1, rand(32),
                               [(rand(32), 1, 1), (rand(32), 0, 0)], rand(5)),
        wallet.withdraw_message(scope, sponsor, rand(32), 1, rng.randrange(1 << 63, (1 << 64) - 1), 2),
    ]
    other = rand(32)
    bad = [
        b"Basalt/other/2" + scope,
        b"Basalt/plan/3" + scope[:100],
        b"Basalt/plan/3" + bytes(32) + scope[32:] + bytes(80),
        b"Basalt/plan/3" + scope[:32] + bytes(32) + scope[64:] + bytes(80),
        b"Basalt/plan/3" + scope[:64] + rand(32) + key + bytes(80),
        b"Basalt/plan/3" + scope[:96] + other + bytes(80),
        wallet.plan_message(scope, sponsor, 1, 2, rand(32)) + b"x",
        wallet.withdraw_message(scope, sponsor, rand(32), 0, 1, 2),
        wallet.withdraw_message(scope, sponsor, vault, 1, 1, 2),
        wallet.withdraw_message(scope, sponsor, program, 1, 1, 2),
        wallet.withdraw_message(scope, sponsor, bytes(32), 1, 1, 2),
        wallet.withdraw_message(scope, sponsor, rand(32), 1, 1, 0),
        wallet.plan_message(scope, sponsor, (1 << 64) - 1, 2, rand(32)),
        wallet.execute_message(scope, sponsor, 1, 2, program, [], b""),
        wallet.execute_message(scope, sponsor, 1, 2, rand(32), [(rand(32), 0, 0)] * 62, b""),
        wallet.execute_message(scope, sponsor, 1, 2, rand(32), [(rand(32), 0, 0)], b"")[:-1],
        b"Basalt/execute/3" + scope + bytes(80),
        b"Basalt/plan/2" + scope + bytes(48),
        wallet.withdraw_message(scope, sponsor, rand(32), 1, 1, 2)[:-1],
        wallet.execute_message(scope, sponsor, 1, 2, rand(32), [(other, 0, 0), (other, 1, 0)], b""),
        wallet.execute_message(scope, sponsor, 1, 2, rand(32), [(other, 1, 0), (other, 1, 0)], b""),
        wallet.execute_message(scope, sponsor, 1, 2, rand(32), [(rand(32), 0, 0)], b"")[:-1] + b"\x04",
        wallet.execute_message(scope, sponsor, 1, 2, rand(32), [(rand(32), 0, 0)] * 61, b""),
        wallet.withdraw_message(scope, bytes(32), rand(32), 1, 1, 2),
        wallet.plan_message(scope, vault, 1, 2, rand(32)),
        wallet.execute_message(scope, program, 1, 2, rand(32), [], b""),
    ]
    return good, bad


def localnet_error(work):
    path = os.path.join(work, "fees.json")
    with open(path, "w") as file:
        file.write("[" + "1," * 2100 + "1]")
    os.chmod(path, 0o600)
    text = error(localnet.read_fee_key, path).replace(path, "{path}")
    os.remove(path)
    return text


def openssl_sign(pem_path, digest, deterministic):
    with tempfile.NamedTemporaryFile(dir=os.path.dirname(pem_path)) as file:
        file.write(digest)
        file.flush()
        extra = ["-pkeyopt", "deterministic:1"] if deterministic else []
        return wallet.openssl("pkeyutl", "-sign", "-rawin", "-inkey", pem_path, "-pkeyopt",
                              f"context-string:{wallet.WALLET_CONTEXT}", *extra, "-in", file.name)


def main():
    os.makedirs(OUT, exist_ok=True)
    keys, requests_out, signatures = [], [], []
    with tempfile.TemporaryDirectory(dir=os.environ.get("CLIKEY_STATE", ".")) as work:
        for i in range(20):
            path = os.path.join(work, f"k{i}.pem")
            key = wallet.create_key(path)
            pem = wallet.read_key(path)
            domain, program = rand(32), rand(32)
            keys.append({"pem": pem.decode(), "key": key.hex(), "mode": oct(os.stat(path).st_mode & 0o777),
                         "demo_vault": str(wallet.vault_address(key)),
                         "domain": domain.hex(), "program": program.hex(),
                         "vault": str(wallet.vault_address(key, domain, program))})
            good, bad = requests(key)
            for message in good + (bad if i == 0 else []):
                try:
                    result = {"digest": wallet.request_digest(key, message).hex()}
                except ValueError as e:
                    result = {"error": str(e)}
                requests_out.append({"key": key.hex(), "message": message.hex(), **result})
            message = good[i % 3]
            digest, signature = wallet.sign_request(pem, key, message)
            det = openssl_sign(path, digest, True)
            signatures.append({"message": message.hex(),
                               "digest": digest.hex(), "signature": base64.b64encode(signature).decode(),
                               "deterministic_sha256": hashlib.sha256(det).hexdigest()})
        refusals = []
        for name, data in [("ed25519", wallet.openssl("genpkey", "-algorithm", "ed25519")),
                           ("garbage", b"not a key\n"), ("empty", b"")]:
            refusals.append({"name": name, "pem": data.decode(), "error": error(wallet.public_key, data)})
        fees = [{"json": "[" + "1," * 2100 + "1]", "error": localnet_error(work)}]
        for i in range(6):
            pair = localnet.Keypair()
            raw = list(bytes(pair))
            cases = [pair.to_json(), json.dumps(raw), json.dumps(raw[:63]), json.dumps(raw + [0]),
                     json.dumps(raw[:32] + [raw[32] ^ 1] + raw[33:]), "{}", "[256" + json.dumps(raw)[1:]][i % 8:i % 8 + 3]
            for text in cases:
                path = os.path.join(work, "fees.json")
                with open(path, "w") as file:
                    file.write(text)
                os.chmod(path, 0o600)
                try:
                    got = localnet.read_fee_key(path)
                    entry = {"json": text, "pubkey": str(got.pubkey()),
                             "signature": bytes(got.sign_message(b"basalt fee")).hex()}
                except ValueError as e:
                    entry = {"json": text, "error": str(e).replace(path, "{path}")}
                os.remove(path)
                fees.append(entry)
    for name, data in [("keys", keys), ("requests", requests_out), ("signatures", signatures),
                       ("public_key_refusals", refusals), ("fees", fees)]:
        with open(os.path.join(OUT, f"{name}.json"), "w") as file:
            json.dump(data, file, separators=(",", ":"))


main()
