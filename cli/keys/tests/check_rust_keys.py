"""Check keys and signatures written by `CLIKEY_EXPORT=<dir> cargo test export_for_openssl` with OpenSSL and the Python client.

Run from the work-tree root: PYTHONPATH=client python3 cli/keys/tests/check_rust_keys.py <dir>
"""

import json
import os
import sys

import wallet

out = sys.argv[1]
entries = json.load(open(os.path.join(out, "index.json")))
for i, entry in enumerate(entries):
    pem = wallet.read_key(entry["pem"])
    key = wallet.public_key(pem)
    assert key.hex() == entry["key"], i
    assert str(wallet.vault_address(key)) == entry["vault"], i
    digest = os.path.join(out, f"digest{i}")
    with open(digest, "wb") as file:
        file.write(bytes.fromhex(entry["digest"]))
    pub = os.path.join(out, f"rust{i}.pub")
    with open(pub, "wb") as file:
        file.write(wallet.openssl("pkey", "-pubout", data=pem))
    wallet.openssl("pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", pub, "-pkeyopt",
                   f"context-string:{wallet.WALLET_CONTEXT}", "-in", digest,
                   "-sigfile", os.path.join(out, f"rust{i}.sig"))
print(f"{len(entries)} Rust keys and signatures accepted by OpenSSL and Python;",
      "sign ms:", sorted(e["sign_ms"] for e in entries))
