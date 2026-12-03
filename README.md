# PQS wallet

This alpha is a small Solana vault with post-quantum withdrawal authorization.
The alpha demonstrates a SOL deposit and a withdrawal in LiteSVM using
fictitious balances. A local command-line client keeps the signing key.
The Pinocchio program owns the vault. PQS verifies either an individual
withdrawal or a plan that fixes the destination, amount, order and expiry
of each payment. [PQS verifier](pqs/SNAPSHOT.md)

## What the alpha does

- Enrolls a pure SLH-DSA-SHA2-128s key by deriving the vault address from the key and a deployment domain.
- Accepts ordinary SOL deposits into the vault PDA.
- Signs an exact recipient, amount, nonce and expiration using OpenSSL locally.
- Checks the enrolled key through an onchain hash-based verifier and settles the withdrawal atomically with nonce consumption.
- Lets a relayer execute each remaining payment in an authorized plan with one ordinary Solana transaction.

The signature covers the deployment, vault, recipient and operation. An
ordinary Solana transaction key can relay the intent and pay fees. It has no
withdrawal authority over the vault. The alpha keeps its SOL rent reserve and
the nonce onchain.

## Run locally

Use cargo-build-sbf **4.2.0**, platform-tools **v1.57**, host Rust **1.98.0**,
Python **3.12** and OpenSSL **3.6.4**. Start with the pinned toolchain and
dependencies in the local cache. To populate an empty cache, run
`cargo-build-sbf --install-only --tools-version v1.57` and
`cargo fetch --locked --manifest-path` for `pqs/Cargo.toml`,
`program/Cargo.toml`, `demo/stager/Cargo.toml` and `demo/Cargo.toml`.

~~~sh
export PQS_OPENSSL=/path/to/openssl
bash scripts/demo.sh > demo-results.jsonl
~~~

`PQS_CARGO_BUILD_SBF` and `PQS_LLVM_BIN` select the pinned builder and LLVM
directory. The local demo uses generated fee-payer, staging and signing keys.
The output contains the signed transaction records, compute units and final
balances. The programs can also be built without running the scenario through
`bash scripts/build.sh`.

The offline client accepts 32-byte account and domain values as 64 hex
digits. It writes generated test keys to a new mode-0600 PEM file and emits
the public key. The `sign` command returns the withdrawal digest and
detached signature as JSON.

~~~sh
python3 client/wallet.py keygen KEY.pem
python3 client/wallet.py sign --help
python3 client/wallet.py plan --help
~~~

For planned payments, pass one `--pay RECIPIENT_HEX:LAMPORTS` per
payment in execution order. The client produces the signed authorization
and each exact claim. A relayer can submit the claims before the common
expiry. Anyone who receives a claim can execute it as soon as its turn
arrives. The plan enforces payment order and the latest execution slot.
A signed `plan --cancel` or an ordinary signed withdrawal clears
the remaining plan when it lands.

See the [authorization contract](DESIGN.md) for what the program enforces.

## Local results

The demo funds and initializes the SOL vault in one V1 transaction. The
withdrawal then uses three signed V1 transactions. Two stage the first 7,200
bytes. The final **1,106-byte** transaction stages the remaining 656 bytes,
verifies the signature through PQS, withdraws **2,000,000 lamports**, advances
the nonce to 1, and refunds the staging rent. The largest transaction was
**3,972 bytes**.

The replay reaches the wallet's nonce check under a new blockhash. A changed
amount at the current nonce reaches PQS and fails signature verification.
Both preserve vault balance, recipient balance and nonce. The successful
withdrawal path paid 30,000 lamports in local base fees and returned the
40,558,720-lamport buffer balance. Initialization and negative probes are
measured separately.

| Three exact payments from an initialized vault | Network transactions | Base fees |
| --- | ---: | ---: |
| Three individual SLH signatures, using the direct route three times | 9 V1, extrapolated from the direct run | 90,000 lamports, extrapolated |
| One plan, payments sent at different times | 3 V1 including the first payment, then 2 legacy | 40,000 lamports |
| One plan, all three payments settled together | 3 V1 | 30,000 lamports |

Each later standalone claim measured **284 bytes** and **2,352–2,355 CU**.
The grouped final transaction paid three exact recipients in **1,358 bytes**.
Both local runs delivered 1,100,000, 1,300,000 and 1,700,000 lamports.
Funding and enrollment took one additional transaction per new vault.
The first plan reserved another 203,200 lamports of rent for 40 bytes of
state. The tests also exercised cancellation, replay, changed recipient,
expiry and a completed plan. [Signed local measurements](demo/measurements.jsonl)

## Scope

This alpha is for local experimentation with fictitious SOL. Its program IDs
are local fixture values. A wallet deployment for real assets needs an
immutable reviewed verifier and custody program, safe key management and
explicit review of the target runtime and deployment authorities. Recovery
and rotation are outside the alpha. Loss of the enrolled signing key would
make the vault inaccessible.

Colada can later reuse the verifier and intent model for withdrawal
authorization or trading authority changes. Frequent orders need a separate
authorization design with lower per-order costs. [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

Licensed under [Apache 2.0](LICENSE).
