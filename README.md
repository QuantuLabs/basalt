# Basalt

Basalt is a command-line Solana wallet with a Pinocchio vault and hash-based
post-quantum withdrawal signatures. One local key gives you a deposit address.
This alpha runs on a local validator with fictitious SOL.

Use Python 3.12 and OpenSSL 3.5 or later with SLH-DSA-SHA2-128s enabled.
Install the pinned Python dependencies in a virtual environment.

```sh
python3 -m venv .work/venv
. .work/venv/bin/activate
python3 -m pip install -r client/requirements.txt
VAULT=$(python3 client/wallet.py new KEY.pem)
printf '%s\n' "$VAULT"
python3 client/wallet.py address KEY.pem
```

Set `PQS_OPENSSL` to the OpenSSL executable if needed. `new` saves the
withdrawal key in a new mode-0600 PEM file and prints only its base58 deposit
address to stdout. `address` derives the same address from that PEM. A sender
can use an ordinary System Program SOL transfer to the address. Receiving
requires neither on-chain enrollment upfront nor a signature from the recipient.

## Build and start localnet

Use the Agave **4.2.1** CLI and test validator on your PATH for
`transactionV1`. The build uses cargo-build-sbf **4.2.0**, platform-tools
**v1.57** and host Rust **1.98.0**. Python **3.12** and OpenSSL **3.6.4**
were used for the earlier LiteSVM measurements. Set `PQS_CARGO_BUILD_SBF`
if the pinned SBF builder is outside PATH, and `PQS_LLVM_BIN` if
platform-tools' LLVM directory is outside the standard cache location.

```sh
"${PQS_CARGO_BUILD_SBF:-cargo-build-sbf}" --install-only --tools-version v1.57
for manifest in pqs/Cargo.toml program/Cargo.toml demo/stager/Cargo.toml demo/Cargo.toml; do
  cargo fetch --locked --manifest-path "$manifest"
done
bash scripts/build.sh

export PQS_LOCAL_FEE_PAYER=.work/sponsor-keypair.json
solana-keygen new --config /dev/null --no-bip39-passphrase --silent --outfile "$PQS_LOCAL_FEE_PAYER"
bash scripts/local-validator.sh
```

The client connects to `127.0.0.1`. Run the test validator on a development machine with private RPC access. Its first run
creates `.work/local-ledger`, loads the three programs at genesis and gives
the sponsor fictitious SOL. Restarting resumes that ledger. The RPC port defaults to 8899.
Set `PQS_LOCAL_PORT` in both terminals to use a different loopback port.

## Fund and spend

Once the validator is up, open a second terminal in the repo root.
Use the local sponsor as the example sender, and create a separate local
keypair as the withdrawal recipient.

```sh
. .work/venv/bin/activate
export PQS_LOCAL_FEE_PAYER=.work/sponsor-keypair.json
RPC="http://127.0.0.1:${PQS_LOCAL_PORT:-8899}"
VAULT=$(python3 client/wallet.py address KEY.pem)

solana --config /dev/null --url "$RPC" --keypair "$PQS_LOCAL_FEE_PAYER" \
  transfer "$VAULT" 0.1 --allow-unfunded-recipient
solana-keygen new --config /dev/null --no-bip39-passphrase --silent \
  --outfile .work/recipient-keypair.json
RECIPIENT_BASE58=$(solana-keygen pubkey --config /dev/null .work/recipient-keypair.json)

python3 client/wallet.py send KEY.pem "$RECIPIENT_BASE58" 10000000
solana --config /dev/null --url "$RPC" --keypair "$PQS_LOCAL_FEE_PAYER" balance "$RECIPIENT_BASE58"
```

This example leaves enough SOL for the initialized vault's rent reserve
and sends enough to create a rent-exempt System account at the new
recipient address. Deposit amounts in the Solana CLI are in SOL. The
Basalt `send` amount is in lamports.

On Agave 4.2.1 the first direct withdrawal submits three local
`transactionV1` packets, separate from the incoming transfer. The first
packet initializes the prefunded vault and begins staging the signature.
The last packet completes staging, verifies and executes the withdrawal,
and refunds the staging rent. Keep the explicit expendable sponsor
funded for fees and temporary staging rent. The sponsor has no custody
authority. An interrupted upload can be reclaimed by its sponsor as described
in the [authorization contract](DESIGN.md). The enrolled SLH-DSA key signs the exact recipient, amount,
nonce and expiry locally.
[PQS verifier source snapshot](pqs/SNAPSHOT.md)

## Exact payment plans

An SLH-DSA signature can also authorize a finite list of exact payments
in order with a shared expiry. Use `python3 client/wallet.py plan --help`
and supply one `--pay RECIPIENT:LAMPORTS` per payment. The client produces
a signed authorization and the corresponding claims. Once the authorization
is on-chain, a relayer can submit each claim when its turn arrives, with no
further SLH-DSA signature. The relayer cannot choose new recipients or amounts.
A settled direct withdrawal or a signed plan cancellation clears the remaining
claims.

See the [authorization contract](DESIGN.md) and its [Lean model](proofs/Wallet.lean).
The model covers debit, nonce, rent and plan behavior given validated inputs
and the verifier and hash assumptions described in the contract.

## Local measurements

See [validator results](demo/localnet.json) for the actual loopback CLI run,
including packet sizes, fees, rent refunds and final balances. To repeat the
complete journey against the running validator with a fresh test key, run
`python3 demo/localnet_smoke.py` with `PQS_LOCAL_FEE_PAYER` set.
In the published Agave 4.2.1 run, a standard 0.01 SOL deposit funded a
fresh address. A 0.002 SOL withdrawal used three packets of 3,808, 3,882
and 1,406 bytes, totaling 353,271 CU and 30,000 lamports in fees. The CLI
reported confirmation after 1.57 seconds. The 55,568,640 lamports temporarily
held for staging returned to the sponsor. Compute and timing vary by signature
and runtime.

The figures below are from the earlier **LiteSVM** scenario using fictitious
balances and generated test keys. Reproduce that scenario with
`bash scripts/demo.sh > demo-results.jsonl`.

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
