# Basalt on a local validator

Use Python 3.12, `solders==0.29.0`, and OpenSSL 3.5 or later with
SLH-DSA-SHA2-128s. Set `PQS_OPENSSL` to the OpenSSL executable if needed.

```sh
python3.12 -m venv .work/venv
. .work/venv/bin/activate
python3 -m pip install -r client/requirements.txt
```

## Start the validator

Use Agave 4.2.1, cargo-build-sbf 4.2.0, and platform-tools v1.57. The commands
below assume the SBF toolchain and crate dependencies are installed. Run them
from the repository root.

```sh
export BASALT_LOCAL_ELF="$PWD/target/wallet/basalt.so"
CARGO_TARGET_DIR="$PWD/target/wallet" cargo-build-sbf --manifest-path program/Cargo.toml \
  --tools-version v1.57 --skip-tools-install --offline --arch v3 \
  --sbf-out-dir "$PWD/target/wallet" -- --locked

mkdir -p .work
export PQS_LOCAL_FEE_PAYER="$PWD/.work/local-fees.json"
solana-keygen new --config /dev/null --no-bip39-passphrase --silent --outfile "$PQS_LOCAL_FEE_PAYER"
export PQS_LOCAL_PORT=20600
export BASALT_LOCAL_LEDGER="$PWD/.work/local-ledger"
bash scripts/local-validator.sh --ticks-per-slot 32
```

The validator binds to loopback and puts test SOL in the named fee key's
address. Extra arguments go to the validator: `--ticks-per-slot 32` gives
slots of about 240 ms. Its default is 400 ms. In a second terminal, set the same program, ledger, fee key and port
variables. Copy the hash produced by the ledger tool to `PQS_LOCAL_GENESIS`.
The client checks it before any onchain operation.

```sh
export PQS_LOCAL_GENESIS="$(agave-ledger-tool --ledger "$BASALT_LOCAL_LEDGER" genesis-hash)"
RPC="http://127.0.0.1:$PQS_LOCAL_PORT"
```

## Create, fund and send

```sh
./basalt --local new
WALLET=$(./basalt --local address)
solana --config /dev/null --url "$RPC" --keypair "$PQS_LOCAL_FEE_PAYER" \
  transfer "$WALLET" 0.01 --allow-unfunded-recipient
./basalt --local assets
./basalt --local send RECIPIENT 0.002
```

Replace `RECIPIENT` with a Solana address. `address` prints the wallet
address, and shows the fee address beside it in a terminal. `new` creates
`~/.basalt/key.pem` and uses the named local fee key. With no named fee key,
it creates `~/.basalt/fees.json`. New files have mode 0600. The default
directory has mode 0700. Use `--key PATH` and `--fees PATH`, or
`BASALT_KEY` and `BASALT_FEES`, for another wallet. Existing fee keys can be
reused by naming them. Back up the wallet key before receiving funds.

`--local` selects your validator. The default is devnet, also selectable with
`--devnet`. Devnet can use a fee key named by `BASALT_DEVNET_FEE_PAYER`.
The CLI uses test SOL on either network.

Use `send` for all three asset types. SOL and tokens use display amounts by
default. `--raw` selects lamports or token base units. An SPL NFT takes
amount 1. `fees` as a SOL recipient sends to the fee address.

```sh
./basalt --local send RECIPIENT 2.5 --token MINT
./basalt --local send RECIPIENT 1 --token NFT_MINT
./basalt --local send RECIPIENT --asset ASSET
./basalt --local send fees 0.001
```

The client finds the collection of a Core asset by itself. It quotes the recipient token account's rent when it needs to open
one, and every token send rechecks in its last transaction that the
recipient's token account belongs to the recipient and to the mint. If the
recipient closed that account in between, the same step reopens it from the
fee address, and the approval gives the amount. Supported
Token-2022 fee mints bind the quoted fee in the transfer. `assets` shows the
token account behind each balance. `send --token` and `close-token` use the
wallet's associated token account. When the wallet has none for that mint,
the refusal names the other account that holds the token.
Before it asks, the client simulates the token or asset call, unsigned, on
the current state: a frozen asset, or any refusal the token or asset program
gives at that moment, stops the command before anything is signed or paid.
The send is checked again when its transactions run. Transfers that require hooks or account settings the client
cannot support are refused. Use `--yes` for scripts. Use `--verbose` for transaction and
cost details.

## Payment plans and refunds

```sh
./basalt --local plan --pay FIRST:1100000 --pay SECOND:1300000 --pay THIRD:1700000
./basalt --local close-token EMPTY_TOKEN_MINT
./basalt --local reclaim
```

The plan installs one authorization. Run the three `claim` commands it
prints in order. The amounts supplied to `plan` and `claim` are lamports.
Each claim needs a fee key signature and the wallet address
(`--wallet ADDRESS`), not the wallet key. The original wallet signature covers
the ordered list, and a claim uses a hash chain link. Before it asks, `plan`
checks the first payment to each recipient as `send` does and shows the last
slot through which a payment can run: 1,500 slots ahead, about ten minutes on
devnet, unless `--expires` names another. It prints the payment items before it sends, valid once the
plan is installed. `plan --cancel` clears the remaining payments, and so does
a `send` or a `close-token`, which says so before it asks.

`close-token` closes an empty token account of either token program, frozen
or not, and a wrapped SOL account with its lamports. It refuses an account
with another close authority, withheld transfer fees or a pending
confidential balance. `close-token` and `reclaim` report the amount the
confirmed transaction returned, or the amount read beforehand, marked
"about", when the RPC does not serve that transaction. `sign` constructs and signs a complete
withdrawal offline. `plan --request NUMBER --expires SLOT` produces an
offline plan. See the [authorization contract](../DESIGN.md).

Once the printed signatures show that an interrupted send did not complete,
repeat it to reuse its temporary receipt. To recover the
deposit without completing the send, run `reclaim` with the original fee
key. `reclaim WALLET REQUEST` targets an earlier request if the wallet has
since moved on. If a submission outcome is unknown, check the printed
signatures before retrying. An error raised while a deposit exists, or after a send has started, ends
with the last slot of the request when one is set, the `reclaim` command for
its deposit with the fee key it needs, and the signature of any earlier
attempt known to have paid a fee. Each
RPC call has one time limit that covers its retries and its pauses when the
RPC is busy, and a reply still arriving at that limit is dropped. An
`--expires` slot that has already been reached is refused before the approval.

## Transaction costs and proof

Each wallet-authorized action has three V1 transactions with one fee key
signature apiece. The first carries `begin` and creates a 93-byte receipt.
It initializes the wallet in the same transaction when needed. The second
carries five signature layers. The third carries two layers, performs the
action and closes the receipt.

The client sends the three back to back on one blockhash. The first has a
simulated CU limit, the second 450,000 and the third 700,000, so that the
smaller limit runs first. If the second or third fails, the client
checks the expiry and the fee balance, then sends it again after a
simulation, for one more fee per step sent again. A send that reuses an
existing receipt waits for each step. While it waits, the client submits
again the same bytes of any transaction whose status the network does not
report, and it retries a busy RPC after a short pause. `--priority-fee` prices the work in micro-lamports per CU and
defaults to zero. With a priority fee, each step waits for the previous one
and carries its simulated limit.

The finalized measurement records the loaded ELF, client hashes, transaction
signatures, bytes, CU, fees, balances and observed timings. [Validator results](../demo/localnet.json)

Rent is a cluster setting, charged on 128 bytes of overhead plus the data.
This validator used 6,960 lamports per byte. On 3 December 2026 devnet used
2,575 and mainnet 5,080. A regular send needs 15,000 lamports for the three
fees and the receipt deposit, 1,538,160 lamports here, which comes back when
the receipt closes. The fee address also keeps its 890,880-lamport System
account reserve, for a starting balance of 2,444,040 lamports. The first
send needs a 1,454,640-lamport wallet reserve, which a prior SOL deposit can
cover. An initialized wallet keeps that reserve in its displayed total.

The first SOL send used 3,491, 3,753 and 1,760 bytes and totaled 347,889 CU.
The command returned at confirmation after 0.478 seconds, key signing
included. Finalization was observed at 9.271 seconds. The 32-account execute
sample used 2,925 bytes for the last step.

| Scheduling, slots of about 240 ms | Finalized sends | Median (s) | Min (s) | Max (s) |
| --- | ---: | ---: | ---: | ---: |
| Wait for each confirmation | 10 | 1.121 | 1.013 | 1.541 |
| Allow step 2 from processed state | 10 | 1.125 | 0.998 | 1.452 |
| Three steps back to back (default) | 10 | 0.577 | 0.481 | 0.684 |

Each time is the whole command, from start to confirmation. The ten
back-to-back sends each landed in one block.

A payment plan claim used one 297-byte transaction and paid 5,000 lamports.
Reclaim used one 233-byte transaction, paid 5,000 lamports, and returned the
receipt rent. The sample's empty SPL Token account returned 2,039,280
lamports to the wallet.

To repeat all checks, set `BASALT_MPL_CORE_ELF` to the local Metaplex Core
fixture before starting the validator: the deployed program
`CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`, written by
`solana program dump`. Its SHA-256 should be
`51d41542456639a01820c747e72b9d3b4ca258930a5bbb7e78db0cda133dc209`.
`BASALT_MPL_TOKEN_METADATA_ELF` adds the Metaplex NFT checks (a master
edition, a verified member of a collection and a printed edition), with the Token
Metadata program dumped from devnet (`bb0842f6d5740eabe8f9fb3b723b9ecd89cadf9f48ef9ad6a9dc6cfa8a9658e4`).
The one-lamport receipt test uses a genesis fixture because Agave refuses
an ordinary one-lamport transfer to an unfunded account. Create the fixture
for a fresh test key before starting a fresh ledger.

```sh
umask 077
export BASALT_TEST_STATE="$PWD/.work/receipt-test"
mkdir -p "$BASALT_TEST_STATE"
./basalt --local keygen --key "$BASALT_TEST_STATE/prefund.pem"
export BASALT_LOCAL_PREFUND="$BASALT_TEST_STATE/prefund.json"
PYTHONPATH=client python3 - <<'PY'
import json
import os
from pathlib import Path
from solders.pubkey import Pubkey
from localnet import _payer, receipt_address
from network import LOCAL
from wallet import public_key, read_key, vault_address

key = Path(os.environ["BASALT_TEST_STATE"]) / "prefund.pem"
wallet = vault_address(public_key(read_key(key)))
_, receipt = receipt_address(_payer(), wallet, 0, Pubkey.from_bytes(LOCAL.program))
account = {"lamports": 1, "data": ["", "base64"], "owner": str(Pubkey.default()),
           "executable": False, "rentEpoch": 2**64 - 1, "space": 0}
Path(os.environ["BASALT_LOCAL_PREFUND"]).write_text(json.dumps({"pubkey": str(receipt), "account": account}))
PY
export BASALT_LOCAL_LEDGER="$BASALT_TEST_STATE/ledger"
bash scripts/local-validator.sh
```

Use the test ledger's genesis hash and the same environment in the smoke
terminal. The smoke requires `spl-token` on PATH and generates throwaway
keys under its state directory.

```sh
python3 client/selftest.py
python3 -m py_compile client/*.py
python3 demo/localnet_smoke.py --state "$BASALT_TEST_STATE" \
  --prefund-key "$BASALT_TEST_STATE/prefund.pem" > "$BASALT_TEST_STATE/results.json"
```

Stop the validator in its terminal when the checks finish.
