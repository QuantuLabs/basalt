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
from the repository root. The build is reproducible on Linux x86-64, the
host the release is built on: `bash scripts/elf-digest.sh --check
program/ELF.sha256` rebuilds the ELF there and compares it with the tracked
SHA-256 and size. The build host is part of the digest, so another host gives
the same program under another digest.

```sh
export BASALT_LOCAL_ELF="$PWD/target/wallet/basalt.so"
bash scripts/build.sh --wallet

mkdir -p .work
export PQS_LOCAL_FEE_PAYER="$PWD/.work/local-fees.json"
solana-keygen new --config /dev/null --no-bip39-passphrase --silent --outfile "$PQS_LOCAL_FEE_PAYER"
export PQS_LOCAL_PORT=20600
export BASALT_LOCAL_LEDGER="$PWD/.work/local-ledger"
bash scripts/local-validator.sh --ticks-per-slot 32
```

The validator binds to loopback and puts test SOL in the fee key's address.
Extra arguments go to the validator: `--ticks-per-slot 32` gives slots of
about 240 ms instead of 400. In a second terminal, set the same program,
ledger, fee key and port variables, and give the client the genesis hash,
which it checks before any onchain operation.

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

`new` creates `~/.basalt/wallets/wallet-1.pem` and uses the named local fee key, or
creates `~/.basalt/fees.json` when none is named. Back up the wallet key
before receiving funds. `--key PATH` and `--fees PATH`, or `BASALT_KEY` and
`BASALT_FEES`, select another wallet. `address` prints the wallet address,
with the fee address beside it in a terminal. `--local` selects your
validator. The default is mainnet and `--network devnet` selects devnet;
`BASALT_MAINNET_FEE_PAYER` and `BASALT_DEVNET_FEE_PAYER` can name the fee key
of each.

`send` covers the three asset types. Amounts are display amounts; `--raw`
selects lamports or token base units. An SPL NFT takes amount 1. `fees` as a
SOL recipient sends to the fee address.

```sh
./basalt --local send RECIPIENT 2.5 --token MINT
./basalt --local send RECIPIENT 1 --token NFT_MINT
./basalt --local send RECIPIENT --asset ASSET
./basalt --local send fees 0.001
```

Before it asks, the client simulates the token or asset call on the current
state: a frozen asset, or any refusal of the token or asset program, stops
the command before anything is signed or paid. It finds the collection of a
Core asset by itself and quotes the rent of a recipient token account it has
to open. Every token send checks in its last transaction that the recipient's
token account belongs to the recipient and to the mint, and reopens it from
the fee address if the recipient closed it in between. For a Token-2022 mint
with a transfer fee, the transfer binds the quoted fee. `assets` shows the
token account behind each balance. `--yes` skips the question, `--verbose`
shows transactions and costs.

## Payment plans and refunds

```sh
./basalt --local plan --pay FIRST:1100000 --pay SECOND:1300000 --pay THIRD:1700000
./basalt --local close-token EMPTY_TOKEN_MINT
./basalt --local reclaim
```

`plan` installs one authorization and prints the `claim` commands to run in
order. Amounts are lamports. A claim needs a fee key and the wallet address
(`--wallet ADDRESS`), not the wallet key. Before it asks, `plan` checks the
first payment to each recipient as `send` does and shows the last slot
through which a payment can run and the slots left: 1,500 slots ahead unless `--expires` names another. `plan --cancel` clears the
remaining payments, and so does a `send` or a `close-token`, which says so
before it asks.

`close-token` closes an empty token account of either token program and
returns its rent to the wallet. It also closes a wrapped SOL account with its
lamports. `sign` builds and signs a complete withdrawal offline, and
`plan --request NUMBER --expires SLOT` an offline plan. Both take
`--sponsor ADDRESS`, the fee address that will send the request: a wallet
signature names the fee key that must sign the transaction that acts on it.
A relay gives its fee address to the signer and signs the acting transaction
with that key. See the [authorization contract](../DESIGN.md).

When a send's outcome is unknown, the client prints `No answer yet. Watching
until slot E.` and reads the network every two seconds, for at most 90
seconds. Each read takes the confirmed slot and block height, then the wallet
from that slot or later. The watch ends in one of three ways. The wallet's
request number moves: the send most likely completed, and the client prints
its three signatures, or its ordinary result when the network's history holds
the last transaction confirmed. The request's last slot, or the last block
height of the send's blockhash, passes with the number unchanged: the client
prints `Not sent` with the `reclaim` command for the deposit. Neither happens
within 90 seconds: the client says the outcome is unknown, gives the last slot
and the `reclaim` command, and keeps the pending send file.

Before the wallet key signs, the client checks that it can write in the folder
of that key file; a wallet whose key folder cannot be written cannot send.
When the last transaction of a send is about to leave, a file `pending-WALLET`
in that folder records the wallet, the network, the request number, its last
slot and the last block height of the blockhash in use. Every command that
signs for that wallet reads the file first and waits while the earlier send can
still land: until that block height or that last slot passes, or until the
request number moves, which takes about a minute. After ten failed reads in a
row it stops, signs nothing and keeps the file. A completed send, a watch that
ends, and a confirmed `reclaim` of that request remove the file; a command
removes it only when it holds that command's own request. Once its last slot
has passed, the file may be removed by hand. The file lives beside the wallet
key of the command that wrote it: other copies of the key, other machines and
programs that call the client as a library have none. The offline forms `sign`
and `plan --request` do not read it.

Ctrl-C during a send prints `Stopped. Nothing was sent.` while no
transaction has left. Once the last transaction has left it prints
`Stopped. The send may still go through until slot N: check the balances
before sending again.` with the `reclaim` command for its deposit if it did
not; in between it prints `Stopped. The send did not leave.` with that
command. The signatures of earlier attempts that paid a fee follow. A command
that finds the pending send file of a request already used says
`The earlier send of this wallet went through (request N).` and removes the
file. An account read after a confirmation comes from that slot or later. `reclaim WALLET REQUEST` with the same fee key takes
a deposit back, also for an earlier request. A later send that finds the
receipt of an earlier attempt closes it first; that deposit returns to the fee
address, which pays the deposit of the new attempt.

## Transaction costs and proof

Each wallet-authorized action is three V1 transactions with one fee key
signature apiece. The first creates the 93-byte receipt, carries `begin` and
initializes the wallet when needed. The second carries five signature layers.
The third carries two layers, performs the action and closes the receipt.

The client sends the three back to back on one blockhash, with rising CU
limits so that they run in order. A step that fails is simulated and sent
again, for one more fee. A send that closes an earlier receipt first, or carries a
`--priority-fee` (micro-lamports per CU, zero by default), waits for each
step. A busy RPC is retried after a short pause, within one time limit per
call.

The finalized measurement records the loaded ELF, client hashes, transaction
signatures, bytes, CU, fees, balances and observed timings. [Validator results](../demo/localnet.json)

Rent is a cluster setting, charged on 128 bytes of overhead plus the data:
6,960 lamports per byte on this validator, 2,575 on devnet and 5,080 on
mainnet on 3 December 2026. A send needs 15,000 lamports for the three fees
and the receipt deposit, 1,538,160 lamports here, which comes back when the
receipt closes. The fee address keeps its 890,880-lamport account reserve,
for a starting balance of 2,444,040 lamports. The wallet keeps a
1,454,640-lamport reserve, which a prior SOL deposit can cover and which
shows in its total.

The first SOL send used 3,491, 3,753 and 1,761 bytes and totaled 347,553 CU.
The command returned at confirmation after 0.735 seconds, key signing
included. Finalization was observed at 8.754 seconds. The 48-account execute
sample used 3,470 bytes for the last step.

| Scheduling, slots of about 240 ms | Finalized sends | Median (s) | Min (s) | Max (s) |
| --- | ---: | ---: | ---: | ---: |
| Wait for each confirmation | 10 | 1.055 | 0.978 | 1.287 |
| Allow step 2 from processed state | 10 | 1.011 | 0.968 | 1.260 |
| Three steps back to back (default) | 10 | 0.526 | 0.449 | 0.661 |

Each time is the whole command, from start to confirmation.

A payment plan claim used one 297-byte transaction and paid 5,000 lamports.
Reclaim used one 233-byte transaction, paid 5,000 lamports, and returned the
receipt rent. The sample's empty SPL Token account returned 2,039,280
lamports to the wallet.

To repeat all checks, set `BASALT_MPL_CORE_ELF` to the Metaplex Core program
`CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d` written by
`solana program dump` (SHA-256
`51d41542456639a01820c747e72b9d3b4ca258930a5bbb7e78db0cda133dc209`) before
starting the validator. `BASALT_MPL_TOKEN_METADATA_ELF` adds the Metaplex NFT
checks (a master edition, a verified member of a collection and a printed
edition) with the Token Metadata program dumped from devnet
(`bb0842f6d5740eabe8f9fb3b723b9ecd89cadf9f48ef9ad6a9dc6cfa8a9658e4`). One
receipt test needs an account that holds one lamport, which only a genesis
fixture can create. Create it for a fresh test key before starting a fresh
ledger.

`scripts/demo.sh` runs the program test suite and reads the same Core program
from `BASALT_MPL_CORE_FIXTURE` (default `target/fixtures/mpl_core.so`). Without
it the Core cases are skipped and the run says so. With `BASALT_RELEASE=1` a
missing Core fixture, a fixture with another SHA-256, or any skipped case
makes the run fail.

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
