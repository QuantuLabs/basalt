<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/header-dark.svg">
    <img alt="Basalt, a post-quantum wallet for Solana" src="docs/header-light.svg" width="640">
  </picture>
</p>

**A Solana wallet whose withdrawals need a post-quantum signature.** A Basalt
wallet is a program-derived address that obeys one SLH-DSA-SHA2-128s key
(NIST FIPS 205, hash-based). SOL, tokens and NFTs arrive by ordinary transfers.
The program lets them out only under a signature from that key, or as a
payment of a plan that key signed. The Ed25519 key that pays the fees only
carries the request: the recipient, the amount and the asset are fixed by the
signature.

## Contents

- [How it works](#how-it-works)
- [Install](#install)
- [Use it](#use-it)
  - [The wallet screen](#the-wallet-screen)
  - [The command line](#the-command-line)
  - [Network and RPC](#network-and-rpc)
  - [Keys](#keys)
- [Program](#program)
- [Measured](#measured)
- [For other programs](#for-other-programs)
- [What is checked](#what-is-checked)
- [Scope](#scope)
- [License](#license)

## How it works

```mermaid
sequenceDiagram
    actor Owner
    participant CLI as basalt, on your machine
    participant Program as Basalt program
    participant Recipient
    Owner->>CLI: send RECIPIENT AMOUNT
    Note over CLI: SLH-DSA signature over fee key, recipient,<br/>amount, request number and expiry
    CLI->>Program: 1. Signature head, opens a 93-byte receipt
    CLI->>Program: 2. Five signature layers
    CLI->>Program: 3. Last two layers, the payment, closes the receipt
    Note over Program: Top node equals the root in the wallet key,<br/>request number is current, not expired
    Program->>Recipient: Exactly the signed amount
    Program-->>CLI: Receipt deposit back to the fee key
```

The 7,856-byte signature crosses in the data of three transactions, and the
program keeps 93 bytes of verification state between them. The request number
advances in the same instruction as the payment, so a settled request cannot be
replayed. A wallet signature names the fee key that must sign the transaction
that acts on it, so no other fee key can present it. The full rules are in the
[authorization contract](DESIGN.md).

## Install

`basalt` is one self-contained executable.

macOS and Linux:

```sh
curl -fsSL https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.sh | sh
```

Windows, in the PowerShell that ships with it:

```powershell
irm https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.ps1 | iex
```

Each release also carries a zip for macOS and Windows: unzip it and
double-click `basalt`. Checksums, build provenance and the release files are in
the [install guide](docs/INSTALL.md).

Or build it yourself with Rust:

```sh
git clone https://github.com/QuantuLabs/basalt.git
cd basalt/cli
cargo build --release --locked -p basalt   # binary at cli/target/release/basalt
```

## Use it

### The wallet screen

`basalt` alone, or a double click on the executable, opens the wallet. On first
start it creates the wallet key and a fee key in `~/.basalt`.

<p align="center">
  <img alt="The Basalt wallet screen on mainnet" src="docs/wallet.png" width="640">
</p>

- **Receiving** is an ordinary transfer: send SOL to the wallet address.
  Tokens go to the wallet's associated token account and Core assets name the
  wallet as owner. Some tools ask before sending tokens to a program address:
  with `spl-token transfer`, add `--allow-non-system-account-recipient`.
- **Sending** asks for the asset, the amount and the recipient, then shows a
  review and asks before anything is sent.

### The command line

Every action of the screen is also a command, and offline signing (`sign`,
`keygen`) exists only here:

```sh
basalt send 0.5 SOL RECIPIENT             # SOL
basalt send RECIPIENT 2.5 --token MINT    # SPL Token or Token-2022, NFTs included
basalt send RECIPIENT --asset ASSET       # Metaplex Core asset
basalt address                            # the wallet address and the fee address
basalt assets                             # balances
basalt send fees 0.01                     # refill the fee key from the wallet
basalt --network devnet assets            # devnet: same key, its own wallet address, test SOL
```

| Command | What it does |
| --- | --- |
| `send` | Sends SOL, a token, an NFT or a Core asset. `--yes` skips the question. |
| `plan`, `claim` | Ordered payments signed once, each paid later by one small transaction. |
| `reclaim` | Returns the deposit of an interrupted send. |
| `close-token` | Closes an empty token account and returns its rent. |
| `sign` | Signs a SOL payment offline. |
| `encrypt`, `decrypt` | Puts a password on the wallet key file, or removes it. |

The [local guide](docs/LOCALNET.md) runs everything on your own validator. The
Python client in `client/` is the reference implementation the tests compare
the executable against; it needs Python 3.12 and OpenSSL 3.5 or later with
SLH-DSA-SHA2-128s.

### Network and RPC

`basalt` runs on mainnet. `--network devnet` selects devnet and its test SOL.
In the wallet screen, **More → Network** lists both and remembers the choice.

Requests go to the public endpoint of the network, `api.mainnet.solana.com` or
`api.devnet.solana.com`. `--rpc URL`, or `BASALT_RPC`, or **More → RPC
endpoint** in the wallet screen, gives your own. The client checks the genesis
hash of the endpoint and, on mainnet, compares the program with the bytes below
before each send.

The public endpoints allow each address about 40 requests per 10 seconds, 10
of them token listings. `basalt` follows the count the endpoint announces and
stays under it, so a busy moment shows as a short wait.

### Keys

- **`~/.basalt/wallets/wallet-1.pem` is the wallet.** Back it up before receiving funds: it
  is the only way in.
- **`~/.basalt/fees.json` is the fee key**, an ordinary Solana key. It pays
  the fees and the deposit of each send, and it is the key that returns the
  deposit of an interrupted send. Back it up too.
- **A password can encrypt the wallet key file**: under **Wallets**, at
  creation, or with `basalt encrypt`. It is asked at every send and cannot be
  recovered. Basalt refuses a weak password and offers six random words, the
  strongest choice.
- In the wallet screen, **More → Back up your keys** shows both files and opens
  their folder.
- **Each wallet** is a key file in `~/.basalt/wallets/`, chosen in the screen
  under **Wallets** or with `--key`; all share the fee key. A wallet's name is
  its key file's name, changed under **Wallets**.
- **Restoring** is `basalt import FOLDER`, or **Import a wallet from a backup**
  at first start. It copies the keys back and never replaces a file.

## Program

| Network | Address | ELF SHA-256 | Size |
| --- | --- | --- | ---: |
| Mainnet | [`BASALLukwuXwv7d2iNsg1DeC6wmooo5GuoUfLzuRdQrz`](https://explorer.solana.com/address/BASALLukwuXwv7d2iNsg1DeC6wmooo5GuoUfLzuRdQrz) | `9dc0552dfb41222ea37b3099f5aef7e264db2657b33ee0992d120b682969caf6` | 36,144 bytes |
| Devnet | [`ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u`](https://explorer.solana.com/address/ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u?cluster=devnet) | `9dc0552dfb41222ea37b3099f5aef7e264db2657b33ee0992d120b682969caf6` | 36,144 bytes |

Both networks run the same bytes, and the program is final on both: its
upgrade authority is removed
([mainnet](https://explorer.solana.com/tx/5UtHV7KJjntRJiJB9wVCNYBHDGi43szcPN27HCZDvNMyXesK9kGJSKRmwajSEEHXfYSey9xHVW9teDkQY4HVHSgi),
[devnet](https://explorer.solana.com/tx/379Ftqgk4DVnsuWqFSZUXY7FXrnghgyVtsEDTnbXMDHoZCFStLS2nfXVCCkgFMCwbXcDxtrvxHVt1t8RcFMh7Ct1?cluster=devnet)),
so the bytes cannot change. Each network has its own address, so a request
signed for one network is not valid on the other. The build is reproducible:
`scripts/elf-digest.sh` rebuilds the program and compares its digest with
[`program/ELF.sha256`](program/ELF.sha256).

## Measured

| Action, local validator | Compute units | Transactions | Fees |
| --- | ---: | ---: | ---: |
| First SOL send, opens the wallet | 345,284 | 3 | 15,000 lamports |
| Later SOL send | 347,859 | 3 | 15,000 lamports |
| SPL token to an existing account | 367,496 | 3 | 15,000 lamports |
| Token-2022 token | 373,615 | 3 | 15,000 lamports |
| Metaplex Core asset | 351,275 | 3 | 15,000 lamports |
| Payment of a plan signed earlier | 2,547 | 1 | 5,000 lamports |

Compute units vary with the signature: 334,273 to 357,095 for the SOL sends
measured on devnet. A send confirms in 1.7 s on devnet through the public RPC
(median of six). It holds a deposit, 1,122,680 lamports on mainnet and 569,075
on devnet, returned by its third transaction.

Records: [local validator](demo/localnet.json), [devnet](demo/devnet.json),
[mainnet](demo/mainnet.json),
[program test suite](demo/measurements.jsonl).

## For other programs

A program accepts a Basalt signature by reading a verified receipt: 203
compute units in the example. The
[integration guide](docs/INTEGRATION.md) gives the layout, the checklist and a
working [example](examples/session) that opens a trading session.

## What is checked

- **Verifier.** Under a shared hash function, the extracted Rust verifier agrees
  with the project's FIPS 205 SHA2-128s specification for the whole signature
  and every admitted grouping of its seven layers. Both reject contexts over
  255 bytes and messages over 256 bytes. For a reachable receipt that accepts a
  key and binding, the start and step bytes assemble a signature that verifies
  for that key and a context and message producing the binding.
  [Verifier theorems and layer groupings](slh/proofs/THEOREMS.md) ·
  [FIPS and hashing assumptions](slh/proofs/TRUST.md)
- **Wallet.** On a reachable modeled ledger, a successful non-initialization
  instruction identifies a decoded Basalt vault as active if it changes its bytes,
  debits it, or grants its signer bit to an execute entry whose outer reference
  lacks that bit. A claim follows a stored payment link. Withdrawal, plan
  authorization and execute bind the signing sponsor to a canonical request.
  With the linked verifier and a shared hash function, the receipt supplies
  either a signature that verifies under the enrolled key for that digest in the
  wallet context or two distinct frames with the same hash.
  [Agreement of the eight extracted handlers on representable inputs](proofs/THEOREMS.md) ·
  [Request-digest collision exclusion for identifying original bytes](proofs/TRUST.md#linked-receipts-and-cryptographic-interpretation)
- **Lean kernel checks.** The wallet gate compares fresh extractions of the
  selected Rust code, then builds and audits the wallet and verifier modules.
  The runtime gate checks the bridge and vendored runtime modules. Each audit
  admits only `propext`, `Classical.choice` and `Quot.sound`
  as transitive axioms. [Proof gates and declaration counts](proofs/CHECKING.md)
- **Tests.** 724 program cases in LiteSVM, counted by `scripts/demo.sh`, 240
  finalized transactions on a local validator, signatures made by OpenSSL in
  every grouping of layers, and 200,000 verdicts compared with an independent
  C implementation by `pqs/tests/differential.py`.
- **Mainnet.** Every command and the wallet screen, from an empty folder
  through the public RPC: sends of SOL, SPL and Token-2022 tokens, a payment
  plan with its claims and its cancellation, an interrupted send reclaimed,
  token accounts closed, the keys removed and imported again from a backup.
  996 requests, none refused, recorded in
  [`demo/mainnet.json`](demo/mainnet.json).
- **Devnet.** Sends of every supported asset kind, a payment plan with its
  replacement and cancellation, an interrupted send resumed and one reclaimed,
  and a call with 48 accounts, each recorded in [`demo/devnet.json`](demo/devnet.json).
  A frozen token account, a frozen Core asset and a token with an active
  transfer hook are refused before any fee.
  [`demo/devnet-paths.json`](demo/devnet-paths.json) records, on the deployed
  bytes, a first send from an empty address and from an address under its
  rent, a plan cancelled and its claim refused, a Core asset, and a Metaplex
  NFT with its metadata and edition.

## Scope

- **Assets.** SOL, SPL Token and Token-2022 tokens, Metaplex NFTs and Core
  assets. Programmable NFTs, compressed NFTs and tokens with an active transfer
  hook need calls the client does not build yet.
- **Token rules.** A delegate, a freeze authority or a Core plugin set on a
  token keeps the powers its program gives it.
- **Signatures.** Withdrawals are authorized with SLH-DSA-SHA2-128s, NIST
  security category 1. Fees and consensus use Solana's Ed25519.

## License

[Apache 2.0](LICENSE).

The word list is the EFF large word list, by the Electronic Frontier Foundation, CC BY 3.0 US.

## Donations

Basalt is free and open source. To support its development, send SOL or
tokens on Solana mainnet to this address. It is a Basalt wallet, so the
funds are protected by the post-quantum signature:

`2veJf3U8Hxk7n2hmSUbCRSMSDxJvvY7h3X8vJJuWcgrW`

Basalt is a wallet: it has no token, will never have one, and endorses none.
