# Basalt

**A Solana wallet whose withdrawals need a post-quantum signature.** A Basalt
wallet is a program-derived address that obeys one SLH-DSA-SHA2-128s key
(NIST FIPS 205, hash-based). SOL, tokens and NFTs arrive by ordinary transfers.
The program lets them out only under a signature from that key, or as a
payment of a plan that key signed. The Ed25519 key that pays the fees only
carries the request: it cannot choose a recipient, an amount or an asset.

```mermaid
sequenceDiagram
    actor Owner
    participant CLI as basalt, on your machine
    participant Program as Basalt program
    participant Recipient
    Owner->>CLI: send RECIPIENT AMOUNT
    Note over CLI: SLH-DSA signature over recipient, amount,<br/>request number and expiry
    CLI->>Program: 1. Signature head, opens a 93-byte receipt
    CLI->>Program: 2. Five signature layers
    CLI->>Program: 3. Last two layers, the payment, closes the receipt
    Note over Program: Top node equals the root in the wallet key,<br/>request number is current, not expired
    Program->>Recipient: Exactly the signed amount
    Program-->>CLI: Receipt deposit back to the fee key
```

No account stores the 7,856-byte signature. It crosses in the data of three
transactions, and the program keeps 93 bytes of verification state between
them. The request number advances in the same instruction as the payment, so a
settled request cannot be replayed. The full rules are in the
[authorization contract](DESIGN.md).

## Use it on devnet

`basalt` is one executable: nothing else to install, no Python, no OpenSSL.

```sh
curl -fsSL https://raw.githubusercontent.com/QuantuLabs/basalt/main/scripts/install.sh | sh
```

Windows, checksums and the release files are in the [install guide](docs/INSTALL.md).
Or build it yourself with Rust:

```sh
git clone https://github.com/QuantuLabs/basalt.git
cd basalt/cli
cargo build --release --locked -p basalt   # binary at cli/target/release/basalt
```

`basalt` alone opens the wallet (on first start it creates `~/.basalt/key.pem` and a fee key):

```text
  Basalt                                  devnet · test SOL only
  ──────────────────────────────────────────────────────────────
  Address   qb1LqgUyqoLyRihp99Vd5AApdxh9AetL9WaG8ghV3sq

  SOL       1.25

  1 Send  2 Receive  3 Refresh  4 More  q Quit
```

The same from the command line:

```sh
basalt send 0.5 SOL RECIPIENT             # SOL
basalt address                            # the wallet address and the fee address
basalt assets                             # after funding both addresses with devnet SOL
basalt send RECIPIENT 2.5 --token MINT    # SPL Token or Token-2022, NFTs included
basalt send RECIPIENT --asset ASSET       # Metaplex Core asset
```

The Python client in `client/` is the reference implementation the tests
compare the executable against; it needs Python 3.12 and OpenSSL 3.5 or later
with SLH-DSA-SHA2-128s.

- **Receiving** needs no Basalt instruction. Send SOL to the wallet address.
  Tokens go to the wallet's associated token account and Core assets name the
  wallet as owner. Some tools ask before sending tokens to a program address:
  with `spl-token transfer`, add `--allow-non-system-account-recipient`.
- **Sending** shows the fees and the temporary deposit, then asks. `--yes`
  skips the question.
- **`~/.basalt/key.pem` is the wallet.** Back it up before receiving funds:
  it is the only way in.
- The fee key is an ordinary Solana key. It pays the fees and the deposit of
  each send. `basalt send fees 0.01` refills it from the wallet.

Devnet program: [`ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u`](https://explorer.solana.com/address/ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u?cluster=devnet),
ELF SHA-256 `1ca2923c223d6b7d457905085c6debaff00f5afaee484e5956bf736595f7f545`,
37,312 bytes. Other commands: `plan` and `claim` for ordered payments signed
once, `reclaim` after an interrupted send, `close-token`, `sign` for an offline
signature. The [local guide](docs/LOCALNET.md) runs everything on your own
validator.

## Measured

A send is three transactions with one fee-key signature each, sent back to
back.

| Action, local validator | Bytes | Compute units | Fees |
| --- | ---: | ---: | ---: |
| First SOL send, opens the wallet | 3,491 + 3,753 + 1,760 | 363,036 | 15,000 lamports |
| Later SOL send | 3,387 + 3,753 + 1,760 | 366,198 | 15,000 lamports |
| SPL token to an existing account | 3,387 + 3,753 + 1,973 | 348,722 | 15,000 lamports |
| Token-2022 to a new account | 3,387 + 3,753 + 1,973 | 395,739 | 15,000 lamports |
| Metaplex Core asset | 3,387 + 3,753 + 1,862 | 351,583 | 15,000 lamports |
| Payment of a plan signed earlier | 297 | 2,645 | 5,000 lamports |

During a send the receipt holds a deposit, 569,075 lamports on devnet,
returned when the third transaction succeeds. Compute units vary with the
signature: 334,273 to 357,095 for the SOL sends measured on devnet.

| Where | To confirmation | To finalization |
| --- | ---: | ---: |
| Local validator, slots of about 240 ms, ten SOL sends | 0.51 s median | 8.1 s for the first send |
| Devnet, public RPC, six SOL sends | 1.70 s median (1.46 to 1.77) | 1.77 s median (1.52 to 1.83) |

Each time is the whole command: reads, signing, three sends, then the wait.

Also sent from the devnet wallet: Metaplex NFTs (Token Metadata with a master
edition, Core assets alone, in a collection, with royalties and with a
transfer delegate), Token-2022 tokens and NFTs, plain and with a transfer fee,
a payment plan with its replacement and cancellation, an interrupted send
resumed and one reclaimed, empty token accounts closed, and a call with 48
accounts. A frozen token account, a frozen Core asset and a token with an
active transfer hook are refused before any fee. On the local validator, a Metaplex NFT that
is a verified member of a collection and a printed edition left the wallet as
well. Records: [local validator](demo/localnet.json),
[devnet](demo/devnet.json), and the [program test suite](demo/measurements.jsonl)
with the cost of each instruction.

## For other programs

A program accepts a Basalt signature by reading a verified receipt, with no
call into Basalt: 203 compute units in the example. The
[integration guide](docs/INTEGRATION.md) gives the layout, the checklist and a
working [example](examples/session) that opens a trading session.

## What is checked

- **Lean 4, on the Rust that ships.** The wallet decisions, message encoders
  and vault codec ([core](core/src/lib.rs)) and the verifier with its receipt
  ([slh](slh/src/lib.rs)) are extracted with Aeneas. The extracted `verify`
  returns the result of FIPS 205 SHA2-128s verification for every key,
  signature, context up to 255 bytes and message up to 256 bytes, and every
  split of the seven layers into consecutive groups gives the same result as
  the whole signature. A verified receipt reached through the program's steps
  implies a valid signature for its key, context and message.
  [Verifier theorems](slh/proofs/THEOREMS.md) and
  [assumptions](slh/proofs/TRUST.md).
- **Account level.** A Lean model of the eight instructions calls those
  extracted functions: an existing vault changes its data, pays or lends its
  signature only under a receipt for exactly that request, or a plan link it
  stored.
  [Wallet theorems](proofs/THEOREMS.md) and [assumptions](proofs/TRUST.md).
- **No shortcuts.** 6,573 declarations, each audited down to the kernel for
  the three standard axioms. `bash proofs/scripts/check.sh` re-extracts the
  Rust, rebuilds everything and prints the count for each module
  ([how](proofs/CHECKING.md)).
- **Tests.** 351 program cases in LiteSVM, counted by `scripts/demo.sh`, 239
  finalized transactions on a local validator, signatures made by OpenSSL in
  every grouping of layers, and 200,000 verdicts compared with an independent
  C implementation by `pqs/tests/differential.py`.

## Scope

- **Devnet.** The program stays upgradeable until its final release, which
  removes the upgrade authority.
- **Assets.** SOL, SPL Token and Token-2022 tokens, Metaplex NFTs and Core
  assets. Programmable NFTs, compressed NFTs and tokens with an active transfer
  hook need calls the client does not build yet.
- **Token rules.** A delegate, a freeze authority or a Core plugin set on a
  token keeps the powers its program gives it.
- **Signatures.** Withdrawals are authorized with SLH-DSA-SHA2-128s, NIST
  security category 1. Fees and consensus use Solana's Ed25519.

Licensed under [Apache 2.0](LICENSE).
