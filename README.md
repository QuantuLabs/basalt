# Basalt

**A Solana wallet whose withdrawals need a post-quantum signature.** A Basalt
wallet is a program-derived address that obeys one SLH-DSA-SHA2-128s key
(NIST FIPS 205, hash-based). SOL, tokens and NFTs arrive by ordinary transfers.
The program lets them out only under a signature from that key, or as a
payment of a plan that key signed. The Ed25519 key that pays the fees only carries the request: it cannot
choose a recipient, an amount or an asset, and holding it gives no access to
the wallet.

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

You need Python 3.12 and OpenSSL 3.5 or later with SLH-DSA-SHA2-128s. Set
`PQS_OPENSSL` to the OpenSSL executable if it is not the default one.

```sh
python3.12 -m venv .venv && . .venv/bin/activate
python3 -m pip install -r client/requirements.txt
./basalt new                              # creates ~/.basalt/key.pem and a fee key, prints both addresses
./basalt address                          # shows the wallet address and the fee address
./basalt assets                           # after funding both addresses with devnet SOL
./basalt send RECIPIENT 0.01              # SOL
./basalt send RECIPIENT 2.5 --token MINT  # SPL Token or Token-2022, NFTs included
./basalt send RECIPIENT --asset ASSET     # Metaplex Core asset
```

- **Receiving** needs no Basalt instruction. Send SOL to the wallet address.
  Tokens go to the wallet's associated token account and Core assets name the
  wallet as owner. Some tools ask before sending tokens to a program address:
  with `spl-token transfer`, add `--allow-non-system-account-recipient`.
- **Sending** shows the fees and the temporary deposit, then asks. `--yes`
  skips the question.
- **`~/.basalt/key.pem` is the wallet.** Back it up before receiving funds.
  There is no recovery and no key rotation.
- The fee key is an ordinary Solana key. It pays the fees and the deposit of
  each send.

Devnet program: [`ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u`](https://explorer.solana.com/address/ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u?cluster=devnet),
ELF SHA-256 `8dd7dfa73ade498fbc63d293c236691998025d86c2fc4a2a7b6e516ae633a9a4`,
38,528 bytes. Other commands: `plan` and `claim` for ordered payments signed
once, `reclaim` after an interrupted send, `close-token`, `sign` for an offline
signature. The [local guide](docs/LOCALNET.md) runs everything on your own
validator.

## Measured

A send is three transactions with one fee-key signature each, sent back to
back. With a priority fee, or when it resumes an interrupted send, the client
waits for each step. A step that fails is signed and sent again.

| Action, local validator | Bytes | Compute units | Fees |
| --- | ---: | ---: | ---: |
| First SOL send, opens the wallet | 3,491 + 3,753 + 1,760 | 347,820 | 15,000 lamports |
| Later SOL send | 3,387 + 3,753 + 1,760 | 345,689 | 15,000 lamports |
| SPL token to an existing account | 3,387 + 3,753 + 1,973 | 347,575 | 15,000 lamports |
| Token-2022 to a new account | 3,387 + 3,753 + 1,973 | 358,823 | 15,000 lamports |
| Metaplex Core asset | 3,387 + 3,753 + 1,862 | 375,453 | 15,000 lamports |
| Payment of a plan signed earlier | 297 | 2,644 | 5,000 lamports |

During a send the receipt holds the rent minimum of 93 bytes, returned when
the third transaction succeeds: 569,075 lamports on devnet. Compute units vary
with the signature: 343,442 to 373,040 for the SOL sends measured on devnet.

| Where | To confirmation | To finalization |
| --- | ---: | ---: |
| Local validator, slots of about 240 ms, ten SOL sends | 0.58 s median | 9.5 s for the first send |
| Devnet, public RPC, six SOL sends | 1.75 s median (1.44 to 1.79) | 1.80 s median (1.51 to 1.85) |

Each time is the whole command: reads, signing, three sends, then the wait. On
devnet the three transactions of each of these sends landed in order in one
block or two consecutive ones, and no step had to be signed again.

NFTs left the devnet wallet the same way: a Metaplex NFT (Token Metadata,
master edition), a Metaplex Core asset alone and one in a collection, and a
Token-2022 NFT that carries its metadata, for 350,129 to 371,819 compute
units. Three commands took 1.7 to 4.4 s and one took 10.7 s.
On the local validator, a Metaplex NFT that is a verified member of a
collection and a printed edition left the wallet as well.

The other paths ran on devnet as well: SOL to the fee address, to a new
address and with a priority fee; Token-2022 tokens, plain and with a transfer
fee; Core assets with royalties and with a transfer delegate; a plan of two
payments, its replacement and its cancellation; a send stopped after its
first step, reclaimed, then one resumed on its receipt; closing empty token
accounts; a call with 32 accounts. In one of these runs the third step landed
before the second and was signed again, for one more fee. Refused before any
fee: a frozen token account, a frozen Core asset, a transfer-hook token and a
payment too small to open a new address. Records:
[local validator](demo/localnet.json), [devnet](demo/devnet.json), and the
[program test suite](demo/measurements.jsonl) with the cost of each
instruction.

## For other programs

A program accepts a Basalt signature by reading a verified receipt: an owner
check, a length check, the hash of its own message and three comparisons, with
no call into Basalt. The check took 203 compute units in an instrumented run of the example. The [integration guide](docs/INTEGRATION.md) gives the layout, the
checklist and a working [example](examples/session).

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

The proofs assume SHA-256 as computed by the Solana syscall, the Rust-to-Lean
translation, the compilation to SBF and the Solana runtime. The security of
SLH-DSA and the collision resistance of SHA-256 are cryptographic assumptions,
and the Lean transcription of FIPS 205 is read against the standard. The
account model is compared with the Pinocchio entry code by reading.

## Limits

- **Alpha, devnet only.** The program is upgradeable by its deployer: that
  authority can change the rules. Use test funds.
- **One key.** Losing it loses the wallet. A stolen key spends it.
- **Category 1.** SLH-DSA-SHA2-128s is the smallest FIPS 205 parameter set.
  Basalt is not a FIPS-validated module.
- **Tokens keep their own rules.** A token delegate, a freeze authority, a
  Token-2022 permanent delegate or a Core plugin keeps the powers its program
  gives it.
- **Not sent yet.** Programmable NFTs (kept in a frozen account), compressed
  NFTs and Token-2022 tokens with a transfer hook need calls this client does
  not build.
- **The chain itself.** Solana validators and fee payers sign with Ed25519.
  Basalt protects the authorization of what leaves a wallet, not the network.

Licensed under [Apache 2.0](LICENSE).
