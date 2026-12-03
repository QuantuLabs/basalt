# Basalt

**A Solana wallet whose withdrawals need a post-quantum signature.** A Basalt
wallet is a program-derived address that obeys one SLH-DSA-SHA2-128s key
(NIST FIPS 205, hash-based). SOL, tokens and NFTs arrive by ordinary transfers.
They leave only under a signature from that key, checked onchain by one
program. The Ed25519 key that pays the fees only carries the request: it cannot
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
    Note over Program: Top node equals the wallet key,<br/>request number is current, not expired
    Program->>Recipient: Exactly the signed amount
    Program-->>CLI: Receipt deposit back to the fee key
```

The 7,856-byte signature is never stored. It crosses in the data of three
transactions, and the program keeps 93 bytes of verification state between
them. The request number advances in the same instruction as the payment, so a
settled request cannot be replayed. The full rules are in the
[authorization contract](DESIGN.md).

## Use it on devnet

You need Python 3.12 and OpenSSL 3.5 or later with SLH-DSA-SHA2-128s. Set
`PQS_OPENSSL` to the OpenSSL executable if it is not the default one.

```sh
python3.12 -m pip install -r client/requirements.txt
./basalt new                              # creates ~/.basalt/key.pem and a fee key, prints both addresses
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

Every send is three transactions with one fee-key signature each. The client
sends them back to back.

| Action, local validator | Bytes | Compute units | Fees |
| --- | ---: | ---: | ---: |
| First SOL send, opens the wallet | 3,491 + 3,753 + 1,760 | 352,318 | 15,000 lamports |
| Later SOL send | 3,387 + 3,753 + 1,760 | 354,809 | 15,000 lamports |
| SPL token to an existing account | 3,387 + 3,753 + 1,866 | 361,339 | 15,000 lamports |
| Token-2022 to a new account | 3,387 + 3,753 + 1,973 | 370,193 | 15,000 lamports |
| Metaplex Core asset | 3,387 + 3,753 + 1,862 | 373,221 | 15,000 lamports |
| Payment of a plan signed earlier | 297 | 2,644 | 5,000 lamports |

During a send the receipt holds the rent minimum of 93 bytes, returned in the
third transaction: 569,075 lamports on devnet. Compute units vary by a few
percent with the signature.

| Where | To confirmation | To finalization |
| --- | ---: | ---: |
| Local validator, slots of about 240 ms, ten SOL sends | 0.53 s median | 8.9 s for the first send |
| Devnet, public RPC, six SOL sends | 1.84 s median (1.55 to 2.13) | 1.91 s median (1.62 to 2.20) |

Each time is the whole command: reads, signing, three sends, then the wait. On
devnet the three transactions of every measured send landed in order in one
block or two consecutive ones, and no step had to be sent again. A Metaplex
NFT (Token Metadata, master edition) and a Metaplex Core asset left the devnet
wallet the same way, for 348,989 and 364,063 compute units. Records:
[local validator](demo/localnet.json), [devnet](demo/devnet.json), and the
[program test suite](demo/measurements.jsonl) with the cost of each
instruction.

## For other programs

A program accepts a Basalt signature by reading a verified receipt: an owner
check, a length check and three comparisons, 203 compute units, no call into
Basalt. The [integration guide](docs/INTEGRATION.md) gives the layout, the
checklist and a working [example](examples/session).

## What is checked

- **Lean 4, on the Rust that ships.** The wallet decisions, message encoders
  and vault codec ([core](core/src/lib.rs)) and the verifier with its receipt
  ([slh](slh/src/lib.rs)) are extracted with Aeneas. The extracted `verify`
  returns the result of FIPS 205 verification on every input, and any grouping
  of the seven layers gives the same result as the whole signature. A verified
  receipt implies a valid signature for its key, context and message.
  [Verifier theorems](slh/proofs/THEOREMS.md) and
  [assumptions](slh/proofs/TRUST.md).
- **Account level.** A Lean model of the eight instructions calls those
  extracted functions: an existing vault changes, pays or lends its signature
  only under a receipt for exactly that request, or a plan link it stored.
  [Wallet theorems](proofs/THEOREMS.md) and [assumptions](proofs/TRUST.md).
- **No shortcuts.** 6,574 declarations, each audited down to the kernel for
  the three standard axioms. `bash proofs/scripts/check.sh` re-extracts the
  Rust and rebuilds everything ([how](proofs/CHECKING.md)).
- **Tests.** 351 program cases in LiteSVM, 189 finalized transactions on a
  local validator, signatures made by OpenSSL in every grouping of layers, and
  200,000 verdicts compared with an independent C implementation.

The proofs assume SHA-256 as computed by the Solana syscall, the Rust-to-Lean
translation, the compilation to SBF and the Solana runtime. The account model
is compared with the Pinocchio entry code by reading.

## Limits

- **Alpha, devnet only.** The program is upgradeable by its deployer: that
  authority can change the rules. Use test funds.
- **One key.** Losing it loses the wallet. A stolen key spends it.
- **Category 1.** SLH-DSA-SHA2-128s is the smallest FIPS 205 parameter set.
  Basalt is not a FIPS-validated module.
- **Tokens keep their own rules.** A token delegate, a freeze authority, a
  Token-2022 permanent delegate or a Core plugin keeps the powers its program
  gives it.
- **Not sent yet.** Programmable NFTs, compressed NFTs and Token-2022 tokens
  with a transfer hook need calls this client does not build.
- **The chain itself.** Solana validators and fee payers sign with Ed25519.
  Basalt protects the authorization of what leaves a wallet, not the network.

Licensed under [Apache 2.0](LICENSE).
