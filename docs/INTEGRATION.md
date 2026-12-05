# Integrating Basalt receipts

An onchain program can check whether an SLH-DSA-SHA2-128s key signed a context and message by reading a 93-byte account owned by Basalt. The check requires no CPI. Basalt attests to the key, context and message. The integrating program defines and enforces the authorized accounts, action, nonce and expiry.

## Receipt layout

| Byte offset | Size | Field |
| ---: | ---: | --- |
| 0 | 1 | Stage. 0 is blank, 1–7 are in progress, and 8 is verified. |
| 1 | 32 | SLH-DSA public key |
| 33 | 32 | Binding: SHA-256 of `0x00 ∥ len(context) ∥ context ∥ message` |
| 65 | 16 | Verification node |
| 81 | 8 | Tree index, little-endian |
| 89 | 4 | Leaf index, little-endian |

## Produce the receipt

The owner signs the application message in pure SLH-DSA-SHA2-128s mode with the application's FIPS 205 context. The 7,856-byte signature travels in instruction data as a 2,928-byte head and seven 704-byte layers.

The sponsor uses System `CreateAccountWithSeed` with itself as payer and base, a 16-byte seed, the pinned Basalt program as owner, and space for 93 bytes. `begin`, `advance` and `close` take the signing sponsor followed by the writable receipt. The System route needs the 16 seed bytes to be valid UTF-8. `close` also requires the sponsor to be writable.

| Opcode | Data after the opcode |
| --- | --- |
| 5 `begin` | Seed (16 bytes), public key (32), signature head (2,928), context length (one byte), context, message (0–256 bytes) |
| 6 `advance` | Seed (16 bytes), one or more consecutive whole layers |
| 7 `close` | Seed (0 to 32 bytes) |

`begin` sets stage 1. `advance` sets stage 8 when the seventh layer produces the public root. The final transaction can call the integrating program immediately after verification and then return the receipt deposit to the sponsor with `close`.

The [LiteSVM test](../examples/session/tests/session.rs) sends three V1 transactions with one sponsor signature each. The figures below come from that test and move by a few percent with the signature.

| Transaction | Instructions in order | Bytes | CU | Fee (lamports) |
| --- | --- | ---: | ---: | ---: |
| 1 | Create receipt, `begin` | 3,389 | 35,352 | 5,000 |
| 2 | `advance` five layers | 3,753 | 236,168 | 5,000 |
| 3 | `advance` two layers, `open`, `close` | 1,849 | 94,754 | 5,000 |

Transaction 1 deposits 1,122,680 lamports for the receipt at the test rate of 5,080 lamports per byte. Transaction 3 returns the full deposit. At 6,960 lamports per byte, the deposit and refund are both 1,538,160 lamports, including the 128-byte account overhead. The 89-byte session holds a separate 1,102,360 lamports at the test rate. Simulate each transaction to choose its compute-unit limit.

## Bind the action

Encode the signed message unambiguously and check it against the actual instruction.

- Action and format version select the intended operation and encoding.
- Cluster domain scopes the authorization to one cluster.
- Integrating program ID scopes the authorization to one program.
- Relevant account addresses and roles fix the authorities, state and destination.
- Action fields fix the requested terms, such as the session key and expiry.
- Nonce permits one use. Check and consume it in the same instruction as the action.
- Expiry limits when the action can execute. Check it against the current slot.
- The key that presents the action, checked as a signer of the acting instruction, so that a copy of the signature serves no one else.

Basalt's own wallet requests do this: each names the fee key that must sign the transaction that acts on it. A relay gives its fee address to the signer, who passes it to `basalt sign --sponsor ADDRESS`, and signs the acting transaction with that key. The command-line clients keep a pending send file beside the wallet key of each command and wait on it before they sign again (see the [local guide](LOCALNET.md)); a program that calls the client functions as a library keeps none and tracks its own sends in flight.

Use the integrating program's own FIPS 205 context string on both the signing and receipt-checking sides. The example uses `Example/session/1`. Reserve `Basalt/wallet/2` for wallet operations.

## Check the receipt

Pin the cluster's Basalt program ID. Pass the receipt as a read-only account meta and check the owner, exact length, verified stage, key and binding. Check it in the instruction that performs the action: a receipt is not consumed by being read, anyone may pass it, and its sponsor may restart or close it afterwards.

The function below comes from the [Pinocchio example](../examples/session/src/lib.rs). `BASALT_ID` is the example's fixture ID. The check used 203 CU in an instrumented run of the example after subtracting the meter overhead.

```rust
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};
use solana_sha256_hasher::hashv;

const BASALT_ID: Address = Address::new_from_array([0x60; 32]);
const CONTEXT: &[u8] = b"Example/session/1";

fn check_receipt(receipt: &AccountView, owner: &[u8; 32], message: &[u8; 32]) -> ProgramResult {
    if !receipt.owned_by(&BASALT_ID) || receipt.data_len() != 93 {
        return Err(ProgramError::Custom(1));
    }
    let state = receipt.try_borrow()?;
    let binding = hashv(&[&[0, CONTEXT.len() as u8], CONTEXT, message]);
    if state[0] != 8 || &state[1..33] != owner || &state[33..65] != binding.as_ref() {
        return Err(ProgramError::Custom(1));
    }
    Ok(())
}
```

## Use a session for frequent actions

An exchange program can accept one SLH-DSA signature to open a bounded trading session. In the example, `open` (opcode 0) takes the writable session PDA, writable signing payer, receipt and System program. The PDA seeds are `["session", owner_pq_key, session_ed25519_key]`. Its instruction data after the opcode consists of the owner key, session key, expiry slot and nonce. Both integers are little-endian u64.

```text
message = SHA-256("Example/session/1" ∥ cluster_domain[32] ∥ program_id ∥ session_pda
    ∥ owner_pq_key ∥ session_ed25519_key ∥ expiry_slot ∥ nonce)
```

`open` used 6,778 CU including PDA creation. The session PDA starts with nonce zero and advances it on each successful `open`. The stored counter persists across expiry and renewals. `act` (opcode 1) takes the writable session PDA and the Ed25519 signer, checks the stored binding and expiry, and increments the action counter. It used 1,771 CU in a 217-byte transaction with a 5,000-lamport fee.

Require a fresh SLH-DSA signature for a withdrawal to a new destination. A sweep of funds that are already withdrawable needs no authorization signature when the exchange program enforces its own withdrawal rules and the owner's own Basalt wallet as the fixed destination.

## Run the example

With `cargo-build-sbf`, platform-tools v1.57 and the locked dependencies available, run these commands from the repository root. Set `PQS_OPENSSL` to an OpenSSL executable with SLH-DSA support.

```sh
out=$(mktemp -d)
for manifest in program/Cargo.toml examples/session/Cargo.toml; do
  CARGO_TARGET_DIR="$out/sbf-target" cargo-build-sbf --manifest-path "$manifest" \
    --tools-version v1.57 --skip-tools-install --offline --arch v3 \
    --sbf-out-dir "$out" -- --locked
done
CARGO_TARGET_DIR="$out/host-target" SBF_OUT_DIR="$out" PQS_OPENSSL="${PQS_OPENSSL:-openssl}" \
  cargo test --manifest-path examples/session/Cargo.toml --offline --locked --test session -- --nocapture
```
