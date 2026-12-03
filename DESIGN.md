# Authorization contract

The vault is a Solana PDA derived under the wallet program using
`quantu-keep-v1`, the 32-byte deployment domain and the 32-byte SLH-DSA
public key. An initializer can fund that exact vault address. The enrolled
key and domain follow from the address, so paying for initialization conveys
no withdrawal authority. The client must use the intended deployment and
program identity when deriving a deposit address.

A withdrawal signs the SHA-256 digest of these concatenated bytes, in order.

| Field | Encoding |
| --- | --- |
| Domain tag | ASCII `QuantuKeep/withdraw/1` |
| Deployment domain | 32 bytes |
| Wallet program | 32 bytes |
| Vault address | 32 bytes |
| Enrolled PQ key | 32 bytes |
| Recipient | 32 bytes |
| Pinned PQS verifier | 32 bytes |
| Amount | u64 little-endian lamports |
| Nonce | u64 little-endian |
| Expiration | u64 little-endian Solana slot |

The digest is the message to pure SLH-DSA-SHA2-128s with an empty context.
The program verifies it by CPI against the enrolled key and current nonce.
The signed amount, the recipient account, the exact vault and the
expiration are checked in that same instruction. The transfer and advance
of the nonce commit together. The suffix of the vault balance kept for rent
maintains the state even after every withdrawable lamport has been removed.

## Ordered payments

The local client builds a finite SHA-256 chain from the last payment to the
first. Each step commits to one exact payment and the 32-byte hash of its
successor. The final successor is 32 zero bytes. This state belongs to the
vault. The SLH-DSA signing key itself remains stateless.

All addresses, keys and hashes below are 32 bytes. Integers are unsigned
64-bit little-endian. The shared prefix `scope` concatenates the deployment
domain, wallet program, vault address, enrolled key and pinned verifier ID,
in that order. Tags are ASCII bytes with no terminator. The first claim
uses the authorization nonce plus one. Each successful claim advances it.

| Instruction | Signed or committed digest | Accounts in order |
| --- | --- | --- |
| Authorize, opcode 2 | `SHA256("PQS-Wallet/plan/1" ∥ scope ∥ nonce ∥ expiry ∥ head)` signed by the enrolled SLH key | Writable vault, staged signature, executable PQS |
| Pay, opcode 3 | `SHA256("PQS-Wallet/pay/1" ∥ scope ∥ recipient ∥ amount ∥ nonce ∥ expiry ∥ next)` must equal the stored head | Writable vault, writable recipient |

Instruction data for authorization is `2 ∥ nonce ∥ expiry ∥ head`. For a
claim it is `3 ∥ amount ∥ nonce ∥ next`. The program reads expiry from
vault state. A claim is valid through the signed expiry slot, inclusive.
The relayer supplies only information already fixed by the signed head.
Execution replaces the head and increments the nonce atomically with the SOL
transfer. A failed transfer leaves the claim available. Claims execute in order.

The first active plan extends the original 81-byte vault by 40 bytes after
verification. Its balance must cover the rent minimum for 121 bytes. The
new fields are the 32-byte head and an 8-byte expiry. A zero head disables
claims. A fresh owner signature can replace or cancel the plan at the current
nonce. A direct signed withdrawal clears it as part of settlement. Signed
cancellation and a pending claim compete for the same nonce. If the claim
lands first, cancellation must be signed again at the new nonce. The vault
keeps its 121-byte allocation after use.

The original PDA seed and direct-withdrawal tag identify existing vaults
independently of the client or package name.

The demo's signer-controlled byte buffer transports the 7,856-byte
signature. Its signer can write bytes and reclaim the buffer rent. The vault
accepts only a valid signature over its current intent from the enrolled PQ
key. The buffer is passed read-only to PQS during verification. The local
test fixture can write and close it in the same outer transaction.

Legacy transactions and V1 transactions both require an ordinary Solana fee
payer. V1 permits 4,096 bytes per transaction. A fresh detached signature
therefore needs staging. The final wallet withdrawal and staging refund can
use a single execution transaction once the necessary fragments are
available. [Solana V1](https://solana.com/upgrades/larger-transaction-sizes)
