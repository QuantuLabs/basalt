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
