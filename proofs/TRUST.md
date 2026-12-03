# Scope and assumptions

The Lean kernel checks properties of the functions generated from `core/src/lib.rs`. A Rust business refusal is an ordinary value inside the outer Aeneas result. Totality means that the outer result returns a value for every input of the public function. Private index and copy helpers are checked under the bounds supplied by their callers.

## Assumptions

| Subject | Assumption used to interpret the core results |
| --- | --- |
| SLH-DSA | SLH-DSA-SHA2-128s is existentially unforgeable under chosen-message attack. The verifier supplies its answer for the enrolled public key, the message digest and the wallet context. The cryptographic implementation and its FIPS 205 equivalence are outside the extraction. |
| SHA-256 | SHA-256 is collision resistant. The shell's hash calls and Solana SHA-256 syscall compute the specified digest over the provided bytes. The payment theorem gives an explicit alternative of field equality or two distinct preimages with equal hashes and requires no hash axiom in Lean. |
| Solana runtime | The runtime supplies account data, balances, rent and the slot, enforces ownership, signer/writable privileges and CPI rules, and rolls back a failed instruction atomically. |
| Rust translation | The pinned Charon and Aeneas versions translate the Rust source with its semantics. The Aeneas backend models the Rust primitives used here, including slices, checked arithmetic, loops and endian conversions. |

Lean uses the compiler and kernel pinned by `lean-toolchain` and the library sources pinned by the Lake manifest. The declaration gate checks transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. Cryptographic and runtime assumptions above describe deployment. Hash and verifier functions are explicit parameters in the sequence proofs.

## Program shell

- Instruction dispatch, instruction-data parsing, account selection and checks of owner, length, executable status, signer and writable flags, duplicate addresses and PDA derivations belong to the shell.
- The shell initializes and allocates the vault, writes its identity, borrows the account's data as the vault byte slice, passes it to the core and applies the returned bytes and balances. The extracted `decode` and `encode` cover parsing and updating that supplied slice. Rent and lamports come from outside its byte format.
- The shell selects the wallet scope and context, calls the hash and signature verifier, and passes the resulting Boolean or payment link to the decision functions. The execute account-address/flag suffix and CPI data are assembled in the shell.
- The shell propagates refusals, authorizes the buffer account, writes a checked fragment range, closes the buffer and credits the sponsor. `write_range` proves numerical bounds and `refund` proves the balance arithmetic.
- The signed CPI uses the actual target, account list and PDA signer seeds. The shell obtains pre- and post-CPI balances and applies `held`. The external callee, token movements and runtime rollback are outside the core.

The sequence ledger contains one vault and finitely many distinct recipient addresses. It models the four wallet decisions, including refusals. Its conservation theorem concerns the balances returned by those decisions. System deposits, external CPI credits, transaction fees, initialization and account closure are outside that ledger. Replay statements concern one vault lineage and the nonce carried in the original request.

The property and witness index is in [THEOREMS.md](THEOREMS.md). Tool versions, downloads and verification commands are in [CHECKING.md](CHECKING.md).
