# Wallet trust boundary

## Scope and correspondence

The wallet model covers the decisions, message encodings and vault codec in
`core/src/lib.rs`, the instruction handlers in `program/src/entry.rs`, and the linked
verifier in `slh/src`. The public core functions return on their Rust input types.
A domain refusal is a normal return.

`Basalt.EntryLedger.handler_results` identifies the results of all eight translated
handlers under `Basalt.EntryLedger.runtime`. For every representable account slice and
instruction slice, `Basalt.EntryLedger.raw_eq_dispatch` equates the translated entry
with `Basalt.Shell.dispatch`, including the refusal class or the entire successful
exit ledger. Both sides use the same world, ledger, slot and permitted callee oracle.
Applying this equality to a deployed program requires the source, adapter and runtime
correspondences. [Deployment boundary](../proofs-runtime/TRUST.md#deployment-boundary)

## Finite account model

The ledger assigns a distinct address to each of finitely many cells. A cell contains
its owner, lamports, logical data and executable flag. An instruction reference selects
a cell and supplies signer and writable flags for this invocation. The entry checks the
account count and rejects duplicate addresses before reading the opcode. `commit` rolls
back a failed instruction's application-account effects. Fees, logs, compute and earlier
transactions have separate effects. [Runtime inputs](../proofs-runtime/TRUST.md#accounts-and-runtime-inputs)

Rent is represented by an optional Rent read and an optional SDK minimum for each length.
The extracted helper checks that (128 + length) times the reported rate fits in a u64 before
querying that minimum. A failed read, overflowing product or unavailable minimum gives zero.
`Basalt.EntryLedger.rent_floor_result` proves correspondence with `World.rent` when
128 + the represented length fits in a u64. The failure and success corollaries state each
branch explicitly. The payment theorems use this effective floor and prove the vault remains alive when it is zero.

The ledger can retain zero-lamport cells. Initialization tops up the vault by the
saturating difference between `max 1 (rent 81)` and its current balance, calls signed
Allocate and Assign, then checks the owner, length and balance before writing the
enrollment bytes. Its direct admission checks require the payer to sign, payer and vault
writability, System-program address identity, and System ownership with empty vault data.
They do not require a readonly System reference or a separate executable-flag precheck.
The successful modeled System allocation retains its own nonexecutable-account contract.
`Basalt.EntryLedger.initialize_rent_floor` identifies the translated
floor. After successful enrollment, `Basalt.Shell.Initialized.vault_persists` proves
that the vault stays positive, Basalt-owned and decodable with the enrolled key through
every finite sequence of committed wallet dispatches and modeled System allocations,
including when initial balance and rent are both zero. Bank
presence also depends on the bank's save rule. [Bank storage](../proofs-runtime/TRUST.md#bank-storage)

Reachability starts with no Basalt-owned accounts and includes committed instructions,
refusals and external System allocation and assignment. That external step produces
zero-filled data on an empty, nonexecutable System account and overapproximates signer,
funding and rent eligibility. In the nominal receipt fixture, the allocated account
already covers its modeled rent minimum.
An account-level vault is Basalt-owned and decodes as a vault. Other owners may store
the same public-format bytes. Incoming transfers may credit vaults and receipts.
Receipt isolation protects verification bytes, ownership and the prescribed close
refund. Using a PDA as sponsor requires effective signer provenance for this
invocation. The deriving program must supply the PDA signer authority, and each
intervening call must be permitted to pass that privilege.
[Invocation privileges](../proofs-runtime/TRUST.md#deployment-boundary)

`Basalt.Sequence` models four core wallet operations on one vault and finitely many
recipients with distinct addresses separate from the vault. Its caller supplies the
hash and verification functions. `Basalt.Sequence.runs_total` preserves the projected balance
before external CPI effects. Rent safety and positive balance each propagate from the
corresponding initial condition. Unsolicited deposits,
fees, initialization, buffers, account validation, hashing syscalls and runtime
rollback lie outside this projection.

## Linked receipts and cryptographic interpretation

`Crypto.start` and `step` require a 93-byte input on every successful result. The linked
implementation discharges these fields from the actual verifier guards. These input facts
are distinct from the successful-output lengths in `ReceiptLayout`.
`Crypto.start`, `step`, `proves` and `binding` represent the calls in `slh/src/receipt.rs`.
`ReceiptReach` records successful start and step calls. `ReceiptLayout` fixes the
length of successful and accepting receipts at 93 bytes, gives at most one accepted
binding for each state and key, and rules out accepting or advancing a blank receipt.
Binding hashes the framed input for contexts of at most 255 bytes and messages of
at most 256 bytes. The link checks platform slice lengths and preserves the three
verifier faults. `Basalt.EntryLedger.receipt_fault_result` maps State, Input and
Signature to `InvalidAccountData`, `InvalidInstructionData` and custom 1, respectively.

`ReceiptSound` requires an accepting, reachable receipt to have a context, message
and signature valid for the recorded key and binding. Under a shared `Slh.HashModel`,
`Basalt.Link.linked_receipt_layout` and `Basalt.Link.linked_receipt_sound` establish
these contracts for the linked calls. For the accepted key and binding,
`Slh.Correctness.receipt_sound` supplies a context and message with that binding
and a successful start and consecutive step history ending at the receipt. The
head and group bytes in that history assemble a signature that verifies under the key.
`Slh.Whole.verify_eq_spec` equates whole verification with `Slh.Spec.slhVerify` for
typed keys and signatures and arbitrary context and message slices under that hash
function. Identification of the mathematical specification with pure SLH-DSA-SHA2-128s
in FIPS 205, subject to the 256-byte message cap, is an external assumption.

`Basalt.EntryLedger.linked_raw_authorization` applies these contracts to a successful
non-init instruction on a reachable linked ledger. A change to a decoded Basalt-owned
vault’s bytes, a debit, or a signer grant identifies that vault as active and establishes
the authority for the original opcode and fields. A signer grant is an invoked execute
entry requesting a signer bit that its outer reference lacks. The call’s privilege
bound identifies the active vault from that entry. For withdrawal, authorization and execute,
`Basalt.Shell.Success.authority` additionally requires the acting sponsor’s signer bit and
gives canonical request bytes including that sponsor’s address and either a wallet-context
signature for their digest or evidence of a collision between distinct framed inputs. For
a claim, the stored head is nonzero and equals the canonical payment hash at the loaded expiry.

The signed labels Basalt/withdraw/3, Basalt/plan/3 and Basalt/execute/3 identify
a 233-byte withdrawal, a 221-byte plan and a 225-byte execute header. The unsigned
Basalt/pay/2 link occupies 228 bytes. For parsed execute requests, equal complete
preimages determine the signed count, every resolved 32-byte address and requested
flag byte in order, and the trailing call data. Each signed request includes the sponsor address
immediately after the four-field scope. In the three-account withdrawal the signing
recipient is the sponsor. The four-account form has a separate sponsor. Authorization
uses the signing third account and execute uses the signing fourth account. Identifying
that signer with the transaction fee payer requires separate evidence. The raw three-account
result proves equal sponsor credit and vault debit and preserves every other cell.
Different sponsor addresses produce different canonical request bytes. For a fixed key
and receipt, acceptance under both sponsors requires one of the two stated hash collisions.
Identifying an independently supplied request with the authorized bytes requires
excluding both a collision in the wallet-context framing and a collision between
distinct requests with the same digest.

Close accepts raw seeds of zero through 32 bytes. It checks the sponsor signature,
the derived target address, Basalt ownership and both writable roles. It rejects a
target of length 81 or 121 whose first eight bytes equal the wallet magic before
refunding the sponsor. Close preserves every decodable wallet's owner and bytes.
Such a wallet can receive the refund as sponsor. Every other decodable wallet
retains its complete cell. Begin and
advance parse a 16-byte seed and their successful verifier calls require a 93-byte input.
The shared receipt-input theorem establishes ownership. The refund and complete-cell
equations retain their participant-distinctness conditions.

One hash parameter covers the request digest, FIPS binding and seeded receipt address.
The collision alternatives exhibit distinct inputs with equal digests. Treating such
a collision as computationally infeasible relies on SHA-256 collision resistance.
Inferring signing-key control from signature validity relies on SLH-DSA unforgeability.
The verified binding concerns the accepting receipt and its request. Claiming a unique
message for an independently reprocessed raw signature requires an additional
cryptographic assumption. `Basalt.Link.fips_sha256_receipt_sound` specializes receipt
soundness to `Slh.Sha256.hash`. [Hash implementation](../proofs-runtime/TRUST.md#primitives-and-pda)

## PDA and callee contracts

The Shell world supplies `World.findPda` as a function of the program id, domain
and key. Its runtime interpretation searches the `quantu-keep-v1`, domain and
key seeds under that program id. `World.derivePda` uses a supplied bump,
including the bump stored in a vault.
`Canonical` requires the returned bump to derive the returned address and to be the
greatest successful bump. `PdaUniqueAt` separately assumes that only one successful
program/domain/key/bump tuple derives a given address. Only the independent seed-tuple
comparison uses this assumption. Account effects and signature scope use explicit address
comparisons. [Runtime PDA search](../proofs-runtime/TRUST.md#primitives-and-pda)

Execute passes the target, ordered account references and flags, call bytes and vault
PDA seeds to an arbitrary callee relation. Its oracle may return a permitted successor
or a runtime error. `Permitted` requires signer and writable privilege bounds, valid
vault PDA derivation, changes confined to writable passed accounts and conservation
of total lamports. Vault loading checks Basalt ownership, vault decoding and PDA derivation. Execute checks that
the target differs from the Basalt program and that the sponsor signed. Runtime invocation
checks determine whether the target can be called. For such a call,
every Basalt-owned account must retain its owner and bytes and may only gain or keep
lamports. An account newly assigned to Basalt must contain zero-filled data. Other
accounts may change within the same privilege, write and balance constraints. These
conditions cover nested calls. `Basalt.Shell.Executed.owned_nondecrease` uses the callee
contract. `Basalt.Shell.Executed.nondecrease` independently obtains the vault balance
bound from the successful post-call `held` check. [Runtime CPI and re-entry](../proofs-runtime/TRUST.md#deployment-boundary)

[Wallet theorem index](THEOREMS.md) · [Reproduction and dependencies](CHECKING.md)
