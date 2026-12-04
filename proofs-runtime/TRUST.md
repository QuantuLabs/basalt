# Runtime trust boundary

## Deployment boundary

The bridge uses 39 pinned runtime modules, including `Solanalib.Runtime`, at revision
`8f3f5c6dcf4de6e175fecaefe6d589bdeb0b047e`. The logical foundations are `propext`,
`Classical.choice` and `Quot.sound`.

Source correspondence assumes that the translation of Rust through LLBC, its library
models and backend semantics faithfully represent `core/src/lib.rs`, `program/src/entry.rs`
and `slh/src`, including reachable private callees and byte layouts. Reused compiled
proofs and dependencies must correspond to those pinned sources and logical foundations.
Compilation to SBF and execution of that output are external assumptions.

The Pinocchio entry in `program/src/adapter.rs` must call `entry::dispatch`. The loader
must supply ordered account views, duplicate markers, the program id and instruction
bytes. The adapter, SDK views and deployed entry must implement the account, borrow,
sysvar, PDA, hash, verifier and CPI operations of `basalt.entry.Runtime`.
[Translated handler and entry equalities](../proofs/TRUST.md#scope-and-correspondence)

Application to a validator assumes that Agave implements the selected runtime profile's
dispatch, account loading, sysvars, fee and durable-nonce validation, loader synchronization,
native programs, CPI privileges, re-entry, rollback and storage rules. Re-entry into
a program already on the stack is allowed only from its own immediate frame, subject
to the remaining push checks. The transaction model takes the fee, additional loaded-size
contribution and pre-execution bank check as inputs. Signer and writable bits describe
the effective invocation frame. Message sanitization, top-level signature validation
and bank admission supply the provenance required for claims about outer signers.

## Accounts and runtime inputs

Application cells represent owner, balance, logical data and executable status.
Transaction keys supply the addresses. Successful instruction correspondence starts
from loaded accounts after fee deduction. Bank storage and rollback concern the full
runtime account records.

The wallet interpretation uses normal returns for account borrowing, validated context
access, sysvar reads, vault growth and receipt closure. Runtime failures at these
operations may refuse the instruction. An interrupted computation has refusal class
`runtime`. During initialization, an underfunded System top-up returns custom 1 with
class `funds`. [Linked verifier refusals](../proofs/TRUST.md#linked-receipts-and-cryptographic-interpretation)

Clock and rent are runtime inputs. In a coherent world with unique transaction keys
and a non-System program, `Basalt.RuntimeBridge.rent_clock` recovers the selected rent
and slot exactly when both fit below 2⁶⁴. It also identifies the cached Clock and Rent
byte prefixes and the agreement between the rent sysvar and the profile. Successful
SDK reads require their stated bounds.

## Primitives and PDA

The SHA-256 implementations in native hashing and the onchain syscall must return the
standard digest on the ordered concatenation of the supplied bytes. The runtime and
linked verifier share a hash provider. `Basalt.RuntimeBridge.linked_hash` proves that
they use the same digest on the same bytes. [Cryptographic assumptions](../proofs/TRUST.md#linked-receipts-and-cryptographic-interpretation)

PDA derivation uses the runtime's curve predicate and hashing primitives. Applying
that derivation onchain assumes the curve predicate is implemented faithfully.
`Basalt.RuntimeBridge.find_pda_canonical` proves that a successful search derives the
returned address with the greatest working bump. The search tries 255 down to 1, and
the maximality result also compares a supplied bump of zero. For unique transaction
keys and a non-System program, `Basalt.RuntimeBridge.world_canonical` supplies the wallet's
`Canonical` contract. `Basalt.RuntimeBridge.InitCpi.signer_iff` equates construction of
the signer from the exact seed group with stored-bump derivation, and
`Basalt.RuntimeBridge.InitCpi.canonical_signer` obtains that signer after a successful
canonical search. CPI preparation still requires the actual caller privileges and account
lookup. [Local seed-tuple uniqueness](../proofs/TRUST.md#pda-and-callee-contracts)

## Close and payment traces

Close, withdrawal and claim correspondence uses ABI v1 and copied account memory
(configuration L). The deployed ELF must satisfy `Basalt.RuntimeBridge.PerformsClose`
or `Basalt.RuntimeBridge.PerformsPayment` for the relevant invocation. The instruction
theorems take a supplied Shell callee and oracle. Applying them to concrete outcomes,
including nested calls, requires the wallet callee contract. [Callee contract](../proofs/TRUST.md#pda-and-callee-contracts)

`PerformsClose` constrains successful traces of the selected program after an admitted
push. It requires the accepted close inputs and the ordered stores to the sponsor
balance, receipt resize counter and receipt header. The close guard reads the free
marker. Given successful instruction execution, represented entry accounts, coherent
indices, matching program and hash, and a sponsor data length below 2⁶⁴,
`Basalt.RuntimeBridge.close_proc_instruction` derives a successful Shell dispatch,
represented post-pop accounts, conservation of loaded lamports and a touched receipt.

`PerformsPayment` specifies the distinct, ordered account roles. Each successful trace
must match the parser, vault load, verifier or message hash, decision and encoder for
that invocation. `PaymentWrites` constrains the prefix stores to leave the encoded vault
bytes and preserve the vault owner, balance and length, plus the owner, balance, length
and data of the recipient and optional receipt. The vault and recipient balance stores
follow in order. Normalized memory copies use loader store events. For unique keys,
a non-System program, represented input accounts, coherent indices and rent below 2⁶⁴
at the entry vault length, `Basalt.RuntimeBridge.payment_proc_instruction` derives from
successful execution a matching Shell dispatch, represented post-pop accounts and a
positive, rent-covered vault. The runtime model executes the stores, checks the account
setters and reads the buffers back through the loader.

## Authorization and sponsored receipts

The compiled SDK and selected program must meet the copied ABI-v1 event contract
`Basalt.RuntimeBridge.UpdateBytes.Emits`. Account reads use the original two frame
slots. Loads and pure syscalls carry their actual replies. Normalized source copies
issue the specified input-region stores, with optional borrow-marker writes to either
account. Event normalization and compilation to SBF remain external.

`Basalt.RuntimeBridge.Authorization.proc_instruction` uses the parser, loaded vault,
signed-message result, authorization decision and encoder observations for the bank
clock and projected ledger. The runtime checks the stores and the loader setters.
An extended result on an 81-byte entry grows to 121 bytes. Clearing a base vault
retains its allocation. The translated dispatcher returns the same updated ledger.

`Basalt.RuntimeBridge.ReceiptUpdates.begin_proc_instruction` and
`Basalt.RuntimeBridge.ReceiptUpdates.advance_proc_instruction` require the actual
field parse, sponsored-account checks and a successful result from the linked verifier.
The normalized stores carry its six field payloads. Runtime read-back and pop install
all 93 bytes and preserve every other complete record, including a writable sponsor.

## Initialization and external System operations

The native System model gives separate results for the three operations used in
enrollment. For a successful positive transfer with distinct in-range accounts and the
System program, `Basalt.RuntimeBridge.InitSystem.transfer_result` derives the signing,
write, ownership and empty-data conditions, sufficient funds, a bounded destination
credit and exact account effects. A zero top-up skips transfer and preserves the state.
`Basalt.RuntimeBridge.InitSystem.allocate_result` derives signer authorization for the
supplied address and seed tuple, writable access to the selected empty System account,
and 81 zero bytes after successful allocation at a valid index. For a valid index and
the System program, `Basalt.RuntimeBridge.InitSystem.assign_result` preserves all
non-owner fields. A change of owner requires the supplied address to be authorized,
writable access, System ownership and zero data. Assignment to the existing owner may
leave the state untouched without a signer. The System decoder and CPI preparation
connect the supplied address to the selected vault. [Abstract external System step](../proofs/TRUST.md#finite-account-model)

`Basalt.RuntimeBridge.InitStages.initialize_from_subcalls` composes successful native
subcalls on one account table. It takes represented accounts, parsed nonzero domain and
key, distinct payer/vault/System roles, a signing payer, writable payer and vault, a
readonly executable System account, an empty nonexecutable System-owned vault, linked
PDA operations with successful search, the specified top-up, native account bounds,
the System key at assignment and the `max 1 (rent 81)` post-balance check. It proves
successful Shell initialization and matching native payer and assigned-vault records
before enrollment bytes are written.

For ABI v1 in copied memory, `Basalt.RuntimeBridge.initialize_proc_instruction`
takes a represented input ledger, three distinct transaction roles and the
initializer's checked input facts. It requires unique message keys, coherent
Instructions-sysvar metadata, ordinary payer and vault indices, and a
native-loader-owned System account with its builtin registered. The loaded
program supplies the SDK event sequence. A positive top-up requests Transfer.
Both paths request Allocate and Assign with the source seeds. The nonexecutable
translated accounts use pointer checks
and the current SDK lengths. The five source stores may be surrounded by
vault borrow-marker writes.

For each successful invocation the runtime supplies privilege preparation,
copy-in, native processing, copy-back and returned lengths. The 81-byte
vault stays in its original serialized reservation. Loader read-back and pop
produce the two complete runtime records and preserve every other account.
The public initializer produces the certificate for this ledger. Public
dispatch and the translated dispatcher under the ledger runtime return it.

Concrete fixtures apply only to their stated inputs and primitives.

## Signed external calls

For a successful copied-memory CPI, `Basalt.RuntimeBridge.execute_call` derives
all six clauses of the public callee permission for the synchronized child
entry and return. The loaded program supplies the ordered instruction and seed
groups. The input and output ledgers represent those two tables. The current
program is the Basalt caller, its key differs from the sysvar owner, the child
entry has a coherent Instructions sysvar, and caller references and flags match
the frame. The runtime validates the PDA and privileges. Its reentry rule,
setters, System processor, loader and nested invocation semantics establish the
two ownership clauses. A different target can invoke the owner of another
account, as `ExternalOwnerFixture.nested_owner_changes` shows.

`ExecuteTrace.ordered_call` uses a normalized store and load schedule supplied
by the loaded SDK. It recovers the actual child execution, caller copy-back and
two balance words. `ExecuteCopyIn.accounts` identifies the indices copied into
the child table. An omitted vault can still have pending encoded bytes in the
caller buffer. `ExecuteCopyBack.ordered_return` identifies the writes and
length replies at return. The individual copy-back field theorem also covers
shortening. `ExecuteTrace.failed_transaction` connects an actual failed
instruction to the bank's rollback after an arbitrary successful prefix.

`ExecuteSource.returned` derives public and translated dispatch for a selector
returning the witnessed child ledger and the successful held comparison. Connecting
the pending outer stores, every returned slot, loader read-back and pop to that
same ledger for arbitrary opcode-four metadata remains an external obligation.

## Bank storage

For unique message keys, `Basalt.RuntimeBridge.commit_at` identifies the entire bank
record after a successful commit. An unsaved key keeps its prior record. A saved key
is removed at zero and stores its entire final account at positive balance.
`Basalt.RuntimeBridge.close_removed` requires a touched, save-eligible receipt still at
zero when the transaction commits. `Basalt.RuntimeBridge.close_transaction` connects
that result to bank admission, successful nonce, fee-payer and load checks, successful
transaction execution, representation of the final close ledger and aligned unique keys.
Any subsequent instructions must leave the required final close state in place.

`Basalt.RuntimeBridge.enrollment_bank_presence` proves a positive runtime vault and bank
presence under every rent schedule. It requires successful enrollment, a finite committed
ledger trace from its exit, representation of the final runtime state, aligned unique
message keys and either a prior bank record or final `savesAccount` eligibility.
`Basalt.RuntimeBridge.committed_vault_present` starts from a funded, Basalt-owned,
decodable vault and also identifies the entire saved record. The mainnet specialization
`Basalt.RuntimeBridge.enrolled_vault_committed` takes the mainnet rent equality at 81
bytes. General correspondence between transaction execution and the supplied committed
ledger trace remains an external obligation.

`Basalt.RuntimeBridge.refusal_keeps_account` preserves the full pretransaction record
on unsuccessful bank processing for every key distinct from the fee payer and every
validated durable nonce. The fee payer and advanced durable nonce follow the bank's
rollback rules.

[Runtime theorem index](THEOREMS.md) · [Reproduction and dependencies](../proofs/CHECKING.md)
