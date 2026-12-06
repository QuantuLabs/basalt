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
For the declaration audit, the first source token after comments determines the
import mode. A module header selects the import of all declarations. The pinned
import-only runtime facade is checked separately.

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
Transaction keys supply the addresses. For a successful outer instruction, the
source ledger represents the current pre-push account table after the
Instructions-sysvar write. In an admitted transaction this table includes fee
processing and the effects of earlier instructions. Successful push
supplies that write and its coherence. Every other complete account still
equals its raw pre-push record. Post-pop account frames compare against the
table at the write, including for a later top-level wallet instruction. In the
two-instruction fixture, the wallet closes the receipt in the second position
and the Instructions-sysvar trailer changes from `[0, 0]` to `[1, 0]`.
Bank storage and rollback concern complete runtime records.

The wallet interpretation uses normal returns for account borrowing, validated context
access, sysvar reads, vault growth and receipt closure. Runtime failures at these
operations may refuse the instruction. An interrupted computation has refusal class
`runtime`. During initialization, an underfunded System top-up returns custom 1 with
class `funds`. [Linked verifier refusals](../proofs/TRUST.md#linked-receipts-and-cryptographic-interpretation)

An eight-byte little-endian slot prefix at the Clock key suffices for the generic
getter. It decodes to the natural slot when the slot fits in a u64. The entry
interpreter supplies a successful slot read. The SDK adapter propagates a failed
Clock read, which requires separate correspondence. At the Rent key, a 16-byte
rate and threshold prefix suffices for the getter. The decoder returns the rate
modulo 2⁶⁴ and the exact threshold bits when those bits fit in a u64. Each result
uses only its own cache entry. Both getter observations assume successful syscall
registration, pointer translation and metering.

The entry checks `(128 + length) * rate` for u64 overflow before querying the
minimum on the same Rent object. A failed read, an overflowing product or a
refused minimum at a supported threshold gives a zero floor. A successful minimum
can also be zero. A positive minimum establishes a positive floor when the read and
product succeed. Initialization retains at least one lamport through `max 1 floor`.

The supported SDK threshold bits represent 1.0 or 2.0. The ordered rate and length
validation follows Pinocchio 0.10.2, including its unreachable second rate-test branch.
At threshold one the model returns the u64 word of the product for lengths up to
10,485,760. Agreement with the SDK's ordinary multiplication requires the product
to fit. The wallet checks that condition before the call. For other, unsupported
thresholds the model returns `none`. After the earlier checks pass, the SDK takes
its native floating-point or BPF panic path for those thresholds.

In `rent_clock`, world coherence supplies the Rent bytes and the supported
threshold. The modeled minimum succeeds for lengths up to 10,485,760 and, at
threshold two, rates up to 879,598,564,933. A u64 profile minimum bounds the
preliminary product and gives equality with the effective floor. A u64 slot gives
the Clock equality. Payment exits cover the program-computed floor. Their profile
reserve specializations require agreement with the mathematical minimum.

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

`PerformsClose` constrains successful traces after an admitted push. Close checks a
seed of at most 32 bytes, sponsor signature, writable references, target ownership and
seeded derivation. It refuses targets of length 81 or 121 with the wallet magic prefix.
The schedule admits the three account stores alone or a shared borrow and
release at the receipt record’s marker byte before those stores. In the guarded
schedule, the marker starts at 255, holds 254 between the stores and returns to
255 on release. The guarded fixture reads it at both stages. The pair
restores the entire invocation state. Both schedules then credit the sponsor,
write minus the original receipt length modulo 2^32 to the resize counter,
and zero the target owner, balance and length. The runtime checks the actual
replies to intervening loads and SHA-256 calls. Both schedules produce the
same loader fields, preserved receipt backing, refund, conserved balance
and touched receipt. The finite guarded fixture observes the marker and
the receipt length and reaches the refunded post-pop state. Applying this
contract to the deployed ELF requires its successful runs to satisfy one of
these schedules. Bank deletion requires a touched, save-eligible receipt
whose balance is zero at commit.

`PerformsPayment` covers all three distinct-role shapes: two-account permissionless
claim, three-account withdrawal whose recipient is the acting sponsor, and four-account
withdrawal with a separate acting sponsor. The withdrawal sponsor signs before vault
loading and is bound into the signed message. Every peer record, including a writable
receipt or sponsor, is preserved by the prefix contract and actual read-back. The two
balance stores remain ordered after encoding. ABI-v1 copied-memory execution, a ledger represented at the index write,
and the checked source observations produce matching dispatch and post-pop accounts with a positive vault covering the effective floor. Mathematical profile
reserve coverage additionally requires the explicit floor-equality premise.

## Authorization and sponsored receipts

The compiled SDK and selected program must meet the copied ABI-v1 event contract
`Basalt.RuntimeBridge.UpdateBytes.Emits`. Authorization uses three distinct frame slots: vault, receipt and acting sponsor.
The sponsor signs before vault loading and is bound into the signed message. Receipt
begin and advance retain their original two slots. Loads and pure syscalls carry their actual replies. Normalized source copies
issue the specified input-region stores, with borrow-marker writes confined to the admitted marker locations.
The three-role loader theorem preserves both peers relative to its coherent input.
The outer authorization theorem applies it at the runtime index write, including
when the sponsor is writable. Event normalization and compilation to SBF remain external.

`Basalt.RuntimeBridge.Authorization.proc_instruction` uses the parser, loaded vault,
signed-message result, authorization decision and encoder observations for the bank
clock and projected ledger. The runtime checks the stores and the loader setters.
An extended result on an 81-byte entry grows to 121 bytes. Clearing a base vault
retains its allocation. The translated dispatcher returns the same updated ledger.

`Basalt.RuntimeBridge.ReceiptUpdates.begin_proc_instruction` and
`Basalt.RuntimeBridge.ReceiptUpdates.advance_proc_instruction` require the actual
field parse, sponsored-account checks and a successful result from the linked verifier.
The normalized stores carry its six field payloads. Runtime read-back and pop install
all 93 bytes. Every other complete record, including a writable sponsor, equals its
record at the index write.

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
System-program identity and an empty System-owned vault, linked
PDA operations with successful search, the specified top-up, native account bounds,
the System key at assignment and the `max 1 (rent 81)` post-balance check. It proves
successful Shell initialization and matching native payer and assigned-vault records
before enrollment bytes are written. Nonexecutable vault evidence remains an
explicit native-allocation premise, separate from the source entry guards.

For ABI v1 in copied memory, `Basalt.RuntimeBridge.initialize_proc_instruction`
takes the ledger represented at the index write, three distinct transaction roles
and the initializer's checked input facts. It requires unique message keys,
ordinary payer and vault indices, and a
native-loader-owned System account with its builtin registered. The loaded
program supplies the SDK event sequence. A positive top-up requests Transfer.
Both paths request Allocate and Assign with the source seeds. The nonexecutable
translated accounts use pointer checks
and the current SDK lengths. The five source stores may be surrounded by
vault borrow-marker writes.

For each successful invocation the runtime supplies privilege preparation,
copy-in, native processing, copy-back and returned lengths. The 81-byte
vault stays in its original serialized reservation. Loader read-back and pop
produce the two complete runtime records. Every other account equals its record
at the index write, including the System reference when writable. The source accepts either writable or readonly
System views. The first call in the normalized SDK trace explicitly supplies the
nonexecutable vault through its account-info premise.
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

`ExecuteSource.Reads` uses fixed roles vault, receipt, target, acting sponsor at indices
0, 1, 2 and 3, followed by extras. The full list remains available to metadata selectors,
including selection of the sponsor itself. Target inequality and sponsor signature
precede loading. The 225-byte header binds the sponsor address. CPI preparation
looks up the accounts and target and checks caller privileges and derived signers.
The executable flag controls which account infos undergo copied-memory translation.
The program account's owner selects native builtin or loader dispatch, using the
builtin table or loaded program cache. Withdrawal and claim check the recipient's
nonexecutable flag in the source.

For a call omitting the vault, `ExecuteSource.returned_omitted` takes the
successful signed invocation, matching source reads, roles and wire, and
representations of its synchronized entry and child result. On the raw tables
the omitted vault retains its record. Installing the source-encoded vault
bytes in both public ledgers transports all six permission clauses and
preserves the held balance. The theorem constructs a callee relation and an
oracle selecting this call, encoded input and visible result. Public dispatch,
ledger entry and the translated dispatcher all return that visible ledger.
For a supplied callee and oracle, `ExecuteSource.returned` requires a witness
selected on the encoded input and a successful held comparison.

For a vault-first copied ABI-v1 frame, `ExecuteSource.omitted_buffer` uses the
source encoder, actual stores and CPI stages, an initial two-record buffer
view, a represented synchronized table and in-region writable returns.
The resumed caller buffer carries the omitted vault’s owner and lamports,
its encoded logical length and its source bytes. The layout and translation
place the returned peers’ field writes beyond those bytes. The passed-vault
case and correspondence through every final outer loader record and pop for
arbitrary opcode-four metadata require separate proofs.

## Bank storage

For unique message keys, `Basalt.RuntimeBridge.commit_at` identifies the entire bank
record after a successful commit. An unsaved key keeps its prior record. A saved key
is removed at zero and stores its entire final account at positive balance.
`Basalt.RuntimeBridge.close_removed` requires a touched, save-eligible receipt still at
zero when the transaction commits. `Basalt.RuntimeBridge.close_transaction` connects
that result to bank admission, successful nonce, fee-payer and load checks, successful
transaction execution, representation of the final close ledger and aligned unique keys.
Any subsequent instructions must leave the required final close state in place.

`Basalt.RuntimeBridge.enrollment_bank_presence` starts from successful enrollment,
a finite committed ledger trace, representation of the final runtime state and
aligned unique message keys. Under any rent schedule the runtime vault has
positive lamports. If the prior bank record was positive or the account is
saved, the committed lookup returns a record with positive lamports. Saving
writes the whole final runtime account. An unsaved key keeps its prior record,
including its owner and bytes. Positive prior lamports alone establish no
identity between that record and the final runtime vault.
`Basalt.RuntimeBridge.committed_vault_present` starts from a funded, Basalt-owned,
decodable vault. `Basalt.RuntimeBridge.enrolled_vault_committed` specializes
enrollment to the mainnet rent equality at 81 bytes. The optional-presence
corollaries also cover an unsaved prior record with zero lamports. Correspondence
between transaction execution and the supplied committed ledger trace, and
the validator convention for zero-balance bank inputs, are external.

`Basalt.RuntimeBridge.refusal_keeps_account` preserves the full pretransaction record
on unsuccessful bank processing for every key distinct from the fee payer and every
validated durable nonce. The fee payer and advanced durable nonce follow the bank's
rollback rules.

[Runtime theorem index](THEOREMS.md) · [Reproduction and dependencies](../proofs/CHECKING.md)
