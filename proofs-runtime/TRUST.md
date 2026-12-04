# Runtime correspondence

The bridge uses the 39 production modules imported by `Solanalib.Runtime` at revision
`8f3f5c6dcf4de6e175fecaefe6d589bdeb0b047e`. The close, withdrawal and claim theorems use ABI v1 and
copied account memory (configuration L). Application cells contain the owner, balance,
logical data and executable bit. Transaction keys supply their addresses. A successful
instruction starts from loaded accounts, after fee deduction. The bank save and rollback
theorems use the runtime's full account records.

- **Runtime implementation.** Application to a validator relies on Agave implementing
  the selected Solanalib profile, including dispatch, account loading, sysvars, fee and
  durable-nonce validation, loader synchronization and account storage. Frame signer and
  writable bits are the effective invocation privileges. Top-level signature and bank
  admission checks supply their external provenance.
- **Program operations.** Application to the deployed program relies on the entry,
  SDK account views and compiled program performing the handler operations specified in
  the theorem. For close, `PerformsClose` specifies the accepted input checks and the
  ordered sponsor balance, receipt resize counter and receipt header stores. Solanalib
  checks the execution of the trace, its loader read-back and its account effects.
  The close guard check reads the free marker. For payments, `PerformsPayment` binds
  each successful program trace to the public parser, vault load, verifier or message
  hash, decision and encoder equations for that invocation. The prefix writes leave
  the new encoded logical bytes in the vault and respect the other account fields.
  The two balance stores follow. Solanalib executes these stores, checks each setter,
  and supplies the post-pop accounts. Normalized memory copies use loader store events.
  For initialization, the subcall comparison starts with the program’s checked inputs and
  the native System operations on one account table. The translated CPI account infos are
  a source input. The outer caller-buffer correspondence through the three CPIs and the
  final enrollment stores remains open. Fixtures use their stated test primitives and inputs.
- **Primitives.** The SHA-256 provider supplies the digest of the ordered input bytes
  to both the runtime and the extracted verifier. PDA derivation uses the runtime's
  curve predicate. Applications rely on the implementations of those primitives,
  the values supplied by the bank's clock and rent sysvars, and the checked bounds of
  successful SDK reads. Collision resistance or signature unforgeability enters only
  when interpreting a cryptographic security claim.
- **Checking.** Lean 4.36.0 checks every declaration in the bridge and vendored runtime
  with the wallet's kernel audit. Allowed transitive axioms are `propext`,
  `Classical.choice` and `Quot.sound`. The wallet's Rust extraction, linked verifier and
  dependencies use its existing pins. A local run can reuse compiled wallet and
  dependency products and relies on their provenance. The hosted job builds the wallet
  dependencies from the pinned sources before running the bridge gate.

Successful close removal concerns a save-eligible receipt still at zero at transaction
commit. A processed failure restores ordinary application accounts, with fee-payer and
advanced durable-nonce processing following the bank rules. At a represented committed
prefix, the enrollment floor keeps the vault positive under every rent schedule. Saving
stores its final account. An unsaved vault retains its prior bank record. The general
transaction-to-trace correspondence is a separate obligation.

Run `bash proofs-runtime/scripts/check.sh` from the repository root with the pinned
Lean binary on `PATH` and the wallet proof products installed. The gate checks the
vendor manifest, compiles every vendored and bridge module, and prints its declaration count.
The wallet bootstrap and dependency-cache procedure are in [CHECKING.md](../proofs/CHECKING.md).
