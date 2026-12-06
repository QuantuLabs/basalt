# Wallet theorems

## Ten results to read first

| Theorem | Conditions | Statement |
| --- | --- | --- |
| `Slh.Whole.verify_eq_spec` | A typed public key and signature, arbitrary context and message slices, and the same hash function on both sides. | The extracted verifier returns exactly the Boolean computed by the mathematical SLH-DSA predicate. [Whole verification](../slh/proofs/Slh/Whole.lean) |
| `Slh.Correctness.receipt_sound` | A receipt reached by successful start and step calls accepts the given key and binding. | There exist a context and message with that binding and a successful start and consecutive step history whose bytes assemble a signature that verifies under that key. [Receipt correctness](../slh/proofs/Slh/Correctness.lean) |
| `Slh.Correctness.receipt_complete` | A 93-byte initial receipt, a valid signature, its exact 2,928-byte head, and any admitted grouping of its seven consecutive tail chunks. | Starting and stepping with those bytes reaches a stage-eight receipt that accepts the key and computed binding. [Receipt correctness](../slh/proofs/Slh/Correctness.lean) |
| `Basalt.vault_roundtrip_written` | The old bytes decode, storage has the size required by the new vault, and a base vault has zero head and expiry. | Encoding and decoding recover the new nonce, allocation, head and expiry while preserving the original domain, key and bump. [Vault codec](Basalt/CodecRoundTrip.lean) |
| `Basalt.wallet_withdraw_success` | The extracted withdrawal decision succeeds for the supplied vault, payment, expiry, slot and verification answer. | Withdrawal requires affirmative verification and a live expiry, moves the payment amount, increments the current nonce once and clears the plan. [Wallet decisions](Basalt/Wallet.lean) |
| `Basalt.claim_matches_or_collision` | Both payment messages encode, the vault head hashes the intended bytes, and the claim succeeds with the hash of the actual bytes. | Scope, recipient, amount, nonce, expiry and successor all match, or the two distinct encodings have the same digest. [Payment commitments](Basalt/Commitment.lean) |
| `Basalt.wallet_trace` | Any finite list of the four core requests on a closed ledger. | A final state exists with nondecreasing nonce and conserved total lamports, and initial rent safety and positivity each persist. [Core traces](Wallet.lean) |
| `Basalt.EntryLedger.linked_raw_authorization` | A successful non-init extracted instruction on a reachable linked ledger changes a decoded Basalt vault’s data, debits it, or requests a signer bit for it on an execute entry whose outer reference lacks that bit. | Its success certificate identifies the original opcode and fields, the active vault and the matching authority. [Entry correspondence](Basalt/EntryCorrespondence.lean) |
| `Basalt.EntryLedger.raw_replay_refused` | An extracted wallet opcode succeeds and any finite committed ledger trace follows. | The vault retains its enrolled key and advanced nonce floor, and the extracted entry refuses the same accounts and bytes at any later invocation slot. [Entry correspondence](Basalt/EntryCorrespondence.lean) |
| `Basalt.EntryLedger.raw_plan_history_conforms_or_collision` | An extracted authorize succeeds, the head folds the intended payments, and the subsequent ledger history records its runs and plan annotations. | The final tracked state and each payment conform to that history, or a successful claim exhibits distinct payment encodings with equal digests. [Entry correspondence](Basalt/EntryCorrespondence.lean) |

The last three results use the extracted entry interpreted on the account ledger. Reachability, intermediate committed steps and plan annotations have the meanings given by that model. The adapter, runtime and cryptographic assumptions are described in [TRUST.md](TRUST.md).

## General reference

### Account correspondence and limits

`Basalt.EntryLedger.raw_eq_dispatch` proves that every representable account list and instruction byte string has the same refusal class or complete exit ledger under the translated production entry interpreted by `Basalt.EntryLedger.runtime` and `Basalt.Shell.dispatch`. The translated functions are `basalt.entry.account_count`, `basalt.entry.read_accounts`, `basalt.entry.dispatch`, `basalt.entry.initialize`, `basalt.entry.withdraw`, `basalt.entry.authorize`, `basalt.entry.claim`, `basalt.entry.execute`, `basalt.entry.begin`, `basalt.entry.advance` and `basalt.entry.close`. `Basalt.EntryLedger.handler_results` supplies the eight handler equalities on the account roles selected by the dispatcher.

Withdrawal takes the vault, recipient, receipt and signing sponsor. When the recipient signs as sponsor, withdrawal takes the first three accounts. Authorization takes the vault, receipt and signing sponsor. Execute takes the vault, receipt, target and signing sponsor before its extra accounts. `Basalt.Shell.Withdrawn.sponsor_bound`, `Basalt.Shell.Authorized.sponsor_bound` and `Basalt.Shell.Executed.sponsor_bound` bind that signer’s address to the accepted canonical bytes. `Basalt.EntryLedger.raw_withdraw_self_effects` gives the three-role withdrawal’s exact debit, sponsor credit and complete frame. `Basalt.Shell.signed_other_sponsor_refused` excludes same-receipt acceptance for another sponsor when both explicit hash-collision alternatives are excluded.

`Basalt.EntryLedger.raw_returned_iff` identifies success with the dispatcher's normal Rust return after the account checks. `Basalt.EntryLedger.raw_success` recovers the success certificate used throughout the account theorems.

| Property | Checked statement |
| --- | --- |
| Initialization and origin | `Basalt.Shell.Initialized.enrollment_record` and `Basalt.Shell.Initialized.vault_effect` give the System-owned empty input, 81 output bytes, magic, enrolled domain/key, bump and nonce zero. `Basalt.Shell.Initialized.canonical_bump` identifies the greatest working bump under `Basalt.Shell.Canonical`. Under `Basalt.Shell.ReceiptLayout`, `Basalt.Shell.Success.only_initialization` restricts newly owned decodable vaults to initialization, and `Basalt.Shell.Reachable.vault_origin` identifies the initialization in a supplied reachable history. |
| Account formats and identity | `Basalt.Shell.load_refuses_93` and `Basalt.Shell.vault_cannot_prove` separate vault and receipt roles. `Basalt.Shell.ReceiptChange.vault_unchanged` and `Basalt.Shell.Success.wallet_receipt` preserve the other account type's verification bytes and owner. `Basalt.Shell.Success.vault_identity` preserves bytes 0–71 and 80 and the vault owner. `Basalt.Shell.Success.vault_resize` restricts length changes to 81→121 in authorize. |
| Receipt integrity | Under `Basalt.Shell.ReceiptLayout`, `Basalt.Shell.Reachable.receipt` proves that every Basalt-owned 93-byte account in a reachable ledger is zero-filled or reached through successful start/step calls. The induction includes external System allocation/assignment, all eight raw instructions, callee outcomes and refusals. `Basalt.Shell.close_reallocate_receipt` constructs a modeled System allocation after close; real allocation eligibility remains a runtime obligation. |
| Receipt isolation | `Basalt.Shell.ReceiptChange.sponsored` gives the signing sponsor, raw seed bytes and SHA-256 address. `Basalt.Shell.ReceiptChange.seed_length` bounds every successful seed by 32 bytes (begin/advance use exactly 16). `Basalt.Shell.sponsors_share_only_collision` identifies the two different hash inputs if another sponsor or seed selects that address. With distinct sponsor and receipt indices, `Basalt.Shell.ReceiptChange.balances` and `Basalt.Shell.ReceiptChange.transition` establish the refund and close-state facts. `Basalt.Shell.ReceiptChange.others` excludes both participants to establish preservation of every other account. |
| Authorization | `Basalt.EntryLedger.raw_authorization` applies `Basalt.Shell.reachable_instruction_authorization` to a successful production instruction with nonzero opcode on a reachable ledger under `Basalt.Shell.ReceiptLayout` and `Basalt.Shell.ReceiptSound`. A data change, a debit, or a signer bit granted to an execute entry whose outer reference lacks it identifies the affected Basalt-owned, decodable vault as active and establishes the authority of the instruction. Initialization is excluded. `Basalt.Shell.signed_valid_or_collision` exhibits either a signature under the stored key for the wallet context and actual request digest or distinct framed inputs with equal SHA-256. |
| Vault persistence | `Basalt.EntryLedger.initialize_rent_floor` identifies the extracted floor with the maximum of one lamport and rent for 81 bytes. `Basalt.Shell.Success.vault_persists`, `Basalt.Shell.committed_vault_persists` and `Basalt.Shell.CommittedTrace.vault_persists` preserve a positive entry balance, Basalt ownership, the decoded enrolled key and a nondecreasing nonce through any finite sequence of committed wallet dispatches and modeled System allocations. `Basalt.Shell.Initialized.vault_persists` proves that every successful enrollment leaves at least one lamport through every committed prefix, even when both initial funding and rent are zero. For a successful execute, `Basalt.Shell.Executed.owned_nondecrease` proves that every Basalt-owned account ends the call with at least its entry balance. |
| Nonce and expiry | `Basalt.Shell.Success.nonce_expiry` decodes both ends of a successful action, checks the consumed nonce and positive expiry, and proves an increment of exactly one. Claim reads the stored expiry. `Basalt.Shell.Success.consumed_vault` places the active vault above the consumed nonce. `Basalt.Shell.separated_replay` and `Basalt.EntryLedger.raw_replay_refused` derive its persistence across the intervening trace and exclude reuse of the nonce, including a retry of the original bytes and accounts at any slot. |
| Balances and refusals | `Basalt.EntryLedger.raw_conservation` conserves lamports over the distinct input addresses at entry and exit. The ledger equations are `Basalt.Shell.Success.participating_lamports_eq` and `Basalt.Shell.dispatch_participating_lamports_eq`. `Basalt.Shell.Success.conserved` sums the whole ledger. `Basalt.Shell.Withdrawn.balances`, `Basalt.Shell.Claimed.balances` and `Basalt.Shell.ReceiptChange.balances` give the exact debits and credits when the two participating account indices are distinct. `Basalt.Shell.Withdrawn.exit_rent` and `Basalt.Shell.Claimed.exit_rent` require distinct vault and recipient indices and give both lower bounds on the exit balance, one lamport and rent for the exit allocation. `Basalt.Shell.Executed.nondecrease` uses the extracted post-CPI balance check. `Basalt.EntryLedger.refusal_unchanged` covers the failed instruction's application-account effects. |
| Payment plans | `Basalt.EntryLedger.raw_plan_history_conforms_or_collision` starts at a successful raw authorize whose head is the right fold of canonical payment links over the intended list, with a zero final successor. The model-level results are `Basalt.ShellPlan.trace_matches_or_collision` for payment events and `Basalt.ShellHistory.plan_history_conforms_or_collision` for the annotated ledger history. Each wallet-dispatch step may use a fresh oracle. A successful execute uses the permitted outcome that oracle selects. Induction covers successful claims, replacements, cancellation, withdraw, execute, other vaults, refusals and modeled System allocations. An allocation preserves the tracked vault and its intended payments. `Basalt.ShellHistory.claim_fields_or_collision` derives the recipient, amount, nonce, stored expiry and successor from a tracked pre-state and a successful claim, or exhibits a collision. `Basalt.ShellHistory.collision_evidence` exhibits two distinct extracted payment encodings with equal hash at an actual successful claim. An opaque head without an intended fold carries no payment-list promise. |
| Cross-scope and context | `Basalt.Shell.signed_scope_crossing` uses injectivity of the extracted request encoders. Acceptance of the same receipt for distinct scopes yields distinct request inputs with equal digest or distinct wallet frames with equal binding. `Basalt.Shell.other_program_refused` enforces the owner check. `Basalt.Shell.other_context_receipt` identifies the precise pair of colliding frames needed for a receipt attesting a different context. |

`Basalt.EntryLedger.rent_floor_result` matches the extracted helper to `Basalt.Shell.World.rent` for representable lengths satisfying 128 + length ≤ u64 maximum. The floor is zero if reading Rent fails, the checked storage-rate product overflows, or the SDK minimum is unavailable. On success the floor equals that minimum. Initialization additionally takes the maximum with one lamport. Existing rent-preservation conclusions refer to this effective floor.

Close accepts zero to 32 seed bytes, requires the signing sponsor, writable program-owned target, derived address and writable refund sponsor, and refuses an 81/121-byte target carrying wallet magic. Begin and advance still parse 16 seed bytes and delegate their exact 93-byte input check to crypto. `Basalt.Shell.ReceiptChange.target_not_decodable` and `Basalt.Shell.ReceiptChange.vault_unchanged` use decodability, rather than a blanket 81/121-byte size premise, to separate these roles. Vault loading and execute target admission have no separate executable-flag precheck; the payment-recipient check and System-allocation contract remain in their owning operations.

A receipt instruction preserves the complete vault cell in begin and advance. On close the complete cell remains unchanged outside the refund sponsor. Signer provenance is provided by the runtime. A distinct writable receipt can receive a payment as recipient. Its balance increases and its verification bytes and owner stay fixed. A callee can write public vault-format bytes in its own account. The origin theorem includes the Basalt ownership check.

The finite ledger has injectively represented addresses and runtime-supplied signer and writable flags. Atomic commit restores application-account effects after refusal; transaction fees, logs, compute and earlier transactions have separate runtime effects. System allocation is abstracted by a zero-filled result on an empty System account. Clock, rent, borrowing, adapter operations, PDA syscalls and permitted CPI behavior remain runtime boundaries. The callee permission bounds privileges and conserves lamports. For a target distinct from Basalt, it also preserves the owner and bytes of Basalt-owned accounts and bounds their exit balances below by their entry balances. The extracted post-call balance check independently constrains the vault. These facts do not supply a proof of the compiler, adapter or arbitrary deployed binary. See [TRUST.md](TRUST.md).

### Verifier and signed trace scope

The abstract model names the receipt soundness hypothesis, `Basalt.Shell.ReceiptSound`. For a reachable receipt accepting a key and binding, `Slh.Correctness.receipt_sound` gives a context and message with that binding and a successful start and consecutive step history ending at that receipt. The head and group bytes assemble a signature satisfying `Slh.Spec.slhVerify` for that key, context and message. The wallet imports that project through the relative path ../slh/proofs. `Basalt.Link.linked_receipt_sound` and `Basalt.Link.linked_receipt_layout` discharge both contracts for the extracted calls. `Basalt.Link.linked_account_authorization` supplies both to the observed account-model success theorem. `Basalt.EntryLedger.linked_raw_authorization` supplies the production raw-entry corollary. `Basalt.Link.fips_sha256_receipt_sound` selects the verifier project’s concrete SHA-256 implementation. Scope separation applies to the receipt and its bound request. Uniqueness of the message for an independently reprocessed raw signature would require a separate cryptographic assumption.

Signature fragments cross in instruction data; the retained receipt is 93 bytes. Linking discharges the abstract verifier contracts under the common hash interpretation. It does not turn the separate synthetic account fixtures into a concrete accepting linked SHA-256 wallet trace. Inferring signing-key control requires cryptographic unforgeability. Excluding the explicit collision alternatives requires the corresponding cryptographic assumption.

| Refused verifier input | General result |
| --- | --- |
| Context longer than 255 bytes. | `Slh.Stages.begin_context_guard`. |
| Message longer than 256 bytes. | `Slh.Stages.begin_message_guard`. |
| Head length different from 2,928 bytes. | `Slh.Stages.begin_head_guard`. |
| Progress already at seven or more layers. | `Slh.Stages.advance_stage_guard`. |
| Group shorter than one 704-byte layer. | `Slh.Stages.advance_short_guard`. |
| Group length not divisible by 704. | `Slh.Stages.advance_alignment_guard`. |
| Current layer count plus supplied whole layers exceeds seven. | `Slh.Stages.advance_excess_guard`. |

Source: [slh/proofs/Slh/Stages.lean](../slh/proofs/Slh/Stages.lean). The guards describe normal returns with no admitted progress; the last two are stated as monadic postconditions.

A receipt of length 81 or 121 is refused because the verifier requires exactly 93 bytes. `Slh.Receipt.proves_wrong_length` covers both lengths.

### Runtime correspondence

For successful copied-memory ABI-v1 instructions satisfying their source and trace conditions, `Basalt.RuntimeBridge.close_proc_instruction` and `Basalt.RuntimeBridge.payment_proc_instruction` relate the ledger at the Instructions-sysvar write to the post-pop close, withdrawal or claim ledger. `Basalt.RuntimeBridge.InitStages.initialize_from_subcalls` relates the successful native System subcalls to ledger initialization. Under copied ABI v1, with the source ledger representing the entry after the Instructions-sysvar index write, the required account roles and reads, the initialization event contract, and a successful outer instruction, `Basalt.RuntimeBridge.initialize_proc_instruction` connects the enrollment stores and loader read-back to the post-pop ledger. [Outer initialization theorem](../proofs-runtime/RuntimeBridge/Initialize.lean)

`Basalt.RuntimeBridge.enrollment_bank_presence` proves that a represented enrolled vault has positive runtime lamports under any rent schedule. Given aligned unique message keys and either a positive prior bank record or a save, the committed lookup contains a positive record. A save stores the final runtime record. Under prior presence or a save, `Basalt.RuntimeBridge.enrollment_bank_presence_of_present` proves lookup presence. [Runtime theorems and witnesses](../proofs-runtime/THEOREMS.md)

### Wallet decisions

| Result | Conditions and conclusion |
| --- | --- |
| `Basalt.wallet_withdraw_success`, `Basalt.wallet_authorize_success`, `Basalt.wallet_execute_success` | `basalt_core.withdraw`, `basalt_core.authorize`, `basalt_core.execute` require the supplied verification answer to be true. |
| `Basalt.wallet_claim_success`, `Basalt.wallet_claim_empty` | `basalt_core.claim` requires an extended vault, a nonzero head and equality to the supplied link. |
| `Basalt.Sequence.attempt_success`, `Basalt.Sequence.changed_authorized` | In the four-instruction core ledger, a change requires verification on the digest of the canonical request under the enrolled key in the wallet context, or a matching nonzero payment commitment. The execute digest includes the supplied suffix. |
| `Basalt.wallet_withdraw_success`, `Basalt.wallet_authorize_success`, `Basalt.wallet_claim_success`, `Basalt.wallet_execute_success` | Each successful transition consumes the current input nonce and increments it by exactly one. |
| `Basalt.wallet_withdraw_wrong_nonce`, `Basalt.wallet_authorize_wrong_nonce`, `Basalt.wallet_claim_wrong_nonce`, `Basalt.wallet_execute_wrong_nonce` | A request whose nonce differs from the vault nonce returns a Rust refusal. |
| `Basalt.wallet_withdraw_replay`, `Basalt.wallet_authorize_replay`, `Basalt.wallet_claim_replay`, `Basalt.wallet_execute_replay` | Repeating the request against its own result returns a refusal for every subsequent clock and verification answer or link. |
| `Basalt.wallet_withdraw_conservation`, `Basalt.wallet_claim_conservation`, `Basalt.wallet_settle_success`, `Basalt.wallet_withdraw_exit_balance`, `Basalt.wallet_claim_exit_balance` | Exact debit and credit of the same positive amount, equality of old and new sums, and a retained vault balance of at least one lamport and at least the supplied rent floor. |
| `Basalt.wallet_withdraw_arithmetic`, `Basalt.wallet_claim_arithmetic` | A zero amount, a debit at least as large as the vault balance, an exhausted nonce or an overflowing recipient balance precludes a successful payment. |
| `Basalt.wallet_authorize_success`, `Basalt.wallet_execute_success`, `Basalt.held_ok_iff`, `Basalt.held_result`, `Basalt.refund_result`, `Basalt.refund_exact` | The two core transitions retain vault lamports. `basalt_core.held` accepts exactly nondecreasing balances. `basalt_core.refund` credits the full sum or returns an overflow refusal. |
| `Basalt.wallet_withdraw_expired`, `Basalt.wallet_authorize_expired`, `Basalt.wallet_claim_expired`, `Basalt.wallet_execute_expired` | Zero expiry or a strictly late slot returns a refusal. `basalt_core.claim` uses the stored expiry. Equality to a positive expiry is permitted. |
| `Basalt.wallet_withdraw_total`, `Basalt.wallet_authorize_total`, `Basalt.wallet_claim_total`, `Basalt.wallet_execute_total`, `Basalt.Sequence.refusal_unchanged` | The four Rust decisions return values for all inputs. A refused core attempt leaves every ledger field unchanged. |
| `Basalt.held_result`, `Basalt.meta_result`, `Basalt.meta_flags_result`, `Basalt.uniform_total`, `Basalt.refund_result`, `Basalt.decode_total`, `Basalt.encode_total` | All seven public helpers return values, including malformed inputs and arithmetic boundaries. |
| `Basalt.withdraw_message_total`, `Basalt.plan_message_total`, `Basalt.pay_message_total`, `Basalt.execute_header_total` | Each builder returns a byte array on every input. |
| `Basalt.claim_matches_or_collision` | A successful `basalt_core.claim` and an intended `basalt_core.pay_message` agree on scope, recipient, amount, nonce, expiry and successor, or yield distinct byte strings with the same hash. |
| `Basalt.wallet_authorize_plan_result`, `Basalt.wallet_authorize_success`, `Basalt.wallet_claim_base_refused`, `Basalt.wallet_claim_success`, `Basalt.wallet_withdraw_success`, `Basalt.wallet_execute_success` | `basalt_core.authorize` installs, replaces or cancels a plan. Base expansion requires rent. Cancellation retains existing allocation. A base vault refuses every claim. An extended `basalt_core.claim` advances the head and clears expiry on the last link. Withdrawal and execution clear the plan. |
| `Basalt.wallet_withdraw_base`, `Basalt.wallet_authorize_base`, `Basalt.wallet_execute_base`, `Basalt.wallet_claim_success` | Withdraw, authorize and execute preserve the invariant that base storage has zero head and expiry, and a successful claim requires and returns extended storage. |

### Bytes and message binding

| Result | Conditions and conclusion |
| --- | --- |
| Vault format: `Basalt.decode_spec`, `Basalt.decode_accepts_iff`, `Basalt.decode_receipt_exclusion`, `Basalt.decode_base_plan_zero` | `basalt_core.decode` succeeds exactly on 81 or 121 bytes starting with the eight bytes of `basalt_core.MAGIC`. Its result has the specified field layout. A 93-byte receipt and all other incompatible lengths cannot decode. |
| Vault writes: `Basalt.encode_base_spec`, `Basalt.encode_plan_spec`, `Basalt.encode_refused_iff`, `Basalt.encode_false_no_write` | `basalt_core.encode` updates nonce bytes [72,80) and, when extended, head and expiry bytes [81,121). Allocation mismatch returns false and the exact input slice. |
| Identity bytes: `Basalt.encode_base_identity`, `Basalt.encode_plan_identity`, `Basalt.encode_base_magic`, `Basalt.encode_plan_magic` | Both formats preserve magic, domain, key and bump bytes. |
| Round trip: `Basalt.vault_roundtrip`, `Basalt.vault_roundtrip_written` | Given an initially decodable slice whose length matches the vault, `basalt_core.decode` after `basalt_core.encode` retains domain, key and bump and returns the new nonce. Extended storage returns the supplied head and expiry. Base storage returns zeros, which recover the supplied values when the base invariant holds. |
| `Basalt.meta_result`, `Basalt.meta_ok`, `Basalt.meta_flags_result`, `Basalt.Shell.execute_account_bounds` | The low six bits select an in-range account index; bits 6 and 7 encode writable and signer. Output flags encode writable as bit 0 and signer as bit 1. `Basalt.Shell.execute_account_bounds` bounds every admitted execute by 64 instruction accounts and 61 CPI entries. `Basalt.EntryLedger.raw_returned_iff` separately proves the successful raw loader count lies between one and 64. |
| Uniformity: `Basalt.uniform_total`, `Basalt.uniform_true_iff`, `Basalt.uniform_false_iff` | On every input slice, `basalt_core.uniform` accepts iff any two references with equal low six bits have equal complete bytes. |
| Layout: `Basalt.withdraw_message_bytes`, `Basalt.plan_message_bytes`, `Basalt.pay_message_bytes`, `Basalt.execute_header_bytes` | Exact concatenation of the tag, four scope fields, acting sponsor address for signed requests, and payload, with little-endian words and the execute account count. The unsigned payment link has no acting-sponsor field. |
| Injectivity: `Basalt.withdraw_message_injective`, `Basalt.plan_message_injective`, `Basalt.pay_message_injective`, `Basalt.execute_header_injective` | Equal successful outputs determine every input field, including domain, program, vault, key and the signed request’s sponsor. |
| Tags: `Basalt.withdraw_plan_tag_separation`, `Basalt.withdraw_pay_tag_separation`, `Basalt.withdraw_execute_tag_separation`, `Basalt.plan_pay_tag_separation`, `Basalt.plan_execute_tag_separation`, `Basalt.pay_execute_tag_separation`, `Basalt.fixed_messages_distinct` | The action tags differ at zero-based byte 7 or 8, for all following bytes. Withdraw, plan and payment have distinct fixed lengths (233, 221, 228). `Basalt.request_tags` identifies the exact labels: Basalt/withdraw/3, Basalt/plan/3, Basalt/execute/3 and Basalt/pay/2. |
| Execute suffix: `Basalt.execute_suffix_ne_withdraw_message`, `Basalt.execute_suffix_ne_plan_message`, `Basalt.execute_suffix_ne_pay_message` | The 225-byte `basalt_core.execute_header` followed by any suffix differs from each other builder. |

### Instruction sequences

| Result | Conditions and conclusion |
| --- | --- |
| `Basalt.wallet_trace`, `Basalt.Sequence.runs_exist`, `Basalt.Sequence.runs_trace`, `Basalt.Sequence.trace_total` | Every finite list of the four core instructions computes a final ledger. Refusals are allowed anywhere. |
| `Basalt.Sequence.runs_nonce`, `Basalt.Sequence.runs_positive`, `Basalt.Sequence.separated_replay` | The nonce never decreases and a positive starting balance stays positive. Following one success, the identical request cannot succeed after any intervening sequence or at any retry slot. |
| `Basalt.Sequence.runs_total`, `Basalt.Sequence.paid_total`, `Basalt.Sequence.other_recipient` | The closed ledger conserves the sum of the vault and all recipients. A payment changes only its selected recipient. |
| `Basalt.Sequence.runs_rent`, `Basalt.Sequence.attempt_success` | An initially rent-safe vault stays rent-safe for its actual allocation. Each successful withdrawal or claim leaves the supplied rent floor unconditionally. |

System Program deposits have no Rust entry in the core crate. The four-operation closed ledger excludes external transfers and CPI effects. [Model limits](TRUST.md).

## Fixtures and boundary checks

### Account journeys

- `Basalt.EntryLedger.raw_execute_witness` passes the vault as writable and signing to the invoked program. `Basalt.EntryLedger.raw_malformed_witness` returns the instruction refusal when the same opcode has an empty body.
- `Basalt.Shell.Fixture.nominal_complete` checks initialize → begin → advance → advance → withdraw → close from an explicit System allocation. The test verifier satisfies the named layout and soundness contracts. The sponsor starts with 997 lamports. The receipt starts with 10, exactly its modeled rent minimum (`Basalt.Shell.Fixture.receipt_funded`). The exit snapshot contains sponsor 1,007 lamports, vault 97, recipient 43 and a closed System-owned receipt with zero lamports and zero bytes. The vault decodes at nonce 1. `Basalt.Shell.Fixture.transport_lengths` checks the instruction fragment sizes.
- `Basalt.Shell.Cases.authorize_dispatch`, `Basalt.Shell.Cases.claim_dispatch` and `Basalt.Shell.Cases.execute_dispatch` exercise the other raw wallet opcodes. The execute invocation requests the vault signer. `Basalt.Shell.Cases.planned_nonempty`, `Basalt.Shell.Cases.malformed_dispatch` and `Basalt.Shell.Cases.malformed_rollback` witness a refused instruction on an installed head. `Basalt.Shell.Active.reachable_nonempty_refusal` supplies a 121-byte plan reached from genesis. `Basalt.Shell.Cases.late_execute_refusal` makes the callee return an error after the provisional nonce and plan store and checks the whole entry ledger.
- `Basalt.ShellPlan.successive_claims_witness` takes two intended payments to a zero successor. `Basalt.ShellPlan.replacement_witness`, `Basalt.ShellPlan.clearing_witness` and `Basalt.claim_commitment_witness` cover replacement, cancellation, intervening wallet operations and distinct canonical preimages. `Basalt.Shell.Cases.plan_history_examples` exercises both plan-history outcomes at raw instruction level.
- `Basalt.Shell.Fixture.cross_scope_refused`, `Basalt.Shell.Fixture.context_refused`, `Basalt.Shell.AuthWitness.other_context_collision` and `Basalt.Shell.AuthWitness.action_crossing` exercise distinct request, context and collision outcomes. `Basalt.Shell.Fixture.nominal_pda_unique` and `Basalt.Shell.Fixture.canonical` instantiate the PDA assumptions. `Basalt.Shell.Active.sponsor_collision_witness` instantiates a sponsor-address collision under the constant test hash. `Basalt.Shell.store_witness` instantiates the 81→121 allocation and identity-byte result.

These account journeys use a synthetic test verifier. They establish the stated model calls and concrete exit snapshots; they do not supply a closed accepting receipt trace under the linked SHA-256 verifier. Fragment instruction lengths are 3,025, 3,537, 1,425 and 17 bytes.

### Core, codec and sequence examples

| Covered result | Explicit fixture declarations |
| --- | --- |
| `Basalt.wallet_withdraw_success`, `Basalt.wallet_authorize_success`, `Basalt.wallet_execute_success` | `Basalt.wallet_withdraw_witness`, `Basalt.wallet_install_witness`, `Basalt.wallet_execute_witness`, `Basalt.wallet_refusal_witness` |
| `Basalt.wallet_claim_success`, `Basalt.wallet_claim_empty` | `Basalt.wallet_claim_witness`, `Basalt.wallet_refusal_witness` |
| `Basalt.Sequence.attempt_success`, `Basalt.Sequence.changed_authorized` | `Basalt.Sequence.witness_first_success`, `Basalt.Sequence.witness_authorize`, `Basalt.Sequence.witness_claim`, `Basalt.Sequence.witness_execute` |
| `Basalt.wallet_withdraw_success`, `Basalt.wallet_authorize_success`, `Basalt.wallet_claim_success`, `Basalt.wallet_execute_success` | `Basalt.wallet_withdraw_witness`, `Basalt.wallet_install_witness`, `Basalt.wallet_claim_witness`, `Basalt.wallet_execute_witness` and `Basalt.wallet_nonce_boundary_witness` |
| `Basalt.wallet_withdraw_wrong_nonce`, `Basalt.wallet_authorize_wrong_nonce`, `Basalt.wallet_claim_wrong_nonce`, `Basalt.wallet_execute_wrong_nonce` | `Basalt.wallet_wrong_nonce_witness` supplies nonce 4 against a vault at 5 for all four calls. |
| `Basalt.wallet_withdraw_replay`, `Basalt.wallet_authorize_replay`, `Basalt.wallet_claim_replay`, `Basalt.wallet_execute_replay` | `Basalt.wallet_withdraw_witness`, `Basalt.wallet_cancel_witness`, `Basalt.wallet_claim_witness`, `Basalt.wallet_execute_witness` provide the required first successes. |
| `Basalt.wallet_withdraw_conservation`, `Basalt.wallet_claim_conservation`, `Basalt.wallet_settle_success`, `Basalt.wallet_withdraw_exit_balance`, `Basalt.wallet_claim_exit_balance` | `Basalt.wallet_withdraw_witness`, `Basalt.wallet_claim_witness`, `Basalt.wallet_rent_witness`, `Basalt.wallet_base_rent_witness` |
| `Basalt.wallet_withdraw_arithmetic`, `Basalt.wallet_claim_arithmetic` | `Basalt.wallet_credit_boundary_witness`, `Basalt.wallet_nonce_boundary_witness` |
| `Basalt.wallet_authorize_success`, `Basalt.wallet_execute_success`, `Basalt.held_ok_iff`, `Basalt.held_result`, `Basalt.refund_result`, `Basalt.refund_exact` | `Basalt.wallet_install_witness`, `Basalt.wallet_execute_witness`, `Basalt.balances_witness` |
| `Basalt.wallet_withdraw_expired`, `Basalt.wallet_authorize_expired`, `Basalt.wallet_claim_expired`, `Basalt.wallet_execute_expired` | `Basalt.wallet_all_expired_witness`, `Basalt.wallet_expiry_witness`, `Basalt.wallet_claim_witness`, `Basalt.wallet_withdraw_witness` |
| `Basalt.wallet_withdraw_total`, `Basalt.wallet_authorize_total`, `Basalt.wallet_claim_total`, `Basalt.wallet_execute_total`, `Basalt.Sequence.refusal_unchanged` | `Basalt.wallet_withdraw_witness`, `Basalt.wallet_install_witness`, `Basalt.wallet_claim_witness`, `Basalt.wallet_execute_witness`, `Basalt.Sequence.witness_replay_refusal`, `Basalt.Sequence.witness_separated_replay` |
| `Basalt.held_result`, `Basalt.meta_result`, `Basalt.meta_flags_result`, `Basalt.uniform_total`, `Basalt.refund_result`, `Basalt.decode_total`, `Basalt.encode_total` | `Basalt.balances_witness`, `Basalt.meta_witness`, `Basalt.uniform_negative`, `Basalt.short_base_decode_witness`, `Basalt.short_base_encode_witness` |
| `Basalt.withdraw_message_total`, `Basalt.plan_message_total`, `Basalt.pay_message_total`, `Basalt.execute_header_total` | `Basalt.withdraw_message_bytes_witness`, `Basalt.plan_message_bytes_witness`, `Basalt.pay_message_bytes_witness`, `Basalt.execute_header_bytes_witness`. |
| `Basalt.claim_matches_or_collision` | `Basalt.claim_commitment_witness` supplies a successful claim, its matching intent and a different amount with the same test hash. |
| `Basalt.wallet_authorize_plan_result`, `Basalt.wallet_authorize_success`, `Basalt.wallet_claim_base_refused`, `Basalt.wallet_claim_success`, `Basalt.wallet_withdraw_success`, `Basalt.wallet_execute_success` | `Basalt.wallet_install_witness`, `Basalt.wallet_replace_witness`, `Basalt.wallet_cancel_witness`, `Basalt.wallet_base_cancel_witness`, `Basalt.wallet_base_plan_guards_witness`, `Basalt.wallet_claim_keep_witness`, `Basalt.wallet_claim_witness` |
| `Basalt.wallet_withdraw_base`, `Basalt.wallet_authorize_base`, `Basalt.wallet_execute_base`, `Basalt.wallet_claim_success` | `Basalt.wallet_base_rent_witness`, `Basalt.wallet_base_cancel_witness`, `Basalt.Sequence.witness_execute`, `Basalt.wallet_claim_witness` |
| Vault format | `Basalt.valid_base_witness`, `Basalt.valid_plan_witness`, `Basalt.bad_magic_witness`, `Basalt.receipt_length_witness` |
| Vault writes | `Basalt.vault_roundtrip_witness`, `Basalt.valid_noncanonical_base_witness`, `Basalt.short_base_encode_witness` |
| Identity bytes | `Basalt.vault_roundtrip_witness`, `Basalt.bad_magic_encode_witness`, `Basalt.bad_magic_not_repaired` |
| Round trip | `Basalt.vault_roundtrip_witness`, `Basalt.valid_noncanonical_base_witness`, `Basalt.bad_magic_not_repaired` |
| Metas | `Basalt.meta_witness` |
| Uniformity | `Basalt.uniform_empty`, `Basalt.uniform_duplicates`, `Basalt.uniform_positive`, `Basalt.uniform_negative` |
| Layout | `Basalt.withdraw_message_bytes_witness`, `Basalt.plan_message_bytes_witness`, `Basalt.pay_message_bytes_witness`, `Basalt.execute_header_bytes_witness` |
| Tags | `Basalt.fixed_messages_distinct_witness` compares actual fixed-length builder outputs. |
| Execute suffix | `Basalt.execute_suffix_ne_withdraw_message_witness`, `Basalt.execute_suffix_ne_plan_message_witness`, `Basalt.execute_suffix_ne_pay_message_witness`. Their suffixes have 8, 0 and 3 bytes respectively. The withdrawal and payment comparisons use equal-length byte strings. |
| `Basalt.wallet_trace`, `Basalt.Sequence.runs_exist`, `Basalt.Sequence.runs_trace`, `Basalt.Sequence.trace_total` | `Basalt.wallet_trace_witness`, `Basalt.Sequence.witness_trace` |
| `Basalt.Sequence.runs_nonce`, `Basalt.Sequence.runs_positive`, `Basalt.Sequence.separated_replay` | `Basalt.Sequence.witness_first_success`, `Basalt.Sequence.witness_rent_boundary`, `Basalt.Sequence.witness_replay_refusal` |
| `Basalt.Sequence.runs_total`, `Basalt.Sequence.paid_total`, `Basalt.Sequence.other_recipient` | `Basalt.Sequence.witness_conservation`, `Basalt.wallet_other_recipient_witness` |
| `Basalt.Sequence.runs_rent`, `Basalt.Sequence.attempt_success` | `Basalt.Sequence.witness_rent`, `Basalt.Sequence.witness_authorize`, `Basalt.Sequence.witness_claim` |

The constant-hash commitment and plan examples exercise the collision alternative; they are not claims of SHA-256 collision resistance. The noncanonical base example shows that base storage reads back zero head and expiry, and the malformed-magic example shows that encoding does not repair magic.

## Additional wallet contracts

| Theorem | Conditions and conclusion |
| --- | --- |
| `Basalt.execute_header_total` | Execution header encoding succeeds for every scope, sponsor, nonce, expiry, target, and account count. |
| `Basalt.plan_message_total` | Plan message encoding succeeds for every scope, sponsor, nonce, expiry, and head. |
| `Basalt.withdraw_message_total` | Withdrawal message encoding succeeds for every scope, sponsor, recipient, amount, nonce, and expiry. |
| `Basalt.execute_header_injective` | Equal successful execution headers determine scope, sponsor, nonce, expiry, target and metadata count. |
| `Basalt.plan_message_injective` | Equal successful plan encodings determine scope, sponsor, nonce, expiry and head. |
| `Basalt.withdraw_message_injective` | Equal successful withdrawal encodings determine scope, sponsor, recipient, amount, nonce and expiry. |
| `Basalt.execute_header_bytes` | The 225-byte header is the execution tag, four-field scope, sponsor, nonce, expiry, target and count, in that order. |
| `Basalt.plan_message_bytes` | The 221-byte request is the plan tag, four-field scope, sponsor, nonce, expiry and head, in that order. |
| `Basalt.withdraw_message_bytes` | The 233-byte request is the withdrawal tag, four-field scope, sponsor, recipient, amount, nonce and expiry, in that order. |
| `Basalt.execute_suffix_ne_pay_message` | No suffix appended to a successfully encoded execution header equals a successfully encoded payment message, even across different scopes. |
| `Basalt.execute_suffix_ne_plan_message` | No suffix appended to a successfully encoded execution header equals a successfully encoded plan message, even across different scopes. |
| `Basalt.execute_suffix_ne_withdraw_message` | No suffix appended to a successfully encoded execution header equals a successfully encoded withdrawal message, even across different scopes. |
| `Basalt.fixed_messages_distinct` | Byte arrays of lengths 233, 221, and 228 are pairwise unequal. |
| `Basalt.request_tags` | The exact request labels are Basalt/withdraw/3, Basalt/plan/3, Basalt/execute/3 and Basalt/pay/2. |
| `Basalt.EntryLedger.sponsor_signs_result` | An acting sponsor needs the signer privilege of its own account reference. |
| `Basalt.EntryLedger.authorize_result` | The entire production authorize handler equals the shell on every representable input. |
| `Basalt.EntryLedger.authorize_store_result` | Optional resize and storage agree with the shell on the refusal class or the complete successful ledger. |
| `Basalt.EntryLedger.begin_result` | For distinct sponsor and receipt indices, begin agrees with the shell on the refusal class or complete successful ledger for every field layout. |
| `Basalt.EntryLedger.handler_results` | The eight production handlers implement the ledger transitions on their dispatch domains. |
| `Basalt.EntryLedger.raw_plan_history_conforms_or_collision` | If a successful authorization installs the canonical fold of the supplied payment list, its stated annotated continuation preserves the tracked state and follows the plan, or exhibits distinct payment encodings with equal digests. |
| `Basalt.EntryLedger.raw_congr` | Equalities for individual handlers extend to every raw instruction and account slice. |
| `Basalt.EntryLedger.execute_fields_continue` | The actual execute parser reaches its continuation on the exact local slice equations. |
| `Basalt.EntryLedger.execute_parsed_result` | Given a successful field parse, the ordered vault, receipt, target, sponsor and extras, matching call data, at most 64 accounts and the local signed-hash equation, the continuation agrees with the shell on the refusal class or complete successful ledger. |
| `Basalt.EntryLedger.execute_result` | On the ordered vault, receipt, target, sponsor and extras with pairwise-distinct indices and at most 64 accounts, execute agrees with the shell on the refusal class or complete successful ledger. |
| `Basalt.EntryLedger.execute_parse_refusal` | Every refused field layout returns the instruction error and leaves state untouched. |
| `Basalt.EntryLedger.initialize_result` | For three pairwise-distinct role indices, initialization agrees with the shell on the refusal class or complete successful ledger. |
| `Basalt.EntryLedger.load_result` | Production loading agrees with every shell result and preserves the ledger. |
| `Basalt.EntryLedger.execute_short_fields` | The production execute handler refuses a truncated header without changing the ledger. |
| `Basalt.EntryLedger.withdraw_length_refusal` | A non-24-byte withdrawal is refused before runtime account operations. |
| `Basalt.EntryLedger.advance_result` | The advance handler agrees for arbitrary representable fields and distinct accounts. |
| `Basalt.EntryLedger.close_overlength` | The extracted close handler refuses a seed longer than 32 bytes before reading either account, even when both references have the same index. |
| `Basalt.EntryLedger.close_result` | The close handler agrees for arbitrary representable fields and distinct accounts. |
| `Basalt.EntryLedger.sponsored_array_result` | Begin and advance pass all sixteen bytes of their parsed seed to the shared check. |
| `Basalt.EntryLedger.sponsored_result` | Sponsored checks agree, including every refusal, without account mutation. |
| `Basalt.EntryLedger.rent_floor_result` | For a representable length with 128 + length ≤ U64.max, the extracted helper returns the effective floor at that length. |
| `Basalt.EntryLedger.rent_floor_success` | When 128 + length ≤ U64.max, the rate is available and its product with 128 + length fits a u64, the helper returns the available SDK minimum. |
| `Basalt.EntryLedger.rent_minimum_failure` | For an available rate and 128 + length ≤ U64.max, an unavailable SDK minimum gives a zero floor. |
| `Basalt.EntryLedger.rent_product_overflow` | For an available rate and 128 + length ≤ U64.max, the floor is zero when (128 + length) times that rate exceeds U64.max. |
| `Basalt.EntryLedger.rent_read_failure` | A failed rent read gives a zero floor. |
| `Basalt.EntryLedger.dispatch_authorize` | Opcode 2 retains its explicit sponsor. |
| `Basalt.EntryLedger.dispatch_execute` | Execute receives the entire account slice, including every extra account in order. |
| `Basalt.EntryLedger.dispatch_withdraw` | Four-account withdrawal retains its explicit sponsor. |
| `Basalt.EntryLedger.dispatch_withdraw_self` | Three-account withdrawal uses its recipient as sponsor. |
| `Basalt.EntryLedger.execute_short` | Short execute fields always return the instruction-data error before account access. |
| `Basalt.EntryLedger.withdraw_result` | For distinct vault and recipient indices, withdrawal agrees with the shell on the refusal class or complete successful ledger. |
| `Basalt.Shell.AuthWitness.action_crossing` | Different actions use actual extracted bytes and the same accepted receipt. |
| `Basalt.Shell.AuthWitness.integrity` | The concrete fixture ledger satisfies receipt integrity under its guarded synthetic crypto. |
| `Basalt.Shell.AuthWitness.layout` | The concrete test crypto satisfies receipt layout, uniqueness of accepted binding and blank-state rejection, using guarded 93-byte verifier inputs. |
| `Basalt.execute_header_bytes_witness` | With zero scope and a distinct sponsor, the fixed 225-byte execute header encodes tag, scope, sponsor, little-endian nonce and expiry, target and count in order. |
| `Basalt.plan_message_bytes_witness` | With zero scope and a distinct sponsor, the fixed 221-byte plan encodes tag, scope, sponsor, little-endian nonce and expiry, and head in order. |
| `Basalt.withdraw_message_bytes_witness` | With zero scope and a distinct sponsor, the fixed 233-byte withdrawal encodes tag, scope, sponsor, recipient, and little-endian amount, nonce and expiry in order. |
| `Basalt.execute_suffix_ne_pay_message_witness` | With zero scope and a distinct execute sponsor, the 225-byte header followed by three zero bytes differs from the 228-byte payment. |
| `Basalt.execute_suffix_ne_plan_message_witness` | With zero scope and a distinct sponsor, the fixed execute header with an empty suffix differs from the plan message. |
| `Basalt.execute_suffix_ne_withdraw_message_witness` | With zero scope and a distinct sponsor, the fixed execute header followed by eight zero bytes differs from the withdrawal message. |
| `Basalt.fixed_messages_distinct_witness` | With zero scope and a distinct sponsor for the signed requests, the fixed withdrawal, plan and payment encodings succeed and are pairwise unequal. |
| `Basalt.EntryLedger.raw_execute_witness` | The production execute fixture passes the vault as writable and signing to the callee. |
| `Basalt.EntryLedger.raw_malformed_witness` | The same production opcode with an empty body refuses the instruction. |
| `Basalt.Sequence.witness_authorize` | In the plan fixture, authorization at slot one expands the 210-lamport base vault, installs the nonzero head with expiry ten, and advances the nonce to one. |
| `Basalt.Sequence.witness_execute` | Rust execute nonvacuity proves only its authenticated pre-CPI wallet transition. |
| `Basalt.Sequence.witness_first_success` | In the sequence fixture, the first 100-lamport withdrawal succeeds at slot one, leaving vault balance 110, recipient balance 100, and nonce one. |
| `Basalt.Sequence.witness_rent_boundary` | In the sequence fixture, the second 100-lamport withdrawal at slot two leaves the vault at rent ten, the recipient at 200, and the nonce at two. |
| `Basalt.Sequence.witness_replay_refusal` | In the sequence fixture with an always-accepting verifier, retrying the original nonce-zero withdrawal at slot three after two withdrawals is refused. |
| `Basalt.Shell.Active.authorize_dispatch` | Raw authorization with vault, receipt and signing sponsor returns the concrete planned ledger. |
| `Basalt.Shell.Active.authorize_handler` | The sponsor-bearing authorization handler succeeds and identifies the loaded vault and installed plan. |
| `Basalt.Shell.Active.begin_dispatch` | The nominal sponsored begin instruction installs the concrete started receipt bytes. |
| `Basalt.Shell.Active.exact_plan_message` | The accepted plan message is exactly the canonical encoding for the concrete scope, sponsor, nonce, expiry and head. |
| `Basalt.Shell.Active.initialize_dispatch` | Raw initialization with payer, vault and System roles produces the concrete initialized ledger. |
| `Basalt.Shell.Active.malformed_dispatch` | Execute opcode-only data with four role accounts returns an instruction error. |
| `Basalt.Shell.Active.malformed_rollback` | Committing the malformed execute result leaves the entire input ledger unchanged. |
| `Basalt.Shell.Active.plan_handler` | The selected concrete plan certificate is returned by the sponsor-bearing authorization handler. |
| `Basalt.Shell.Active.plan_preimage` | The accepted plan bytes concatenate the plan tag, scope, sponsor, nonce, expiry and head exactly. |
| `Basalt.Shell.Active.planned_reachable` | The concrete initialized, begun and authorized ledger is reachable by the stated raw instructions. |
| `Basalt.Shell.Active.reachable_nonempty_refusal` | Exhibits a reachable 121-byte vault with nonce 1 and a nonzero plan expiring at 90 whose malformed execute instruction is refused and commits no change. |
| `Basalt.Shell.Active.sponsor_collision_witness` | Two distinct signing sponsors select the same receipt under the fixture's constant hash. |
| `Basalt.Shell.Cases.authorize_dispatch` | For every callee and matching oracle in the fixture, authorize at slot 90 with the vault, receipt and signing sponsor returns the planned ledger. |
| `Basalt.Shell.Cases.authorize_handler` | The sponsor-bearing authorization handler succeeds and identifies the loaded vault and installed plan. |
| `Basalt.Shell.Cases.claim_core` | The concrete three-lamport claim returns the stated updated vault and recipient balances. |
| `Basalt.Shell.Cases.claim_handler` | The concrete claim handler succeeds and produces the stated payment certificate. |
| `Basalt.Shell.Cases.execute_dispatch` | There exists Executed from Cases.planned at slot 90 under the permitted identity callee such that raw execute succeeds and its invoked entries are exactly one writable/signing vault entry. |
| `Basalt.Shell.Cases.execute_handler` | The four-role execution handler succeeds with the single writable/signing vault CPI entry and the stated stored ledger. |
| `Basalt.Shell.Cases.execute_preimage` | The concrete execution header concatenates its tag, scope, signing sponsor, nonce, expiry, target and metadata count. |
| `Basalt.Shell.Cases.flags_result` | Metadata byte 192 resolves to the stated writable/signer flags for a four-account outer list. |
| `Basalt.Shell.Cases.layout` | The concrete test crypto satisfies receipt layout, uniqueness of accepted binding and blank-state rejection, using guarded 93-byte verifier inputs. |
| `Basalt.Shell.Cases.malformed_dispatch` | For every fixture callee and oracle, execute with only the opcode and the vault, receipt, target and sponsor returns an instruction-data error on the planned ledger. |
| `Basalt.Shell.Cases.malformed_rollback` | For every callee/oracle, committing the malformed execute dispatch on Cases.planned returns that exact ledger. |
| `Basalt.Shell.Cases.meta_result` | Metadata byte 192 selects outer index zero, requesting writability and signer privilege among four outer accounts. |
| `Basalt.Shell.Cases.metas_result` | The four-account outer list resolves the concrete metadata byte to its vault reference. |
| `Basalt.Shell.Cases.plan_handler` | The selected concrete plan certificate is returned by the sponsor-bearing authorization handler. |
| `Basalt.Shell.Cases.plan_preimage` | The accepted plan bytes concatenate the plan tag, scope, sponsor, nonce, expiry and head exactly. |
| `Basalt.Shell.Cases.planned_signature` | The synthetic receipt in the planned ledger accepts any supplied message under the fixture key. |
| `Basalt.Shell.Fixture.nominal_request_length` | The nominal sponsor-bound withdrawal message is exactly 233 bytes. |
| `Basalt.Shell.Fixture.other_scope_length` | Changing the fixture signing domain preserves the sponsor-bound withdrawal message length of 233 bytes. |
| `Basalt.Shell.Fixture.stages` | The synthetic crypto starts on the blank 93-byte receipt, then advances the actual five-layer and two-layer fragments to the verified state. |
| `Basalt.Shell.Fixture.withdraw_message_result` | Canonical withdrawal encoding succeeds for the concrete scope, sponsor and recipient and equals the fixture request bytes. |
| `Basalt.Shell.Cases.late_execute_refusal` | In the planned shell fixture, a runtime refusal during execute returns the runtime error and commits the unchanged entry ledger with its nonzero head and expiry 90. |
| `Basalt.Shell.Cases.plan_history_examples` | The constant-hash shell fixture successfully authorizes and claims a plan matching a three-lamport intent while also exhibiting collision evidence for the alternative four-lamport intent. |
| `Basalt.Shell.Fixture.nominal_complete` | The six-instruction fixture has sound conforming receipts and reaches a ledger with balances 1007, 97, 43, and zero at positions zero, one, three, and four, a cleared System-owned receipt, and decoded vault nonce one. |
| `Basalt.Shell.Fixture.nominal_initialize` | The raw nominal initialize instruction produces the expected initialized ledger. |
| `Basalt.Shell.Fixture.nominal_withdraw` | The four-role nominal withdrawal leaves vault 97, recipient 43, and encoded nonce one. |
| `Basalt.Shell.Fixture.nominal_begin` | The raw nominal sponsored begin installs the concrete started receipt state. |
| `Basalt.Shell.Fixture.nominal_close` | Given the stated sponsor/verified-receipt cells, raw close credits sponsor 1007 and clears the receipt. |
| `Basalt.Sequence.attempt_success` | A successful attempt uses the current nonce, increments it once, is authorized, conserves projected funds, and preserves any initial rent safety and positive vault balance. |
| `Basalt.Sequence.attempt_total` | Rust withdraw, authorize, claim and execute each return a success or refusal in the ledger. Hash and verifier answers are parameters. |
| `Basalt.Shell.canonical_signed_injective` | Two canonical signed requests producing identical bytes are equal as complete requests, including their sponsor. |
| `Basalt.Shell.execute_preimage_injective` | Equal complete execute preimages determine the fixed header and the entire suffix. |
| `Basalt.Shell.execute_fields_injective` | For two parsed execute requests with successfully encoded headers, equality of the complete preimages determines the ordered list of resolved addresses and encoded flag bytes, and all trailing call data. |
| `Basalt.Shell.Success.active_of_lends` | An invoked entry requesting a signer bit absent from its outer reference identifies its account as the active vault. |
| `Basalt.Shell.SystemAllocation.owned_unchanged` | A modeled System allocation preserves the complete cell at every index already owned by Basalt. |
| `Basalt.Shell.Success.active_authority` | For an active successful instruction, input receipt integrity, layout and soundness establish canonical authority and the explicit signature/collision alternatives. |
| `Basalt.Shell.Success.outside_vault` | At every other existing vault the complete byte slice and owner survive. Lamports may be credited, including by the callee. Initialization is covered only as an operation on other vaults. |
| `Basalt.Shell.Executed.basalt_other` | During a permitted execute, any other Basalt-owned account retains owner and bytes. |
| `Basalt.Shell.Executed.basalt_preserved` | Basalt-owned bytes after store cannot be changed by this distinct target. |
| `Basalt.Shell.Executed.conservation` | A successful execute conserves total ledger lamports. |
| `Basalt.Shell.Executed.core_facts` | The successful execution certificate satisfies the extracted core execute-success facts. |
| `Basalt.Shell.Executed.decoder` | The final ledger decodes the advanced nonce and cleared plan, preserving domain/key/bump. |
| `Basalt.Shell.Executed.nondecrease` | The successful post-CPI held check leaves the vault balance at least its input balance, independently of ownership assumptions. |
| `Basalt.Shell.Executed.owned_nondecrease` | A permitted callee cannot debit any account owned by Basalt. |
| `Basalt.Shell.Executed.same_resolution` | The metadata resolved for receipt verification equals the metadata actually passed to CPI. |
| `Basalt.Shell.Executed.signed_invocation` | The receipt equation binds the same resolved addresses that are passed to CPI. |
| `Basalt.Shell.Executed.unchanged` | The vault store alters only the vault. The CPI preserves cells that are omitted or read-only. |
| `Basalt.Shell.Executed.vault_data` | The successful execute output retains the stored vault bytes despite the permitted CPI. |
| `Basalt.ShellHistory.authorized_state` | If a successful authorization head equals the intended payment fold, its resulting ledger satisfies the tracked plan state for those payments and expiry. |
| `Basalt.ShellHistory.plan_history_conforms_or_collision` | Given an observed authorization installing the supplied intended payment fold and an annotated continuation history, that history preserves tracked state and conforms to the payments or supplies unequal payment encodings with equal hashes. |
| `Basalt.ShellHistory.success_conformance` | Given a tracked pre-state and a valid plan annotation, success yields the next tracked state and a matching event, or a collision. |
| `Basalt.Shell.Initialized.enrollment_record` | Successful enrollment turns an empty System-owned vault at the returned PDA into an 81-byte program-owned record with the supplied domain, key and bump, nonce zero, base allocation, and zero plan fields. |
| `Basalt.Shell.Executed.integrity` | Execute preserves initial receipt integrity. Permitted.reassigned supplies zero-filled data for accounts newly assigned to Basalt. |
| `Basalt.Shell.Success.integrity` | Under ReceiptLayout, each successful handler preserves receipt integrity from its input ledger to its output. |
| `Basalt.Shell.Success.only_initialization` | A non-initialization success cannot create a new program-owned decodable vault. |
| `Basalt.Shell.Success.wallet_receipt` | Wallet instructions retain old receipt data and owner, including CPI-visible receipts. |
| `Basalt.Shell.close_reallocate_receipt` | After close, a nonexecutable target is an empty System cell that can be allocated as a blank receipt. |
| `Basalt.Shell.ReceiptChange.vault_cell` | Begin and advance preserve every decodable wallet cell in full. Close preserves each such cell away from the sponsor. For distinct sponsor and target indices, `Basalt.Shell.ReceiptChange.balances` gives the sponsor’s refund. |
| `Basalt.Shell.sponsors_share_only_collision` | If two sponsored receipts share an account but differ in sponsor or seed, their sponsor-seed-program byte strings are distinct SHA-256 preimages with the same hash. |
| `Basalt.Shell.Success.consumed_vault` | The active vault remains enrolled at the incremented nonce. |
| `Basalt.Shell.Success.frame` | Every account outside the actual input set retains its entire cell. |
| `Basalt.Shell.Success.vault_identity` | Existing Basalt-owned vaults retain owner and identity bytes through every success. |
| `Basalt.Shell.Success.vault_resize` | A changed allocation of an existing vault is precisely an authorize growth from 81 to 121. |
| `Basalt.Shell.Withdrawn.exit_rent` | For distinct vault and recipient indices, the withdrawal leaves a positive vault balance covering its effective floor at the exit data length. |
| `Basalt.Shell.load_complete` | The source checks accept every value satisfying the loaded record interface. |
| `Basalt.Shell.ReceiptChange.integrity` | Given ReceiptLayout and initial receipt integrity, begin, advance and close preserve integrity. `Basalt.Shell.ReceiptChange.transition` gives the System owner after close for distinct sponsor and target indices. |
| `Basalt.Shell.ReceiptChange.receipt_input` | Successful receipt writes retain the program-owner check. |
| `Basalt.Shell.ReceiptChange.seed_length` | Successful begin and advance use 16 seed bytes. Every successful receipt operation uses at most 32. |
| `Basalt.Shell.ReceiptChange.target_not_decodable` | Neither verifier input nor a close target can decode as a wallet. |
| `Basalt.Shell.ReceiptChange.transition` | For distinct sponsor and receipt indices, begin and advance install the bytes returned by start or step. Close gives the checked sponsor refund, an empty System-owned target and sponsor writability. |
| `Basalt.Shell.ReceiptChange.vault_unchanged` | Decoded wallets keep owner and data, including a sponsor receiving a refund. |
| `Basalt.Shell.closeReceipt_kind` | A successful close handler can only return the close constructor. |
| `Basalt.Shell.closeReceipt_overlength` | Close refuses seeds exceeding Solana's 32-byte bound before account access. |
| `Basalt.Shell.Authorized.authentication` | Successful signed action evidence identifies Basalt ownership of its receipt and the accepted key/binding proof for the canonical message digest. |
| `Basalt.Shell.Authorized.balances` | Successful plan authorization preserves every account balance. |
| `Basalt.Shell.Authorized.core` | The successful account certificate satisfies the corresponding extracted core success facts. |
| `Basalt.Shell.Authorized.decoded` | The installed vault decodes to the authorized nonce, head, expiry and allocation while retaining its enrollment identity. |
| `Basalt.Shell.Authorized.total` | Successful plan authorization conserves total finite-ledger lamports. |
| `Basalt.Shell.Withdrawn.authentication` | Successful signed action evidence identifies Basalt ownership of its receipt and the accepted key/binding proof for the canonical message digest. |
| `Basalt.Shell.Withdrawn.balances` | Given Withdrawn and distinct vault/recipient indices, the exit vault plus amount equals its old balance, recipient receives that exact amount, and the vault remains positive and covers modeled rent for its input allocation length. |
| `Basalt.Shell.Withdrawn.core` | The successful account certificate satisfies the corresponding extracted core success facts. |
| `Basalt.Shell.Withdrawn.decoded` | With distinct vault and recipient indices, the updated withdrawal record decodes with the new nonce and preserves its enrollment identity. |
| `Basalt.Shell.Withdrawn.total` | With distinct vault and recipient indices, withdrawal conserves total ledger lamports. |
| `Basalt.Shell.Success.active_role` | For a success with an active wallet index, the first reference in the certificate’s inputs has that index. |
| `Basalt.Shell.authorize_fields` | A successful authorization certificate retains exactly the supplied raw field bytes. |
| `Basalt.Shell.close_fields` | A successful close certificate retains exactly the supplied raw seed bytes. |
| `Basalt.Shell.execute_account_bounds` | An admitted execute instruction has at most 64 outer accounts and 61 CPI entries. The role list from `Basalt.Shell.run_envelope` has four fixed accounts, leaving room for at most 60 extras. |
| `Basalt.Shell.route_count_refused` | Each recognized tag enforces its own account-list shape. |
| `Basalt.Shell.route_wire` | A returned route certificate retains tag, account roles, and the original parameter bytes. |
| `Basalt.Shell.run_short_plan_refused` | A nonempty one-byte plan envelope is refused before loading any account state. |
| `Basalt.Shell.withdraw_fields` | A successful withdrawal certificate retains exactly the supplied raw field bytes. |
| `Basalt.EntryLedger.raw_withdraw_self_effects` | A successful three-account raw withdrawal pays its signing recipient, debits the vault by the same amount, and preserves every other complete cell. |
| `Basalt.Shell.Authorized.sponsor_bound` | Authorization binds the signing third account to the accepted plan request. |
| `Basalt.Shell.Executed.sponsor_bound` | Execute binds the signing fourth account to the accepted header and resolved call suffix. |
| `Basalt.Shell.Withdrawn.sponsor_bound` | Both withdrawal shapes bind the sponsor that signed to the bytes accepted by the receipt. |
| `Basalt.Shell.canonical_other_sponsor` | The same request bytes cannot decode as a canonical request for another sponsor. |
| `Basalt.Shell.signed_other_sponsor_refused` | With both collision alternatives excluded, the same receipt and key refuse another sponsor. |
| `Basalt.EntryLedger.raw_eq_dispatch` | For every input ledger, account slice and instruction, the extracted dispatcher and the public account dispatcher return the same result. |
| `Basalt.EntryLedger.raw_authorization` | On a reachable ledger with receipt layout and soundness, a successful non-init instruction supplies authority for a decoded Basalt vault whose bytes it changes, whose balance it debits, or whose signer bit an execute entry requests while the outer reference lacks it. |
| `Basalt.Shell.ReceiptChange.balances` | For distinct participants, begin and advance preserve balances. Close credits the sponsor with the full target balance and leaves the target at zero. |
| `Basalt.Shell.ReceiptChange.others` | A receipt operation preserves every complete cell outside the sponsor and receipt positions. |
| `Basalt.Shell.signed_scope_crossing` | For a fixed key and receipt, acceptance of canonical requests in two distinct scopes requires a collision in the request hash or the wallet-context frame. |
| `Basalt.withdraw_plan_tag_separation` | The Basalt/withdraw/3 and Basalt/plan/3 prefixes produce different byte strings for every pair of suffixes. |
| `Basalt.withdraw_pay_tag_separation` | The Basalt/withdraw/3 and Basalt/pay/2 prefixes produce different byte strings for every pair of suffixes. |
| `Basalt.withdraw_execute_tag_separation` | The Basalt/withdraw/3 and Basalt/execute/3 prefixes produce different byte strings for every pair of suffixes. |
| `Basalt.plan_pay_tag_separation` | The Basalt/plan/3 and Basalt/pay/2 prefixes produce different byte strings for every pair of suffixes. |
| `Basalt.plan_execute_tag_separation` | The Basalt/plan/3 and Basalt/execute/3 prefixes produce different byte strings for every pair of suffixes. |
| `Basalt.pay_execute_tag_separation` | The Basalt/pay/2 and Basalt/execute/3 prefixes produce different byte strings for every pair of suffixes. |
