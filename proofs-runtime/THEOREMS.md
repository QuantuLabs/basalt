# Runtime bridge theorems

Names below are in `Basalt.RuntimeBridge`. Close, withdrawal and claim cover successful outer instructions. Initialization covers the native System subcalls through assignment. The close fixture uses a named constant digest.

## Representation

| Lean name | Checked statement |
| --- | --- |
| `runtime_bytes` | Runtime bytes survive an extracted-byte round trip. |
| `shell_bytes` | Extracted bytes survive a runtime-byte round trip. |
| `pubkey_address` | Decoding and re-encoding a runtime address preserves all 32 bytes. |
| `address_pubkey` | Encoding and decoding an extracted address preserves it. |
| `system_pubkey` | The Shell System address encodes to the runtime System program ID. |
| `linked_hash` | The extracted verifier and Solanalib SHA-256 use the same function on the same bytes. |
| `find_pda_canonical` | A successful runtime PDA search returns a derivable address and the greatest working bump. The search tries 255 down to 1. |
| `word64_val` | A runtime natural number below 2⁶⁴ retains its value in a Shell u64. |
| `world_canonical` | The world built from the runtime satisfies the public Shell canonical-PDA condition. |
| `rent_clock` | Bounded rent and clock values project exactly. A coherent runtime supplies their cached byte prefixes. |
| `shell_cell_rep` | A well-formed runtime account yields the same owner, lamports, logical bytes and executable bit in the Shell. |
| `represented_entry` | A bounded account table with distinct keys and matching lengths has a represented Shell ledger. |
| `frame_refs` | Re-encoding all in-range invocation references preserves indices, order, signer and writable bits. |
| `frame_nodup` | The Shell duplicate predicate is equivalent to distinct runtime transaction indices in the frame. |
| `represented_invocation` | One transaction and frame supply the represented cells, executing program key, ordered references and instruction bytes. |
| `missing_cell_witness` | The runtime missing-account record represents an empty, nonexecutable System cell. |
| `repeated_frame_witness` | Two views of index zero fail the Shell duplicate predicate. |

## CloseBuffer

| Lean name | Checked statement |
| --- | --- |
| `close_layout` | Two distinct close accounts produce a full sponsor record followed by a full receipt record. |
| `sponsor_offset` | The sponsor record starts at byte 8. |
| `receipt_offset` | The receipt starts after the sponsor record, including reserved backing and padding. |
| `close_buffer_store_region` | Three successful memory-L stores produce the exact copied buffer for close and preserve the other invocation state. |
| `close_buffer_slice_unchanged` | Every slice disjoint from the three close writes retains its serialized bytes. |
| `close_buffer_receipt_backing` | Close preserves the original receipt data in its backing region. |
| `close_buffer_zero_header` | The final buffer has 48 zeros across receipt owner, lamports and length. |
| `close_buffer_receipt_vals` | Loader read-back sees a System-owned receipt, zero lamports and zero logical bytes. |
| `close_buffer_sponsor_vals` | Loader read-back sees the credited sponsor and its original owner, length and bytes. |
| `receipt_entry_padding` | The fresh receipt record has a zero four-byte resize counter. |
| `close_buffer_resize_counter` | Closing a 93-byte receipt writes the little-endian i32 representation of −93. |
| `close_buffer_receipt_tail` | The receipt bytes beginning at its data offset, including reserved backing, are unchanged. |
| `close_layout_witness` | Two concrete, distinct instruction references yield the two nonduplicate slots. |
| `close_buffer_sponsor_nonzero` | A positive refund is visible as a nonzero sponsor balance in the loader buffer. |

## CloseEntry

| Lean name | Checked statement |
| --- | --- |
| `CloseReads.separate` | The accepted runtime duplicate check distinguishes the sponsor and receipt positions. |
| `close_dispatch` | The checked runtime inputs, SHA-256 match and bounded balance addition produce a successful raw Shell close dispatch and its refund ledger. |

## Execution

| Lean name | Checked statement |
| --- | --- |
| `trace_readback` | A successful runtime invocation containing account stores, loads and SHA-256 reads ends with loader read-back of exactly its ordered stores. |
| `readback_account` | A successful ABI-v1/L per-account read-back applies lamports, data and owner in order, accounts for the balance delta, and marks a reassigned account as touched. |
| `Represents.of_accounts` | Unchanged transaction keys and accounts preserve the represented ledger across metadata updates. |
| `close_guard_release` | An initial account lease is free. Releasing the last shared or exclusive lease preserves the cell and restores its free lease. |
| `shared_guard_witness` | Releasing one of two shared guards leaves one shared guard. |
| `instruction_body` | A successful instruction has an admitted frame, successful program execution and accepted pop. |
| `sbf_run` | Successful execution of the selected SBF code supplies an emitted run and a successful runtime invocation. |

## Commit

| Lean name | Checked statement |
| --- | --- |
| `commit_at` | A unique message key keeps its old bank record when unsaved. A save removes a zero-balance account and stores the whole positive-balance record. |
| `refusal_keeps_account` | On any failed bank processing path, a key distinct from the fee payer and any validated durable nonce keeps its entire pretransaction record. |
| `rollback_payer_witness` | With a two-lamport stored payer and a one-lamport validated payer, ordinary rollback stores one lamport at the payer address. |

## Close

| Lean name | Checked statement |
| --- | --- |
| `close_readback` | The successful ordered loader read-back represents the exact close ledger, conserves loaded lamports and touches the receipt. |
| `close_invocation` | Every accepted invocation with the checked close inputs and the three stores has a successful Shell dispatch with the same account effects. |
| `close_proc_instruction` | Every successful bound close ProcInstr on an index-coherent entry yields that public Shell dispatch, equal application cells, conserved balances and a touched receipt after pop. |
| `close_guard_byte` | The serialized receipt carries the unborrowed SDK marker 255 at entry and after the close writes. |
| `close_removed` | A final zero-lamport, touched, save-eligible receipt is absent after the runtime commit fold. |
| `close_transaction` | A successful transaction ending in the represented close ledger commits a bank without the touched, eligible receipt at its unique key. |

## CloseWitness

| Lean name | Checked statement |
| --- | --- |
| `CloseFixture.checked_reads` | The concrete fixture meets all close input checks with its constant test digest. |
| `CloseFixture.initial_receipt_free` | The concrete receipt begins with a free data lease. |
| `CloseFixture.credited` | The fixture refund adds the 10-lamport receipt to the 997-lamport sponsor. |
| `CloseFixture.wrong_address_refused` | Changing the receipt key fails the seeded-address check with the same digest. |
| `CloseFixture.offsets` | The fixture serializes the sponsor and receipt records at their specified byte offsets. |
| `CloseFixture.store_sponsor` | The real sponsor balance store succeeds in copied input memory. |
| `CloseFixture.store_counter` | The real receipt resize-counter store succeeds in the state following the sponsor write. |
| `CloseFixture.store_header` | The real 48-byte header clear succeeds following the counter write. |
| `CloseFixture.last_buffer` | The final fixture buffer equals the general close buffer. |
| `CloseFixture.readback` | The loader accepts the concrete buffer and produces the specified transaction state. |
| `CloseFixture.execution` | The runtime executes the three concrete stores and returns success through actual read-back. |
| `CloseFixture.terminal_accounts` | The sponsor holds 1007 lamports, its owner and bytes survive, the receipt is empty and the transaction deltas are zero lamports and −93 bytes. |
| `CloseFixture.backing` | All 93 original nonzero bytes remain in receipt backing after the actual close. |
| `CloseFixture.push_succeeds` | The fixture frame is admitted onto the initially empty instruction stack. |
| `CloseFixture.dispatched` | The loader dispatches the fixture’s executable program under ABI v1. |
| `CloseFixture.pop_succeeds` | Pop accepts the balanced final state, returning control after the instruction. |
| `CloseFixture.instruction_execution` | The concrete fixture executes a complete successful close instruction through Solanalib ProcInstr. |
| `CloseFixture.nonvacuity` | One environment meets the checked close input, admits the restricted three-store program and executes it through pop. |
| `CloseFixture.handler_binding` | The normalized fixture program meets the entire close source-operation contract on every successful run. |
| `CloseFixture.unique_keys` | The three concrete transaction keys are pairwise distinct. |
| `CloseFixture.table_wf` | Every loaded account in the concrete close input satisfies the runtime account bounds. |
| `CloseFixture.program_distinct` | The concrete executable program key differs from the System program. |
| `CloseFixture.fixture_correspondence` | One concrete successful runtime close dispatches on the canonical Shell table and represents the same post-pop accounts. |

## PaymentEntry

| Lean name | Checked statement |
| --- | --- |
| `withdraw_complete` | The parser, load, receipt, decision and encoder observations are sufficient for the public withdrawal handler to return their certificate. |
| `claim_complete` | The parser, load, message hash, decision and encoder observations are sufficient for the public claim handler to return their certificate. |
| `withdraw_dispatch` | The checked withdrawal observations, distinct references and exact opcode and fields yield the public dispatch result. |
| `claim_dispatch` | The checked claim observations, distinct references and exact opcode and fields yield the public dispatch result. |
| `raw_withdraw_entry` | A well-formed runtime table, withdrawal frame and bank slot project to the same entry ledger and raw Shell dispatch. |
| `raw_claim_entry` | A well-formed runtime table, claim frame and bank slot project to the same entry ledger and raw Shell dispatch. |

## PaymentBuffer

| Lean name | Checked statement |
| --- | --- |
| `PaymentBuffer.stores_length` | Successful copied-memory stores preserve the length of the serialized buffer. |
| `PaymentBuffer.stores_slice` | A slice disjoint from every actual store retains its entry bytes. |
| `PaymentBuffer.entry_slice` | A field of a serialized full account record reads the corresponding bytes of that actual record. |
| `PaymentBuffer.payment_balances` | The two ordered balance stores leave the exact little-endian vault and recipient balances in the caller buffer. |
| `PaymentBuffer.vault_vals` | The loader sees the encoded vault data, new balance and original owner and length after the source stores. |
| `PaymentBuffer.recipient_vals` | The loader sees the recipient credit and its original owner, length and data. |
| `PaymentBuffer.unchanged_vals` | A later payment record whose fields are disjoint from the prefix stores retains its entry values. |
| `PaymentBuffer.layout_two` | Two distinct claim references occupy two full loader slots. |
| `PaymentBuffer.records_two` | The two distinct claim records serialize the actual vault and recipient accounts. |
| `PaymentBuffer.layout_three` | Three distinct withdrawal references occupy three full loader slots. |
| `PaymentBuffer.records_three` | The withdrawal records serialize the actual vault, recipient and receipt in order. |
| `PaymentBuffer.payment_records` | For a claim or withdrawal frame the source encode and ordered stores determine every nonduplicate loader value and include slots for both paid accounts. |

## PaymentTrace

| Lean name | Checked statement |
| --- | --- |
| `payment_query_state` | A successful payment hash, PDA, sysvar or modelled copy query preserves the invocation state. |
| `payment_trace_readback` | Solanalib checks every observed load, query and store and synchronizes the buffer left by those stores. |
| `payment_stores_state` | Copied-memory stores preserve the transaction state until loader synchronization. |

## PaymentReadBack

| Lean name | Checked statement |
| --- | --- |
| `readback_permissions` | A successful full record read-back implies the actual runtime permissions and size bounds. A debit or data change requires a writable account owned by the executing program. |
| `readback_slot` | Successful read-back applies each nonduplicate buffer slot once and implies its permissions on the original account. |

## PaymentBank

| Lean name | Checked statement |
| --- | --- |
| `withdraw_exit_rent` | In a represented withdrawal exit, the runtime vault stays positive and covers runtime rent at its actual byte length. |
| `claim_exit_rent` | In a represented claim exit, the runtime vault stays positive and covers runtime rent at its actual byte length. |
| `committed_vault_present` | A funded enrolled vault in a represented committed trace stays positive. Saving writes the whole final account, and a previously present unsaved vault keeps its bank record. |
| `enrolled_vault_committed` | Mainnet enrollment supplies the positive balance. At a represented committed prefix the vault is present in the bank if saved or previously present. |
| `enrollment_bank_presence` | Under every rent schedule, including zero rent, an enrolled vault remains positive at each represented committed prefix and remains in the bank whenever already present or saved. |

## Payments

| Lean name | Checked statement |
| --- | --- |
| `payment_invocation` | A successful payment invocation with the source reads and writes yields public Shell dispatch, equal account effects and a positive rent-covered runtime vault. |
| `payment_proc_instruction` | Every such successful withdrawal or claim through actual push, SBF execution and pop yields a successful dispatch in the canonical runtime world, represented post-pop accounts and a positive rent-covered vault. |

## PaymentWitness

| Lean name | Checked statement |
| --- | --- |
| `PaymentFixture.withdrawal_occurs` | The nominal Shell fixture makes a successful withdrawal with the specified vault and recipient effects. |
| `PaymentFixture.claim_occurs` | The claim fixture pays three lamports, leaves balances 97 and 43 and advances the nonce to two. |
| `PaymentFixture.vault_readback` | The loader applies the program-owned vault debit to 97 and its 81-byte data update. |
| `PaymentFixture.recipient_readback` | The loader credits the System-owned recipient to 43 following the vault update. |
| `PaymentFixture.withdrawal_record_copied` | The actual 81-byte withdrawal encoding is read back on the nominal runtime vault, with both paid balances and zero net lamport and length deltas. |
| `PaymentFixture.foreign_debit_refused` | The loader refuses a debit from an account owned by another program. |
| `PaymentFixture.foreign_write_refused` | The loader refuses a change to the logical bytes of an account owned by another program. |

## InitCpi

| Lean name | Checked statement |
| --- | --- |
| `InitCpi.signer_iff` | Runtime signer derivation on the four vault seeds returns exactly this signer if and only if the stored-bump PDA operation returns this address. |
| `InitCpi.canonical_signer` | Successful canonical search supplies the vault signer computed by invoke_signed. |
| `InitCpi.prepare_vault` | The runtime builds the single writable signer slot at the vault index using the supplied vault PDA signer and the actual caller privileges. |
| `InitCpi.unsigned_vault_refused` | The same signer request from a nonsigning outer vault with no derived signer fails with PrivilegeEscalation. |
| `InitCpi.prepare_transfer` | The top-up frame carries the signing payer first and the writable nonsigning vault second, with no PDA signer. |
| `InitCpi.transfer_data` | The System decoder reads the exact bounded top-up from the 12 emitted bytes. |
| `InitCpi.allocate_data` | The System decoder reads Allocate with a space of 81 bytes. |
| `InitCpi.assign_data` | The System decoder reads Assign with all 32 bytes of the program owner. |
| `InitCpi.prepared_frame` | Successful CPI preparation retains the actual derived signer list, privilege-checked frame and translated account-info list. |
| `InitCpi.cpi_execution` | An actual successful CPI synchronizes into the callee, runs the inner instruction, copies back its result and resumes the caller with that reply. |
| `InitCpi.native_result` | When the selected System builtin decodes an ordinary instruction, every successful program body must return that native processor result. |
| `InitCpi.allocate_process` | The System processor dispatches the prepared signed vault frame to an 81-byte allocation. |
| `InitCpi.assign_process` | The System processor dispatches the signed vault frame to assignment to the decoded owner. |
| `InitCpi.transfer_process` | The System processor dispatches the prepared two-account frame to its bounded native transfer. |
| `InitCpi.signed_vault_frame` | An admitted Allocate or Assign request with the canonical vault seeds and correct lookup yields the exact signed writable vault frame. |
| `InitCpi.payer_transfer_frame` | An admitted top-up with empty signer seeds preserves the outer payer signature and emits exactly the two ordered roles. |

## InitSystem

| Lean name | Checked statement |
| --- | --- |
| `InitSystem.transfer_result` | A successful positive native transfer requires a signing, writable, empty System-owned source, a writable destination, sufficient funds and bounded credit. It changes exactly the two balances. |
| `InitSystem.transfer_zero` | At zero top-up the initialize branch skips the transfer and preserves the whole input state. |
| `InitSystem.allocate_result` | A successful native allocation at 81 requires a signing address and writable empty System account, fills all 81 bytes with zeros and preserves other fields and accounts. |
| `InitSystem.assign_result` | Native assignment changes only the owner. An already-correct owner skips all setters; a changed owner requires a signer, writable System account and zeroed data. |
| `InitSystem.native_calls_witness` | A finite native System sequence executes a transfer, allocation to 81 zero bytes and assignment to the program owner. |
| `InitSystem.allocate_unsigned_control` | The concrete allocation without the requested vault signer is refused. |
| `InitSystem.transfer_funds_control` | The concrete payer cannot transfer more than its balance. |
| `InitSystem.assign_already_owner_control` | Repeating assignment to the existing owner succeeds on the unsigned account and leaves the state unchanged. |

## InitBridge

| Lean name | Checked statement |
| --- | --- |
| `InitBridge.transfer_subcall` | A skipped top-up or successful native System transfer determines the public Shell transfer and matching payer and vault records. |
| `InitBridge.allocate_subcall` | Successful native allocation, the source executable check and canonical vault derivation yield public Shell allocation and the same zero-filled record. |
| `InitBridge.assign_subcall` | Native assignment from a different owner under the canonical vault derivation gives the public Shell owner update and the same account. |

## InitStages

| Lean name | Checked statement |
| --- | --- |
| `InitStages.initialize_complete` | The elementary checks and subcall equations in an initialization certificate imply that the public initialize handler returns it. |
| `InitStages.initialize_from_subcalls` | The successive native System operations and source checks yield successful raw Shell initialization and matching payer and assigned vault at the boundary before the final enrollment stores. |

## InitSignWitness

| Lean name | Checked statement |
| --- | --- |
| `InitSignFixture.serialized_slot` | The real ABI-v1 layout starts with the expected complete vault record at offset 8. |
| `InitSignFixture.canonical_bump` | The named mock hash and curve predicate return the fixture vault at the first search candidate, bump 255. |
| `InitSignFixture.allocate_prepared` | With the actual serialization pointers, the mainnet profile accepts Allocate(81) and produces the one writable signer vault slot. |
| `InitSignFixture.missing_seed_refused` | Removing just the signer seed group causes the same CPI request to return PrivilegeEscalation. |
| `InitSignFixture.outer_vault_unsigned` | The fixture has a nonsigning outer vault, a signing writable inner vault, and executable System and caller accounts. |
