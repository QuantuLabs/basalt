/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Close

/-! # Concrete receipt close runtime execution

A finite ABI-v1 execution with a constant mock digest records the close stores, loader readback
and instruction outcome for the account-model fixture.
-/

open Aeneas.Std Solanalib.Runtime
namespace Basalt.RuntimeBridge.CloseFixture

/-- A fixed-width fixture address, distinguished by its repeated byte. -/
def key (b : UInt8) : Pubkey := ⟨List.replicate 32 b, by simp⟩

/-- The signer and writable sponsor reference in the three-account fixture. -/
def sponsor : Shell.Ref 3 := ⟨⟨0, by decide⟩, true, true⟩

/-- The writable, nonsigner receipt reference. -/
def receipt : Shell.Ref 3 := ⟨⟨1, by decide⟩, true, false⟩

/-- The fixture close seed, within the generic 32-byte bound. -/
def seed : Shell.Bytes := List.replicate 16 0#u8

/-- The close frame with the program at transaction index two. -/
def frame : Frame := closeFrame 2 (7 :: Slh.bytes seed)
  (instrAcct sponsor) (instrAcct receipt)

/-- The executable loader-owned program account selected by runtime dispatch. -/
def programAccount : Account :=
  {Account.missing with executable := true, owner := Ids.bpfLoaderUpgradeable}

/-- The transaction state before the instruction is pushed. -/
def before : TxState := {
  keys := [key 1, key 2, key 3]
  accts := [{Account.missing with lamports := 997},
    {Account.missing with lamports := 10, data := List.replicate 93 9, owner := key 3},
    programAccount]
  lamportsDelta := 0, resizeDelta := 0, stack := [], trace := []
  returnData := (Pubkey.zero, []), topIndex := 0 }

/-- The real pushed instruction state, before resetting the return-data program tag. -/
def pushed : TxState := {before with stack := [frame], trace := [⟨1, frame⟩]}

/-- The post-push entry serialized by the loader, after its return-data reset. -/
def entry : TxState := {pushed with returnData := (key 3, [])}

/-- A fixture-only constant SHA-256 digest; all other supplied primitives are retained. -/
def mockSha256 (P : Prims) : Prims := {
  P with sha256 := fun _ => (key 2).bytes
         sha256_length := fun _ => (key 2).length_eq }

/-- The checked source reads hold for the fixture's explicitly mocked digest. -/
theorem checked_reads (P : Prims) :
    CloseReads (mockSha256 P) entry frame sponsor receipt seed := by
  constructor
  · rfl
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · rfl
  · rfl
  · decide
  · decide

/-- The fresh runtime account-view store has no active receipt lease. -/
theorem initial_receipt_free : (initialStore entry 1).lease = .free := rfl

/-- The fixture balance sum checked by the handler is 1007. -/
theorem credited : refundValue entry sponsor receipt = 1007 := rfl

/-- A wrong seeded receipt address fails the same checked source-read relation. -/
theorem wrong_address_refused (P : Prims) :
    ¬ CloseReads (mockSha256 P) {entry with keys := [key 1, key 4, key 3]}
      frame sponsor receipt seed := by
  intro h
  have bad := h.seeded
  have unequal : (key 4).bytes ≠ (key 2).bytes := by decide
  exact unequal bad

/-- The invocation context uses the existing copied-memory mainnet profile. -/
def context : InvCtx :=
  ⟨.v1, .L, frame, layout .v1 mainnet entry frame, 32768, mainnet.release⟩

/-- The loader-created serialized input and unchanged invocation metadata. -/
def start : InvState := ⟨entry, serialize .v1 mainnet entry frame, 0, []⟩

/-- The state after the real sponsor balance store. -/
def first : InvState := {start with buf := writeAt start.buf 80 (u64le 1007)}

/-- The state after the real signed resize-counter store. -/
def second : InvState :=
  {first with buf := writeAt first.buf 10348 (u32le (2^32 - 93))}

/-- The state after the real account-view header clear. -/
def last : InvState := {second with buf := writeAt second.buf 10384 (List.replicate 48 0)}

/-- The two layout offsets used by all three stores. -/
theorem offsets : recordOffset .v1 mainnet entry frame 0 = 8 ∧
    recordOffset .v1 mainnet entry frame 1 = 10344 := by
  refine ⟨sponsor_offset _ _ _, ?_⟩
  rw [receipt_offset mainnet entry frame (instrAcct sponsor) (instrAcct receipt) rfl
    (by decide)]
  rfl

private theorem buffer_length : start.buf.length = 20833 := by
  have recs : records .v1 mainnet entry frame =
      [slotRecord .v1 mainnet entry (.acct (instrAcct sponsor)),
       slotRecord .v1 mainnet entry (.acct (instrAcct receipt))] := rfl
  change (serializeBody .v1 mainnet entry frame).length = 20833
  simp only [serializeBody, recs, List.flatten_cons, List.flatten_nil,
    List.length_append, List.length_nil, u64le, length_leBytes, slotRecord,
    length_recordV1]
  rfl

private theorem store_ok (st : InvState) (o : Nat) (bs : Bytes)
    (hn : bs.length ≠ 0) (hb : o + bs.length ≤ st.buf.length) :
    storeRegion context st (MM_INPUT_START + o) bs =
      .ok {st with buf := writeAt st.buf o bs} := by
  simp [storeRegion, hn, inRegion, hb, storeAt, context]

/-- The source's sponsor balance store succeeds in actual runtime memory. -/
theorem store_sponsor : storeRegion context start (MM_INPUT_START + 80)
    (u64le 1007) = .ok first := by
  exact store_ok _ _ _ (by decide) (by rw [buffer_length]; decide)

private theorem first_length : first.buf.length = start.buf.length :=
  length_writeAt (by rw [buffer_length]; decide)

/-- The source's signed resize-counter store succeeds in actual runtime memory. -/
theorem store_counter : storeRegion context first (MM_INPUT_START + 10348)
    (u32le (2^32 - 93)) = .ok second := by
  exact store_ok _ _ _ (by decide) (by rw [first_length, buffer_length]; decide)

private theorem second_length : second.buf.length = start.buf.length := by
  change (writeAt first.buf 10348 (u32le (2^32 - 93))).length = _
  rw [length_writeAt (by rw [first_length, buffer_length]; decide), first_length]

/-- The source's 48-byte owner, balance and length clear succeeds. -/
theorem store_header : storeRegion context second (MM_INPUT_START + 10384)
    (List.replicate 48 0) = .ok last := by
  exact store_ok _ _ _ (by decide) (by rw [second_length, buffer_length]; decide)

set_option maxRecDepth 50000 in
/-- The executed stores agree with the general ordered buffer theorem. -/
theorem last_buffer : last.buf = closeBuffer mainnet entry frame 1007 := by
  have counter : closeResizeCounter entry frame = 2^32 - 93 := by decide
  have exactStores := close_buffer_store_region mainnet entry frame 1007 context start
    first second last rfl rfl
    (by simpa only [offsets.1] using store_sponsor)
    (by simpa only [offsets.2, counter] using store_counter)
    (by simpa only [offsets.2] using store_header)
  exact congrArg InvState.buf exactStores

/-- The concrete runtime result, including resize and touch metadata. -/
def post : TxState := {entry with
  accts := [{Account.missing with lamports := 1007}, Account.missing, programAccount]
  resizeDelta := -93, touched := [1, 1, 1, 0] }

/-- Actual loader read-back accepts the executed buffer and clears the receipt. -/
theorem readback : readBack .v1 .L 2 last.buf entry context.layout mainnet.release =
    .ok post := by
  rw [last_buffer]
  change readBack .v1 .L 2 (closeBuffer mainnet entry frame 1007) entry
    (layout .v1 mainnet entry frame) mainnet.release = .ok post
  rw [close_layout mainnet entry frame (instrAcct sponsor) (instrAcct receipt) rfl
    (by decide)]
  simp only [readBack, sponsorSlot, receiptSlot]
  have sv := close_buffer_sponsor_vals mainnet entry frame (instrAcct sponsor)
    (instrAcct receipt) rfl (by decide) 1007 (by decide) (by decide)
  have rv := close_buffer_receipt_vals mainnet entry frame (instrAcct sponsor)
    (instrAcct receipt) rfl (by decide) 1007
  simp only [sponsorSlot] at sv
  simp only [receiptSlot] at rv
  rw [sv, rv]
  rfl

/-- The normalized source trace records exactly the three stores and successful exit. -/
def steps : List (Event × Reply) :=
  [(.store (MM_INPUT_START + 80) (u64le 1007), .unit),
   (.store (MM_INPUT_START + 10348) (u32le (2^32 - 93)), .unit),
   (.store (MM_INPUT_START + 10384) (List.replicate 48 0), .unit)]

/-- Runtime execution of the concrete normalized close trace terminates successfully. -/
theorem execution (W : World) :
    Exec W (.invoke context start steps (.exit 0) (.ok post)) := by
  apply Exec.store store_sponsor
  apply Exec.store store_counter
  apply Exec.store store_header
  apply Exec.exit0
  exact readback

/-- Runtime close returns the refund, keeps sponsor owner/data, and empties the receipt. -/
theorem terminal_accounts : (post.acct 0).lamports = 1007 ∧
    (post.acct 0).owner = (entry.acct 0).owner ∧
    (post.acct 0).data = (entry.acct 0).data ∧
    post.acct 1 = Account.missing ∧ post.lamportsDelta = 0 ∧ post.resizeDelta = -93 := by
  decide

set_option maxRecDepth 50000 in
/-- The nonzero receipt backing remains in the actual executed buffer after close. -/
theorem backing : slice last.buf (10344 + 88) 93 = List.replicate 93 9 := by
  rw [last_buffer]
  have keep := close_buffer_receipt_backing mainnet entry frame (instrAcct sponsor)
    (instrAcct receipt) rfl (by decide) 1007
  rw [offsets.2] at keep
  change slice (closeBuffer mainnet entry frame 1007) (10344 + 88) 93 =
    List.replicate 93 9 at keep
  exact keep

/-- The fixture program admits only the normalized three-store trace and zero exit. -/
def normalizedProgram : Program := fun _ run => run.steps = steps ∧ run.final = .exit 0

/-- The fixture environment installs its normalized program and constant mock digest. -/
def fixtureWorld (W : World) : World := {W with
  prof := mainnet, prims := mockSha256 W.prims, heapSize := 32768
  programs := fun k => if k = key 3 then .sbf normalizedProgram else W.programs k }

/-- Push succeeds on the fresh instruction fixture and creates its real trace entry. -/
theorem push_succeeds : push mainnet before frame = .ok pushed := by
  rfl

/-- The executable program fixture dispatches to its restricted normalized program. -/
theorem dispatched (W : World) :
    dispatch (fixtureWorld W) entry frame = .sbf .v1 normalizedProgram := by
  simp only [dispatch, fixtureWorld]
  rfl

/-- The post-pop state advances the top-level index and retains the successful accounts. -/
def completed : TxState := {post with stack := [], topIndex := 1}

/-- Successful pop accepts the conserved loaded lamports and removes the pushed frame. -/
theorem pop_succeeds : pop post = .ok completed := rfl

/-- The concrete normalized program succeeds through real push, SBF dispatch and pop. -/
theorem instruction_execution (W : World) :
    Exec (fixtureWorld W) (.procInstr before frame (.ok completed)) := by
  change Exec (fixtureWorld W) (.procInstr before frame (afterProgram (.ok post)))
  apply Exec.run (ts1 := pushed) push_succeeds
  change Exec (fixtureWorld W) (.runProgram entry frame (.ok post))
  apply Exec.sbf (run := ⟨steps, .exit 0⟩) (dispatched W)
    (by decide) (And.intro rfl rfl)
  exact execution (fixtureWorld W)

/-- The same finite fixture has checked inputs, an admitted normalized program trace,
a successful runtime instruction, and the fresh free receipt lease. -/
theorem nonvacuity (W : World) :
    CloseReads (fixtureWorld W).prims entry frame sponsor receipt seed ∧
    (fixtureWorld W).programs (key 3) = .sbf normalizedProgram ∧
    normalizedProgram (entryOf (fixtureWorld W) .v1 entry frame) ⟨steps, .exit 0⟩ ∧
    Exec (fixtureWorld W) (.procInstr before frame (.ok completed)) ∧
    (initialStore entry 1).lease = .free := by
  refine ⟨checked_reads W.prims, ?_, ⟨rfl, rfl⟩,
    instruction_execution _, initial_receipt_free⟩
  simp [fixtureWorld]

/-- The unguarded fixture has the three ordered close stores. -/
private theorem plain_trace : StoreTrace (closeStores mainnet entry frame 1007) steps := by
  simp only [closeStores, offsets.1, offsets.2]
  exact StoreTrace.store _ _ (StoreTrace.store _ _ (StoreTrace.store _ _ StoreTrace.done))

/-- The selected fixture program satisfies the checked close-handler trace boundary. -/
theorem handler_binding (W : World) :
    PerformsClose (fixtureWorld W) before frame sponsor receipt seed := by
  intro actualPushed hp
  have same : actualPushed = pushed := Except.ok.inj (hp.symm.trans push_succeeds)
  subst actualPushed
  change ∃ code, dispatch (fixtureWorld W) entry frame = .sbf .v1 code ∧ _
  refine ⟨normalizedProgram, dispatched W, ?_⟩
  intro run body emitted accepted
  refine ⟨checked_reads W.prims, ?_⟩
  rw [emitted.1]
  exact .inl plain_trace

/-- The fixture transaction keys are pairwise distinct. -/
theorem unique_keys : before.keys.Nodup := by decide

/-- Every account in the finite fixture table satisfies the runtime numeric bounds. -/
theorem table_wf : ∀ i : Fin before.keys.length, (before.acct i.val).WF := by
  intro i
  have bounded : i.val < 3 := i.isLt
  have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases choices with zero | one | two
  · rw [zero]; unfold Account.WF; decide
  · rw [one]; unfold Account.WF; decide
  · rw [two]; unfold Account.WF; decide

/-- The fixture program address differs from the System program. -/
theorem program_distinct : key 3 ≠ Ids.systemProgram := by decide

/-- The canonical Shell world projects this same fixture runtime and mock SHA provider. -/
def projectedWorld (W : World) : Shell.World 3 :=
  shellWorld (fixtureWorld W) before.keys unique_keys (key 3) program_distinct

/-- The canonical represented ledger retains every account field at instruction entry. -/
def projectedLedger : Shell.Ledger 3 := fun i => shellCell _ (table_wf i)

/-- The same positive execution satisfies the headline runtime-to-Shell close theorem. -/
theorem fixture_correspondence (W : World) (callee : Shell.Callee 3)
    (oracle : Shell.Oracle (projectedWorld W) callee) :
    let finalLedger := closeLedger projectedLedger sponsor receipt 1007
    Shell.dispatch (projectedWorld W) callee oracle projectedLedger
      (word64 (fixtureWorld W).sysvars.clock.slot) [sponsor, receipt] (shellBytes frame.data) =
        .ok finalLedger ∧
      Represents (projectedWorld W) finalLedger completed ∧
      completed.lamportSum = before.lamportSum ∧ receipt.idx.val ∈ completed.touched := by
  have rep : Represents (projectedWorld W) projectedLedger before :=
    represented_entry (fixtureWorld W) before unique_keys rfl table_wf (key 3) program_distinct
  have program : before.key frame.programIdx = pubkey (projectedWorld W).program := by
    change key 3 = pubkey (address (key 3))
    exact (pubkey_address _).symm
  have hash : ∀ bs, (pubkey ((projectedWorld W).crypto.sha256 bs)).bytes =
      (fixtureWorld W).prims.sha256 (Slh.bytes bs) := by
    intro bs
    exact linked_hash (fixtureWorld W).prims bs
  exact close_proc_instruction_of_coherent (instruction_execution W) (handler_binding W) rep
    (show IndexCoherent before from rfl) program hash (by decide) rfl callee oracle

namespace Guarded

/-- The guarded program observes the receipt marker on both sides of release. -/
def steps : List (Event × Reply) :=
  (.store (MM_INPUT_START + 10344) [254], .unit) ::
  (.load (MM_INPUT_START + 10344) 1, .bytes [254]) ::
  (.load (MM_INPUT_START + 10424) 8, .bytes (u64le 93)) ::
  (.store (MM_INPUT_START + 10344) [255], .unit) ::
  (.load (MM_INPUT_START + 10344) 1, .bytes [255]) :: CloseFixture.steps

/-- The fixture admits this single guarded trace and its successful exit. -/
def program : Program := fun _ run => run.steps = steps ∧ run.final = .exit 0

/-- The fixture selects the guarded program at the same executable address. -/
def world (W : World) : World := {fixtureWorld W with
  programs := fun k => if k = key 3 then .sbf program else W.programs k }

/-- The guarded fixture world selects its restricted SBF program. -/
private theorem selected (W : World) : dispatch (world W) entry frame = .sbf .v1 program := by
  simp only [dispatch, world, fixtureWorld]
  rfl

/-- The serialized receipt exposes its little-endian logical length of 93. -/
private theorem receipt_length : slice start.buf 10424 8 = u64le 93 := by
  let ia := instrAcct receipt
  have pos : 1 < (records .v1 mainnet entry frame).length := by rw [records_length]; decide
  have recEq : (records .v1 mainnet entry frame)[1] =
      recordV1 ia.signer ia.writable (entry.key ia.txIdx) (entry.acct ia.txIdx)
        (rentEpochField mainnet (entry.acct ia.txIdx)) := rfl
  have field := slice_serialize_record (k := 80) (n := 8) pos (by
    rw [recEq, length_recordV1]; omega)
  rw [offsets.2, recEq, (recordV1_fields ..).2.2.2.2.1] at field
  exact field

/-- Both marker observations and all three ledger stores succeed in copied memory. -/
theorem execution (W : World) : Exec W (.invoke context start steps (.exit 0) (.ok post)) := by
  let held := {start with buf := writeAt start.buf 10344 [254]}
  have room : 10344 + 1 ≤ start.buf.length := by rw [buffer_length]; decide
  have room' : 10344 + 1 ≤ held.buf.length := by
    change 10344 + 1 ≤ (writeAt start.buf 10344 [254]).length
    rw [length_writeAt (src := [254]) room]
    exact room
  have free := (close_guard_byte mainnet entry frame (instrAcct sponsor) (instrAcct receipt)
    rfl (by decide) 1007).1
  rw [offsets.2] at free
  have acquire := store_ok start 10344 [254] (by decide) room
  have release := store_ok held 10344 [255] (by decide) room'
  obtain ⟨observed, restored⟩ :=
    close_marker_pair (st := start) (held := held) (c := context) rfl free acquire release
  rw [restored] at release
  apply Exec.store acquire
  apply Exec.load (bs := [254])
  · change loadRegion context held (MM_INPUT_START + 10344) 1 = .ok [254]
    simp [loadRegion, inRegion, context, room', observed]
  have lengthRead : loadRegion context held (MM_INPUT_START + 10424) 8 = .ok (u64le 93) := by
    have lengthRoom : 10424 + 8 ≤ held.buf.length := by
      change 10424 + 8 ≤ (writeAt start.buf 10344 [254]).length
      rw [length_writeAt (src := [254]) room, buffer_length]; decide
    have same := slice_writeAt_right (src := [254]) (o := 10424) (n := 8) room (by decide)
    change slice held.buf 10424 8 = slice start.buf 10424 8 at same
    simp [loadRegion, inRegion, context, lengthRoom, same, receipt_length]
  apply Exec.load lengthRead
  apply Exec.store release
  apply Exec.load (bs := [255])
  · change slice start.buf 10344 1 = [255] at free
    simp [loadRegion, inRegion, context, room, free]
  exact CloseFixture.execution W

/-- The guarded fixture satisfies the handler contract and reaches the refunded post-pop state. -/
theorem instruction (W : World) :
    PerformsClose (world W) before frame sponsor receipt seed ∧
      ProcInstr (world W) before frame (.ok completed) ∧
      (completed.acct 0).lamports = 1007 ∧ completed.acct 1 = Account.missing := by
  refine ⟨?_, ?_, terminal_accounts.1, terminal_accounts.2.2.2.1⟩
  · intro actualPushed hp
    have same : actualPushed = pushed := Except.ok.inj (hp.symm.trans push_succeeds)
    subst actualPushed
    refine ⟨program, selected W, ?_⟩
    intro run body emitted accepted
    refine ⟨checked_reads W.prims, Or.inr ?_⟩
    rw [emitted.1]
    change StoreTrace (guardedCloseStores mainnet entry frame 1007) steps
    simp only [guardedCloseStores, offsets.2]
    exact StoreTrace.store _ _ (.load _ _ _ (.load _ _ _ (.store _ _ (.load _ _ _ plain_trace))))
  · change Exec (world W) (.procInstr before frame (afterProgram (.ok post)))
    apply Exec.run (ts1 := pushed) push_succeeds
    change Exec (world W) (.runProgram entry frame (.ok post))
    apply Exec.sbf (run := ⟨steps, .exit 0⟩) (selected W) (by decide) (And.intro rfl rfl)
    exact execution (world W)

end Guarded

namespace Later

/-- A compute-budget instruction lists the Instructions sysvar before the wallet close. -/
def budgetIx : CompiledIx := ⟨4, [3], [2, 64, 13, 3, 0]⟩

/-- The second instruction closes the sponsored receipt. -/
def walletIx : CompiledIx := ⟨2, [0, 1], frame.data⟩

/-- A two-instruction message with the sysvar among its read-only transaction keys. -/
def message : Message := ⟨1, 0, 3, before.keys ++ [Ids.sysvarInstructions, Ids.computeBudget],
  [], [], List.replicate 32 0, [budgetIx, walletIx]⟩

/-- The count, offsets and instruction entries preceding the current-index trailer. -/
private def contents : Bytes :=
  let entries := message.instructions.map (ixSysvarEntry message mainnet)
  let n := entries.length
  u16le n ++ ((List.range n).map fun i => u16le (2 + 2*n + prefixLen entries i)).flatten ++
    entries.flatten

/-- The constructed sysvar with the specified current instruction index. -/
private def indexAccount (k : Nat) : Account :=
  {ixSysvarAccount mainnet message with data := contents ++ u16le k}

/-- Only the fourth transaction record depends on the instruction index. -/
private def accounts (k : Nat) : List Account := before.accts ++
  [indexAccount k, {programAccount with owner := Ids.nativeLoader}]

/-- The loaded table includes the sysvar constructed from both instructions. -/
def initial : TxState := initTxState message.keys (accounts 0)

/-- At load the fixture uses the runtime constructor for the whole sysvar record. -/
theorem constructed : initial.acct 3 = ixSysvarAccount mainnet message := rfl

/-- Writing an index replaces the last word of the constructed record and preserves its prefix. -/
private theorem write_index {ts : TxState} {k : Nat} (keys : ts.keys = message.keys)
    (table : ts.accts = accounts k) :
    writeIxSysvarIndex ts = .ok {ts with accts := accounts ts.topIndex} := by
  have idx : ts.ixSysvarIdx = some 3 := by rw [TxState.ixSysvarIdx, keys]; rfl
  have acct : ts.acct 3 = indexAccount k := by rw [TxState.acct, table]; rfl
  have width (i : Nat) : (u16le i).length = 2 := length_leBytes ..
  rw [writeIxSysvarIndex, idx]
  simp only [acct, indexAccount, ixSysvarAccount, ne_eq, not_true_eq_false, ↓reduceIte,
    List.length_append, width, Nat.add_sub_cancel]
  rw [ite_eq_right (by omega), writeAt, List.take_left, List.drop_eq_nil_of_le
    (by simp only [List.length_append, width]; omega), List.append_nil, table]
  rfl

/-- The completed budget instruction advances the counter to one. -/
def walletBefore : TxState := {initial with
  topIndex := 1, trace := [⟨1, message.frame mainnet budgetIx⟩],
  returnData := (Ids.computeBudget, [])}

/-- The pushed wallet table with its current sysvar bytes and active frame. -/
def walletPushed : TxState := {walletBefore with
  accts := accounts 1, stack := [frame], trace := walletBefore.trace ++ [⟨1, frame⟩]}

/-- The loader entry for the second instruction. -/
def walletEntry : TxState := resetReturnData walletPushed

/-- The close updates the two participants and retains both read-only accounts. -/
def walletBody : TxState := {walletEntry with
  accts := post.accts ++ [walletEntry.acct 3, walletEntry.acct 4],
  resizeDelta := post.resizeDelta, touched := post.touched}

/-- The post-pop state after both instructions. -/
def finalState : TxState := {walletBody with stack := [], topIndex := 2}

/-- The fixture runs the budget builtin and the same three-store wallet program. -/
def world (W : World) : World := {fixtureWorld W with builtins := builtinTable (fun _ => false)}

/-- The first instruction succeeds with its constructed index-zero sysvar. -/
theorem budget_runs (W : World) :
    ProcInstr (world W) initial (message.frame mainnet budgetIx) (.ok walletBefore) := by
  let f := message.frame mainnet budgetIx
  let one : TxState := {initial with stack := [f], trace := [⟨1, f⟩]}
  have pushed : push mainnet initial f = .ok one := by
    unfold push
    rw [write_index (ts := initial) (k := 0) rfl rfl]
    rfl
  apply Exec.run (W := world W) (ts1 := one) (r := .ok (resetReturnData one)) pushed
  exact Exec.computeBudget (by rfl)

/-- The two-byte little-endian trailer of a constructed sysvar. -/
def trailer (a : Account) : Bytes := a.data.drop (a.data.length - 2)

/-- Reading a constructed trailer leaves the encoded instruction index. -/
private theorem index_trailer (k : Nat) : trailer (indexAccount k) = u16le k := by
  simp only [trailer, indexAccount, List.length_append, u16le, length_leBytes,
    Nat.add_sub_cancel, List.drop_left]

/-- At the second instruction the raw trailer is zero and the index write changes it to one. -/
theorem second_index :
    ¬ IndexCoherent walletBefore ∧
      trailer (walletBefore.acct 3) = [0, 0] ∧
      trailer (walletPushed.acct 3) = [1, 0] := by
  refine ⟨?_, index_trailer 0, index_trailer 1⟩
  intro h
  have eq := Except.ok.inj ((write_index (ts := walletBefore) (k := 0) rfl rfl).symm.trans h)
  have different := congrArg (fun ts : TxState => trailer (ts.acct 3)) eq
  change trailer (indexAccount 1) = trailer (indexAccount 0) at different
  rw [index_trailer, index_trailer] at different
  exact (by decide : u16le 1 ≠ u16le 0) different

/-- The second loader execution uses the same serialized close records and the updated sysvar. -/
theorem wallet_runs (W : World) : ProcInstr (world W) walletBefore frame (.ok finalState) := by
  have pushed : push mainnet walletBefore frame = .ok walletPushed := by
    unfold push
    rw [write_index (ts := walletBefore) (k := 0) rfl rfl]
    rfl
  apply Exec.run (W := world W) (r := .ok walletBody) pushed
  apply Exec.sbf (W := world W) (ts := walletEntry) (f := frame) (abi := .v1)
    (prog := normalizedProgram) (run := ⟨steps, .exit 0⟩) (by rfl) (by decide) (And.intro rfl rfl)
  change Exec (world W) (.invoke context {start with ts := walletEntry} steps
    (.exit 0) (.ok walletBody))
  apply Exec.store (st' := {first with ts := walletEntry})
    (store_ok _ _ _ (by decide) (by change 80 + _ ≤ start.buf.length; rw [buffer_length]; decide))
  apply Exec.store (st' := {second with ts := walletEntry})
    (store_ok _ _ _ (by decide) (by change 10348 + _ ≤ first.buf.length
                                    rw [first_length, buffer_length]; decide))
  apply Exec.store (st' := {last with ts := walletEntry})
    (store_ok _ _ _ (by decide) (by change 10384 + _ ≤ second.buf.length
                                    rw [second_length, buffer_length]; decide))
  apply Exec.exit0
  change readBack .v1 .L 2 last.buf walletEntry (layout .v1 mainnet entry frame)
    mainnet.release = .ok walletBody
  rw [last_buffer, close_layout mainnet entry frame (instrAcct sponsor) (instrAcct receipt)
    rfl (by decide)]
  simp only [readBack, sponsorSlot, receiptSlot]
  have sv := close_buffer_sponsor_vals mainnet entry frame (instrAcct sponsor)
    (instrAcct receipt) rfl (by decide) 1007 (by decide) (by decide)
  have rv := close_buffer_receipt_vals mainnet entry frame (instrAcct sponsor)
    (instrAcct receipt) rfl (by decide) 1007
  simp only [sponsorSlot] at sv
  simp only [receiptSlot] at rv
  rw [sv, rv]
  rfl

/-- Both top-level instructions complete, refunding the sponsor and retaining index one in the
constructed sysvar after the second pop. -/
theorem two_instructions (W : World) :
    ProcMessage (world W) (message.instructions.map CompiledIx.data) initial
      (message.frames mainnet) 0 (.ok finalState) ∧
    (finalState.acct 0).lamports = 1007 ∧ finalState.acct 1 = Account.missing ∧
    trailer (finalState.acct 3) = [1, 0] := by
  refine ⟨?_, rfl, rfl, index_trailer 1⟩
  have budget : isPrecompile mainnet Ids.computeBudget = false := by decide
  have wallet : isPrecompile mainnet (key 3) = false := by decide
  exact ProcMessage.instr budget (budget_runs W)
    (ProcMessage.instr wallet (wallet_runs W) ProcMessage.nil)

end Later

end Basalt.RuntimeBridge.CloseFixture
