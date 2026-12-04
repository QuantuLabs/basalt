/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Close

/-! # Concrete close execution

A finite runtime fixture exercises `program/src/lib.rs::close` (2d148fe1) at ABI-v1/L.
Its SHA-256 provider is a constant mock digest for this fixture alone. It does not
represent the deployed cryptographic primitive or transaction admission.
-/

open Aeneas.Std Solanalib.Runtime
namespace Basalt.RuntimeBridge.CloseFixture

/-- A fixed-width fixture address, distinguished by its repeated byte. -/
def key (b : UInt8) : Pubkey := ⟨List.replicate 32 b, by simp⟩

/-- The signer and writable sponsor reference in the three-account fixture. -/
def sponsor : Shell.Ref 3 := ⟨⟨0, by decide⟩, true, true⟩

/-- The writable, nonsigner receipt reference. -/
def receipt : Shell.Ref 3 := ⟨⟨1, by decide⟩, true, false⟩

/-- The fixed sixteen-byte close seed. -/
def seed : Shell.ReceiptSeed := Array.from (List.replicate 16 0#u8) (by decide)

/-- The close frame with the program at transaction index two. -/
def frame : Frame := closeFrame 2 (7 :: Slh.bytes seed.val)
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
  · rfl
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
  have exactStores := close_buffer_store_region mainnet entry frame 1007 context start
    first second last rfl rfl
    (by simpa only [offsets.1] using store_sponsor)
    (by simpa only [offsets.2] using store_counter)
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
  change StoreTrace (closeStores mainnet entry frame 1007) steps
  simp only [closeStores, offsets.1, offsets.2]
  exact StoreTrace.store _ _ (StoreTrace.store _ _ (StoreTrace.store _ _ StoreTrace.done))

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
  exact close_proc_instruction (instruction_execution W) (handler_binding W) rep
    (show IndexCoherent before from rfl) program hash (by decide) rfl callee oracle

end Basalt.RuntimeBridge.CloseFixture
