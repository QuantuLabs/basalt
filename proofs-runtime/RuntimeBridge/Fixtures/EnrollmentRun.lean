/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Initialize
import RuntimeBridge.Fixtures.Enrollment
import RuntimeBridge.Fixtures.EnrollmentEntry

/-! # A normalized three-account initialization

The initial vault is empty and already rent funded. The selected program emits two
PDA-signed System requests followed by the five enrollment writes and a successful return.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentEntryFixture Basalt.RuntimeBridge.EnrollmentBuffer
open Basalt.RuntimeBridge.InitSystem.Fixtures

namespace Basalt.RuntimeBridge.EnrollmentRunFixture

open EnrollmentTrace EnrollmentNative EnrollmentTranslation EnrollmentCalls

/-- The first record starts immediately after the account count. -/
private def payerSlot : SerAcct := ⟨0, instrAcct payer, .acct (instrAcct payer), 8, 0⟩

/-- The middle record follows the empty payer and its full reserved space. -/
private def vaultSlot : SerAcct := ⟨1, instrAcct vault, .acct (instrAcct vault), 10344, 0⟩

/-- The readonly native System program follows the vault's zero-length entry reservation. -/
private def systemSlot : SerAcct := ⟨2, instrAcct system, .acct (instrAcct system), 20680, 0⟩

/-- The three-account loader entry and copied memory context for the normalized invocation. -/
private def context : InvCtx :=
  ⟨.v1, .L, frame, [payerSlot, vaultSlot, systemSlot], 32768, mainnet.release⟩

/-- The actual start state of this three-account invocation. -/
private def start : InvState := ⟨entry, serialize .v1 mainnet entry frame, 0, []⟩

/-- The sole CPI info has the loader-derived addresses and the SDK's current length. -/
private def info (len : Nat) : CpiAccountInfo :=
  let (ka, oa, la, da) := serAddrs context vaultSlot
  ⟨fixtureKey 2, ka, oa, la, da, len, true, 1500000, Ids.systemProgram, []⟩

/-- The two positive fixture requests contain their actual System opcode and canonical seeds. -/
private def request (op : Operation) (len : Nat) : CpiReq :=
  ⟨instruction (fixtureKey 1) (fixtureKey 2) op, [info len], true,
    [InitSignFixture.signerGroup]⟩

/-- Result of pointer translation for the sole writable vault account. -/
private def translation (len : Nat) : Translated :=
  ⟨1, info len, 0, vaultSlot, true, true, true⟩

/-- The role and byte sequence of the second, owner-installing call. -/
private def assign : Operation := .assign (fixtureKey 3)

/-- Runtime push of one child underneath the outer Basalt frame. -/
private def pushedChild (ts : TxState) (op : Operation) : TxState :=
  let f := op.frame 0 1 2
  {ts with stack := f :: ts.stack, trace := ts.trace ++ [⟨ts.stack.length + 1, f⟩]}

/-- Native Allocate after return-data reset and before the inner pop. -/
private def allocated : TxState :=
  let ts := resetReturnData (pushedChild entry .allocate)
  {ts.setAcct 1 {ts.acct 1 with data := List.replicate 81 0} with resizeDelta := 81}

/-- Sibling Assign runs after Allocate has popped and the outer invocation resumes. -/
private def firstChild : TxState := {allocated with stack := [frame]}

/-- The first copy-back uses the zero-length entry record. -/
private def first : InvState :=
  ⟨firstChild, refreshed start.buf vaultSlot.offset 0 (firstChild.acct 1), 0, []⟩

/-- Assign installs the outer program's owner key on the inner account table. -/
private def assigned : TxState :=
  let ts := resetReturnData (pushedChild firstChild assign)
  ts.setAcct 1 {ts.acct 1 with owner := fixtureKey 3}

/-- The second child pop leaves the full inner trace and the assigned account visible. -/
private def secondChild : TxState := {assigned with stack := [frame]}

/-- The second copy-back preserves the grown length and refreshes the owner. -/
private def second : InvState :=
  ⟨secondChild, refreshed first.buf vaultSlot.offset 81 (secondChild.acct 1), 0, []⟩

/-- Each child reports the current length 81 at the sole info index. -/
private def answer : SysAns := ⟨0, [u64le 81]⟩

/-- Source-ordered, copied-memory initialization data stores. -/
private def writes : List (Nat × Bytes) :=
  chunks (vaultSlot.offset + 88) (enrollment (address (fixtureKey 4)) (address (fixtureKey 5))
    255#u8)

/-- An ordinary store consumes unit and writes at its input-region address. -/
private def writeEvents (xs : List (Nat × Bytes)) : List (Event × Reply) :=
  xs.map fun x => (.store (MM_INPUT_START + x.1) x.2, .unit)

/-- The accepted zero-top-up path contains two signed System requests and five writes. -/
private def steps : List (Event × Reply) :=
  (.sys (.invoke (request .allocate 0)), .sys answer) ::
  (.sys (.invoke (request assign 81)), .sys answer) :: writeEvents writes

/-- The normalized source program selects precisely these events and a successful return. -/
private def normalized : Program := fun _ run => run.steps = steps ∧ run.final = .exit 0

/-- The nominal fixture installs the normalized implementation and the registered native System. -/
private def nominal (W : World) : World := {world W with
  programs := fun k => if k = fixtureKey 3 then .sbf normalized else W.programs k }

/-- A real native allocation, including its inner frame push and pop. -/
private theorem native_allocate (W : World) :
    ProcInstr (nominal W) entry (Operation.allocate.frame 0 1 2) (.ok firstChild) := by
  change Exec (nominal W) (.procInstr entry _ (afterProgram (.ok allocated)))
  apply Exec.run (ts1 := pushedChild entry .allocate) (by rfl)
  apply Exec.system
  · rfl
  · exact (InitCpi.allocate_process _ _ _ 2 1).trans (by rfl)

/-- A real native assignment from the popped Allocate table, including its own push and pop. -/
private theorem native_assign (W : World) :
    ProcInstr (nominal W) firstChild (assign.frame 0 1 2) (.ok secondChild) := by
  change Exec (nominal W) (.procInstr firstChild _ (afterProgram (.ok assigned)))
  apply Exec.run (ts1 := pushedChild firstChild assign) (by rfl)
  apply Exec.system
  · rfl
  · exact (InitCpi.assign_process _ _ _ 2 1 (fixtureKey 3)).trans (by rfl)

/-- Deterministic native processing fixes the returned child even though the runtime also
models unsuccessful compute exits. -/
private theorem native_fixed {W : World} {ts pushed body expected actual : TxState} {f : Frame}
    (enter : push W.prof ts f = .ok pushed)
    (native : dispatch W (resetReturnData pushed) f = .builtin .system)
    (result : systemProcess W.prof W.prims (resetReturnData pushed) f = some (.ok body))
    (leave : pop body = .ok expected) (run : ProcInstr W ts f (.ok actual)) :
    actual = expected := by
  obtain ⟨p, b, pe, executed, po⟩ := instruction_body run
  obtain rfl := Except.ok.inj (enter.symm.trans pe)
  obtain rfl := Except.ok.inj (InitCpi.native_result native result executed)
  exact Except.ok.inj (po.symm.trans leave)

/-- The three literal offsets are the positions computed from the actual loader records. -/
private theorem positioned :
    PaymentBuffer.recordAt mainnet entry frame 0 (instrAcct payer) = payerSlot ∧
    PaymentBuffer.recordAt mainnet entry frame 1 (instrAcct vault) = vaultSlot ∧
    PaymentBuffer.recordAt mainnet entry frame 2 (instrAcct system) = systemSlot := by
  have roles := PaymentBuffer.records_three mainnet entry frame (instrAcct payer) (instrAcct vault)
    (instrAcct system) rfl (by decide)
  simp only [PaymentBuffer.recordAt, recordOffset, prefixLen, roles, List.take_zero,
    List.take_succ_cons, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil, slotRecord,
    length_recordV1]
  decide

/-- The three literal positions account for the entire actual loader layout. -/
private theorem actual_context (W : World) : invCtxOf (nominal W) .v1 entry frame = context := by
  have roles := PaymentBuffer.layout_three mainnet entry frame (instrAcct payer) (instrAcct vault)
    (instrAcct system) rfl (by decide)
  rw [positioned.1, positioned.2.1, positioned.2.2] at roles
  change InvCtx.mk .v1 .L frame (layout .v1 mainnet entry frame) 32768 mainnet.release = context
  rw [roles]; rfl

/-- Positive fixture canonical signer under the concrete mock primitives. -/
private theorem signed (P : Prims) :
    pdaSigners (InitSignFixture.mockPrims P) (fixtureKey 3) [InitSignFixture.signerGroup] =
      .ok [fixtureKey 2] := by
  have found : findPda (InitSignFixture.mockPrims P) (address (fixtureKey 3))
      (address (fixtureKey 4)) (address (fixtureKey 5)) =
      some (address (fixtureKey 2), 255#u8) := by
    simp [findPda, InitSignFixture.canonical_bump]
    rfl
  simpa only [pubkey_address, InitSignFixture.signerGroup] using InitCpi.canonical_signer found

/-- Actual serialized field images of any of the three named fixture positions. -/
private theorem original {i : Nat} {ia : InstrAcct} (valid : i < frame.accounts.length)
    (rec : (records .v1 mainnet entry frame)[i]'(by simpa [records_length] using valid) =
      slotRecord .v1 mainnet entry (.acct ia)) :
    Fields start.buf (PaymentBuffer.recordAt mainnet entry frame i ia).offset
      (entry.acct ia.txIdx) :=
  serialized_fields mainnet entry frame i ia (by simpa [records_length] using valid) rec

/-- The original middle record has enough reserved space for all 81 data bytes. -/
private theorem original_room : vaultSlot.offset + 88 + 81 ≤ start.buf.length := by
  have pos := PaymentBuffer.records_three mainnet entry frame (instrAcct payer) (instrAcct vault)
    (instrAcct system) rfl (by decide)
  change 10344 + 88 + 81 ≤ (serializeBody .v1 mainnet entry frame).length
  simp only [serializeBody, pos, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_nil, u64le, length_leBytes, slotRecord, length_recordV1,
    MAX_PERMITTED_DATA_INCREASE]
  omega

/-- The serialized empty vault exposes its four fields on entry. -/
private theorem original_vault : Fields start.buf vaultSlot.offset (entry.acct 1) := by
  rw [← positioned.2.1]
  apply original (ia := instrAcct vault) (by decide)
  simp only [PaymentBuffer.records_three mainnet entry frame (instrAcct payer) (instrAcct vault)
    (instrAcct system) rfl (by decide), List.getElem_cons_succ, List.getElem_cons_zero]

/-- The first copy-back establishes the fields for the next SDK request. -/
private theorem first_image :
    Fields first.buf vaultSlot.offset (firstChild.acct 1) ∧
      Overwrite start.buf first.buf (vaultSlot.offset + 40) (48 + 81) :=
  refreshed_fields start.buf vaultSlot.offset 0 (firstChild.acct 1) original_vault.length
    original_room

/-- The second copy-back establishes the full program-owned 81-byte record. -/
private theorem second_image :
    Fields second.buf vaultSlot.offset (secondChild.acct 1) ∧
      Overwrite first.buf second.buf (vaultSlot.offset + 40) (48 + 81) :=
  refreshed_fields first.buf vaultSlot.offset 81 (secondChild.acct 1) first_image.1.length
    (by rw [first_image.2.length]; exact original_room)

/-- The SDK request and its pointer translation select the concrete native Allocate frame. -/
private theorem prepare_a (P : Prims) :
    cpiPrepare mainnet (InitSignFixture.mockPrims P) context entry (request .allocate 0) =
      .ok ⟨Operation.allocate.frame 0 1 2, [translation 0]⟩ := by
  simp only [cpiPrepare, show (request .allocate 0).signers = [InitSignFixture.signerGroup]
    from rfl, show entry.key context.frame.programIdx = fixtureKey 3 from rfl, signed]
  rfl

/-- Assign is prepared on the native post-Allocate table and the updated 81-byte info. -/
private theorem prepare_b (P : Prims) :
    cpiPrepare mainnet (InitSignFixture.mockPrims P) context firstChild (request assign 81) =
      .ok ⟨assign.frame 0 1 2, [translation 81]⟩ := by
  simp only [cpiPrepare, show (request assign 81).signers = [InitSignFixture.signerGroup]
    from rfl, show firstChild.key context.frame.programIdx = fixtureKey 3 from rfl, signed]
  rfl

/-- The first copy-in consumes the empty System-owned vault without modifying the input. -/
private theorem enter_a : updateCallee mainnet context start [translation 0] = .ok start := by
  have observed : callerView context start (translation 0) =
      ((entry.acct 1).lamports, (entry.acct 1).owner, 0, (entry.acct 1).data) :=
    original_vault.caller rfl rfl rfl (by decide)
  unfold updateCallee
  simp only [updateCalleeOne, observed]
  rfl

/-- A fitting writable copy in the original in-region record succeeds and reports its length. -/
private theorem copy_one {p : Profile} {c : InvCtx} (st : InvState) (x : Translated)
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (writable : x.calleeWritable = true) (grow : x.info.dataLen ≤ (st.ts.acct x.t).data.length)
    (fits : (st.ts.acct x.t).data.length ≤ x.ser.entryLen + callerMaxIncrease p c) :
    updateCaller p c st [x] = .ok
      ({st with buf := refreshed st.buf x.ser.offset x.info.dataLen (st.ts.acct x.t)},
       [(x.infoIdx, (st.ts.acct x.t).data.length)]) := by
  by_cases same : x.info.dataLen = (st.ts.acct x.t).data.length
  all_goals simp [updateCaller, updateCallerOne, abi, cfg, region, writable,
    Nat.not_lt_of_ge fits, Nat.not_lt_of_ge grow, same, InvCtx.dataStart, Abi.dataOff,
    Abi.ownerOff, Abi.lenOff, Abi.lamportsOff, refreshed]

/-- Fixed native effects give the signed Allocate reply and refresh in the three-role caller. -/
private theorem leave_a :
    updateCaller mainnet context {start with ts := firstChild} [translation 0] =
      .ok (first, [(0, 81)]) := by
  exact copy_one (p := mainnet) (c := context) {start with ts := firstChild} (translation 0)
    rfl rfl rfl rfl (by decide) (by decide)

/-- The next copy-in consumes the now allocated foreign bytes at their current length. -/
private theorem enter_b : updateCallee mainnet context first [translation 81] = .ok first := by
  have observed : callerView context first (translation 81) =
      ((firstChild.acct 1).lamports, (firstChild.acct 1).owner, 81, (firstChild.acct 1).data) :=
    first_image.1.caller rfl rfl rfl (by decide)
  unfold updateCallee
  simp only [updateCalleeOne, observed]
  rfl

/-- The second copy-back preserves length 81 and refreshes the new owner at the same slot. -/
private theorem leave_b :
    updateCaller mainnet context {first with ts := secondChild} [translation 81] =
      .ok (second, [(0, 81)]) := by
  exact copy_one (p := mainnet) (c := context) {first with ts := secondChild} (translation 81)
    rfl rfl rfl rfl (by decide) (by decide)

/-- A concrete successful call with a unique native result fixes the resumed caller state. -/
private theorem resumed_at {W : World} {c : InvCtx} {st sync out : InvState} {req : CpiReq}
    {ans : SysAns} {prep : CpiPrep} {child : TxState} {lens : List (Nat × Nat)}
    (prepared : cpiPrepare W.prof W.prims c st.ts req = .ok prep)
    (enter : updateCallee W.prof c st prep.translated = .ok sync)
    (known : ∀ t, ProcInstr W sync.ts prep.callee (.ok t) → t = child)
    (leave : updateCaller W.prof c {sync with ts := child} prep.translated = .ok (out, lens))
    (r : Invocation W c st req ans) : r.resumed = out := by
  rcases r with ⟨prep', sync', child', resume', lens', hp, he, hc, hl, _⟩
  obtain rfl := Except.ok.inj (hp.symm.trans prepared)
  obtain rfl := Except.ok.inj (he.symm.trans enter)
  obtain rfl := known _ hc
  exact congrArg Prod.fst (Except.ok.inj (hl.symm.trans leave))

/-- The exact native Allocate predecessor fixes the live second-call info in every run. -/
private theorem after_a (W : World)
    (r : Invocation (nominal W) context start (request .allocate 0) answer) :
    r.resumed = first := by
  apply resumed_at (W := nominal W) (c := context) (st := start) (sync := start) (out := first)
    (req := request .allocate 0) (ans := answer)
    (prep := ⟨Operation.allocate.frame 0 1 2, [translation 0]⟩) (child := firstChild)
    (lens := [(0, 81)]) (prepare_a W.prims) enter_a _ leave_a r
  intro t ran
  apply native_fixed (pushed := pushedChild entry .allocate) (body := allocated)
      (by rfl) (by rfl) _ (by rfl) ran
  exact (InitCpi.allocate_process _ _ _ 2 1).trans (by rfl)

/-- Concrete ordinary writes form the normalized payment-store tail. -/
private theorem store_trace (xs : List (Nat × Bytes)) : PaymentTrace xs (writeEvents xs) := by
  induction xs with
  | nil => exact .done
  | cons x _ ih => exact .store x.1 x.2 ih

/-- An accepted deterministic store list followed by loader read-back is an actual runtime run. -/
private theorem store_execution (W : World) (c : InvCtx) (xs : List (Nat × Bytes))
    {st last : InvState} {body : TxState} (ok : PaymentBuffer.stores c st xs = .ok last)
    (done : readBack c.abi c.cfg c.frame.programIdx last.buf last.ts c.layout c.release =
      .ok body) : Exec W (.invoke c st (writeEvents xs) (.exit 0) (.ok body)) := by
  induction xs generalizing st with
  | nil => cases ok; exact .exit0 done
  | cons x xs ih =>
    simp only [PaymentBuffer.stores, foldE] at ok
    split at ok
    · contradiction
    · rename_i mid step
      exact .store step (ih ok)

/-- Actual pointer checks and the source's matched current length hold on this info list. -/
private theorem supplied (op : Operation) (n : Nat) (st : InvState)
    (key : st.ts.key 1 = fixtureKey 2) (plain : (st.ts.acct 1).executable = false)
    (word : slice st.buf (vaultSlot.offset + 80) 8 = u64le n) (width : n < 256^8) :
    SuppliedInfo st (request op n) vaultSlot := by
  refine ⟨plain, ?_⟩
  intro k lookup
  change [info n].findIdx? (fun i => i.key == st.ts.key 1) = some k at lookup
  rw [key] at lookup
  have found : [info n].findIdx? (fun i => i.key == fixtureKey 2) = some 0 := rfl
  obtain rfl := Option.some.inj (found.symm.trans lookup)
  change n = leNat (slice st.buf (vaultSlot.offset + 80) 8)
  rw [word]; exact (leNat_leBytes_of_lt width).symm

/-- The finite normalized program satisfies the primitive input contract across both calls. -/
private theorem normalized_trace (W : World) :
    EnrollmentEvents (nominal W) entry frame (instrAcct payer) (instrAcct vault) (instrAcct system)
      (address (fixtureKey 4)) (address (fixtureKey 5)) 255#u8 0#u64 (fixtureKey 3) steps := by
  refine ⟨[], [], ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  change Trace (nominal W) (invCtxOf (nominal W) .v1 entry frame)
    (PaymentBuffer.recordAt mainnet entry frame 0 (instrAcct payer))
    (PaymentBuffer.recordAt mainnet entry frame 1 (instrAcct vault)) 2
    InitSignFixture.signerGroup
    ([] ++ (chunks ((PaymentBuffer.recordAt mainnet entry frame 1 (instrAcct vault)).offset + 88)
      (enrollment (address (fixtureKey 4)) (address (fixtureKey 5)) 255#u8) ++ []))
    start [.allocate, assign] steps
  simp only [positioned.1, positioned.2.1, actual_context, List.nil_append, List.append_nil]
  change Trace (nominal W) context payerSlot vaultSlot 2 InitSignFixture.signerGroup writes start
    [.allocate, assign] steps
  apply Trace.call (st := start) (op := .allocate) (req := request .allocate 0) (ans := answer)
    (checked := rfl) (payer := by intro _ h; cases h)
    (vault := supplied .allocate 0 start rfl rfl original_vault.length (by decide))
    (args := rfl) (signers := rfl)
  intro r
  rw [after_a W r]
  apply Trace.call (st := first) (op := assign) (req := request assign 81) (ans := answer)
    (checked := rfl) (payer := by intro _ h; cases h)
    (vault := supplied assign 81 first rfl rfl first_image.1.length (by decide))
    (args := rfl) (signers := rfl)
  intro _
  exact .finish (store_trace writes)

/-- The three original record ranges are separated even after the 81-byte allocation. -/
private theorem separate :
    payerSlot.offset + 88 + (entry.acct 0).data.length ≤ vaultSlot.offset ∧
      vaultSlot.offset + 88 + 81 ≤ systemSlot.offset + 40 := by decide

/-- Two refreshes and five data writes leave both neighboring records' loader fields intact. -/
private theorem neighbors {last : InvState}
    (write : Overwrite second.buf last.buf (vaultSlot.offset + 88) 81) :
    Fields last.buf payerSlot.offset (entry.acct 0) ∧
      Fields last.buf systemSlot.offset (entry.acct 2) := by
  have roles := PaymentBuffer.records_three mainnet entry frame (instrAcct payer) (instrAcct vault)
    (instrAcct system) rfl (by decide)
  have pay : Fields start.buf payerSlot.offset (entry.acct 0) :=
    positioned.1 ▸ original (ia := instrAcct payer) (i := 0) (by decide)
      (by simp only [roles, List.getElem_cons_zero])
  have sys : Fields start.buf systemSlot.offset (entry.acct 2) :=
    positioned.2.2 ▸ original (ia := instrAcct system) (i := 2) (by decide)
      (by simp only [roles, List.getElem_cons_succ, List.getElem_cons_zero])
  obtain ⟨left, right⟩ := separate
  refine ⟨?_, ?_⟩
  · exact ((pay.disjoint first_image.2 (Or.inl (by omega))).disjoint
      second_image.2 (Or.inl (by omega))).disjoint write (Or.inl (by omega))
  · exact ((sys.disjoint first_image.2 (Or.inr (by omega))).disjoint
      second_image.2 (Or.inr (by omega))).disjoint write (Or.inr right)

/-- The nominal body updates the vault account with the extracted 81-byte enrollment result. -/
private def body : TxState :=
  let bytes := Slh.bytes (Shell.initialData (address (fixtureKey 4)) (address (fixtureKey 5))
    255#u8).val
  secondChild.setAcct 1 {secondChild.acct 1 with data := bytes}

/-- The whole three-account loader accepts the five fitting stores in their actual order. -/
private theorem loader :
    ∃ last, PaymentBuffer.stores context second writes = .ok last ∧
      readBack .v1 .L 3 last.buf last.ts context.layout mainnet.release = .ok body := by
  let domain := address (fixtureKey 4)
  let key := address (fixtureKey 5)
  let data := Slh.bytes (Shell.initialData domain key 255#u8).val
  have width : data.length = 81 := by
    simpa [data, Slh.bytes, Slice.length] using Shell.initialData_length domain key 255#u8
  have size : (enrollment domain key 255#u8).flatten.length = 81 := by
    simp [enrollment, Slh.bytes, pubkey]
  have room : vaultSlot.offset + 88 + 81 ≤ second.buf.length := by
    rw [second_image.2.length, first_image.2.length]; exact original_room
  obtain ⟨last, ok⟩ := EnrollmentFixture.chunks_exist context rfl second (vaultSlot.offset + 88)
    (enrollment domain key 255#u8) (size ▸ room)
  obtain ⟨vaultImage, change, table⟩ := enrollment_stores domain key 255#u8 rfl second_image.1
    (by decide) room ok
  obtain ⟨payerImage, systemImage⟩ := neighbors change
  have pp := payerImage.loader (s := payerSlot) (by decide) (by decide)
  have vv := vaultImage.loader (s := vaultSlot) (by decide) (show data.length < 256^8 by omega)
  have ss := systemImage.loader (s := systemSlot) (by decide) (by decide)
  let sc : SetterCtx := ⟨fixtureKey 3, 1, true, mainnet.release⟩
  have put : setDataFromSlice secondChild sc data = .ok body := by
    unfold setDataFromSlice
    rw [width]
    rfl
  have install :
      readBackAcct .v1 .L secondChild sc ⟨1500000, data.length, data, fixtureKey 3⟩ 0 =
        .ok body := by
    rw [width]
    change (match setDataFromSlice secondChild sc data with
      | .error e => Except.error e
      | .ok t => ownerStep t sc (fixtureKey 3)) = Except.ok body
    rw [put]; rfl
  have payRead : readBackAcct .v1 .L secondChild
      (setterCtxOf secondChild 3 (instrAcct payer) mainnet.release)
      (bufVals .v1 last.buf payerSlot) payerSlot.entryLen = .ok secondChild := by rw [pp]; rfl
  have vaultRead : readBackAcct .v1 .L secondChild
      (setterCtxOf secondChild 3 (instrAcct vault) mainnet.release)
      (bufVals .v1 last.buf vaultSlot) vaultSlot.entryLen = .ok body := by rw [vv]; exact install
  have sysRead : readBackAcct .v1 .L body (setterCtxOf body 3 (instrAcct system) mainnet.release)
      (bufVals .v1 last.buf systemSlot) systemSlot.entryLen = .ok body := by rw [ss]; rfl
  refine ⟨last, ok, ?_⟩
  change last.ts = secondChild at table
  rw [table]
  change readBack .v1 .L 3 last.buf secondChild [payerSlot, vaultSlot, systemSlot] _ = _
  simp only [readBack, show payerSlot.slot = .acct (instrAcct payer) from rfl,
    show vaultSlot.slot = .acct (instrAcct vault) from rfl,
    show systemSlot.slot = .acct (instrAcct system) from rfl, payRead, vaultRead, sysRead]

/-- The successful native Allocate binds its real reply and the resumed caller state. -/
private def callA (W : World) : Invocation (nominal W) context start (request .allocate 0) answer :=
  { prep := ⟨Operation.allocate.frame 0 1 2, [translation 0]⟩
    sync := start, child := firstChild, resumed := first, lengths := [(0, 81)]
    prepare := prepare_a W.prims, enter := enter_a, inner := native_allocate W
    leave := leave_a, reply := rfl }

/-- The successful native Assign binds its real reply and the caller receiving the five stores. -/
private def callB (W : World) : Invocation (nominal W) context first (request assign 81) answer :=
  { prep := ⟨assign.frame 0 1 2, [translation 81]⟩
    sync := first, child := secondChild, resumed := second, lengths := [(0, 81)]
    prepare := prepare_b W.prims, enter := enter_b, inner := native_assign W
    leave := leave_b, reply := rfl }

/-- A successful invocation followed by execution of its return continuation is a runtime CPI. -/
private theorem run_call {W : World} {c : InvCtx} {st : InvState} {req : CpiReq} {ans : SysAns}
    {evs : List (Event × Reply)} {fin : Final} {out : TxState} (r : Invocation W c st req ans)
    (tail : Exec W (.invoke c r.resumed evs fin (.ok out))) :
    Exec W (.invoke c st ((.sys (.invoke req), .sys ans) :: evs) fin (.ok out)) := by
  rw [r.reply]
  exact .cpi r.prepare r.enter r.inner r.leave tail

/-- The selected normalized program runs under an actual pushed outer frame, issues both
signed CPIs, performs the five data stores, passes loader read-back and pops. -/
theorem enrollment_execution (W : World) :
    let final := {body with stack := [], topIndex := 1}
    ProcInstr (nominal W) before frame (.ok final) ∧
      (final.acct 1).owner = fixtureKey 3 ∧ (final.acct 1).data =
        Slh.bytes (Shell.initialData (address (fixtureKey 4)) (address (fixtureKey 5))
          255#u8).val := by
  refine ⟨?_, rfl, rfl⟩
  change Exec (nominal W) (.procInstr before frame (afterProgram (.ok body)))
  apply Exec.run (ts1 := pushed) (by rfl)
  have selected : dispatch (nominal W) entry frame = .sbf .v1 normalized := rfl
  apply Exec.sbf (run := ⟨steps, .exit 0⟩) selected (by decide) ⟨rfl, rfl⟩
  rw [actual_context]
  change Exec (nominal W) (.invoke context start steps (.exit 0) (.ok body))
  obtain ⟨last, ok, done⟩ := loader
  have tail : Exec (nominal W) (.invoke context second (writeEvents writes) (.exit 0) (.ok body)) :=
    store_execution _ _ writes ok done
  exact run_call (callA W) (run_call (callB W) tail)

/-- This loaded fixture supplies the headline theorem's exact adapter binding of the two calls
and five stores, independent of the runtime's final account table. -/
theorem enrollment_adapter (W : World) :
    EmitsInitialization (nominal W) before frame (instrAcct payer) (instrAcct vault)
      (instrAcct system) (address (fixtureKey 4)) (address (fixtureKey 5)) 255#u8 0#u64
      (fixtureKey 3) := by
  intro candidate ok
  have pushedAt : push (nominal W).prof before frame = .ok pushed := rfl
  obtain rfl := Except.ok.inj (ok.symm.trans pushedAt)
  refine ⟨normalized, by rfl, ?_⟩
  intro run _ program _
  rw [program.1]
  exact normalized_trace W

/-- The successful three-role execution satisfies the runtime-to-public-Shell initialization
theorem on the same ledger as the silent-program counterexample. -/
theorem enrollment_correspondence (W : World) (callee : Shell.Callee 4)
    (oracle : Shell.Oracle (projected W) callee) :
    let final := {body with stack := [], topIndex := 1}
    ∃ x : Shell.Initialized (projected W) ledger payer vault system,
      Shell.initialize (projected W) ledger payer vault system (shellBytes frame.data.tail) =
        .ok x ∧
      Shell.dispatch (projected W) callee oracle ledger (word64 (nominal W).sysvars.clock.slot)
        [payer, vault, system] (shellBytes frame.data) = .ok x.ledger ∧
      Represents (projected W) x.ledger final := by
  have unique : before.keys.Nodup := by decide
  have different : before.key frame.programIdx ≠ Ids.systemProgram := by decide
  have wf (i : Fin 4) : (before.acct i.val).WF := by
    fin_cases i <;> unfold Account.WF <;> decide
  let w := shellWorld (nominal W) before.keys unique (before.key frame.programIdx) different
  have rep : Represents w ledger before :=
    represented_entry (nominal W) before unique rfl wf _ different
  let refs := Slice.from [payer, vault, system] (by scalar_tac)
  let wire := Slice.from (shellBytes frame.data) (by change 65 ≤ Usize.max; scalar_tac)
  obtain ⟨x, accepted, dispatch, _, _, represented, _⟩ :=
    initialize_proc_instruction_of_coherent (W := nominal W) (f := frame) unique different
      payer vault system refs wire rfl rfl rfl rfl (valid_reads W) rep
      (by unfold IsIxSysvar; decide) (by unfold IsIxSysvar; decide)
      (show IndexCoherent before from rfl) rfl rfl (by rfl)
      (enrollment_adapter W) (enrollment_execution W).1 callee oracle
  exact ⟨x, accepted, dispatch, represented⟩

end Basalt.RuntimeBridge.EnrollmentRunFixture
