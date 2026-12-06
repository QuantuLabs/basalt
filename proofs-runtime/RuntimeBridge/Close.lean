/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.CloseBuffer
import RuntimeBridge.CloseEntry
import RuntimeBridge.Execution
import RuntimeBridge.Commit

/-! # Receipt close loader execution

Relates the receipt borrow marker, the three close stores and ordered loader readback to the public
account-ledger close transition. Successful instruction execution and final transaction storage
are separate conclusions.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge

variable {n : Nat}

/-- The three account writes for the original target length in copied memory, in source order. -/
def closeStores (p : Profile) (ts : TxState) (f : Frame) (value : Nat) : List (Nat × Bytes) :=
  [(MM_INPUT_START + recordOffset .v1 p ts f 0 + 72, u64le value),
   (MM_INPUT_START + recordOffset .v1 p ts f 1 + 4, u32le (closeResizeCounter ts f)),
   (MM_INPUT_START + recordOffset .v1 p ts f 1 + 40, List.replicate 48 0)]

/-- The SDK shared borrow writes the receipt marker twice before the three close writes. -/
def guardedCloseStores (p : Profile) (ts : TxState) (f : Frame) (value : Nat) :
    List (Nat × Bytes) :=
  let addr := MM_INPUT_START + recordOffset .v1 p ts f 1
  (addr, [254]) :: (addr, [255]) :: closeStores p ts f value

/-- Either close schedule retains all intervening load and hash observations. -/
def CloseTrace (p : Profile) (ts : TxState) (f : Frame) (value : Nat)
    (steps : List (Event × Reply)) : Prop :=
  StoreTrace (closeStores p ts f value) steps ∨ StoreTrace (guardedCloseStores p ts f value) steps

/-- For a two-account ABI v1 close with distinct positions, the receipt guard byte is 255 both
before and after the close buffer writes. -/
theorem close_guard_byte (p : Profile) (ts : TxState) (f : Frame) (s r : InstrAcct)
    (accounts : f.accounts = [s, r]) (separate : s.txIdx ≠ r.txIdx) (value : Nat) :
    let off := recordOffset .v1 p ts f 1
    slice (serialize .v1 p ts f) off 1 = [255] ∧
      slice (closeBuffer p ts f value) off 1 = [255] := by
  let off := recordOffset .v1 p ts f 1
  have pos : 1 < (records .v1 p ts f).length := by simp [records_length, accounts]
  have atReceipt : (records .v1 p ts f)[1] =
      recordV1 r.signer r.writable (ts.key r.txIdx) (ts.acct r.txIdx)
        (rentEpochField p (ts.acct r.txIdx)) := by
    simp [records, slots, slotOf, Frame.firstIdx, List.findIdx?_cons, accounts, separate,
      slotRecord]
  have room : 0 + 1 ≤ (records .v1 p ts f)[1].length := by
    rw [atReceipt, length_recordV1]; omega
  have marker := slice_serialize_record (k := 0) pos room
  rw [atReceipt, Nat.add_zero, (recordV1_fields ..).1] at marker
  have left := sponsor_offset p ts f
  have right := receipt_offset p ts f s r accounts separate
  refine ⟨marker, ?_⟩
  exact (close_buffer_slice_unchanged p ts f s r accounts separate value off 1
    (Or.inr (by dsimp [off]; omega)) (Or.inl (by dsimp [off]; omega))
    (Or.inl (by dsimp [off]; omega))).trans marker

private theorem read_pair {ts out : TxState} {pidx : Nat} {buf : Bytes} {release : Release}
    {x y : SerAcct} {s r : InstrAcct} (xs : x.slot = .acct s) (yr : y.slot = .acct r)
    (read : readBack .v1 .L pidx buf ts [x, y] release = .ok out) :
    ∃ mid, readBackAcct .v1 .L ts (setterCtxOf ts pidx s release) (bufVals .v1 buf x)
        x.entryLen = .ok mid ∧
      readBackAcct .v1 .L mid (setterCtxOf mid pidx r release) (bufVals .v1 buf y)
        y.entryLen = .ok out := by
  simp only [readBack, xs, yr] at read
  split at read
  · cases read
  · rename_i mid first
    split at read
    · cases read
    · cases read
      exact ⟨mid, first, by assumption⟩

/-- Successful loader read-back yields the exact Shell cells at every index, conserves
the loaded balances and touches the closed receipt even when it held zero lamports. -/
theorem close_readback {P : Prims} {ts out : TxState} {f : Frame} {s r : Shell.Ref n}
    {seed : Shell.Bytes} {w : Shell.World n} {l : Shell.Ledger n} {p : Profile}
    (reads : CloseReads P ts f s r seed) (rep : Represents w l ts)
    (program : ts.key f.programIdx = pubkey w.program)
    (size : (ts.acct s.idx.val).data.length < 256^8)
    (read : readBack .v1 .L f.programIdx (closeBuffer p ts f (refundValue ts s r)) ts
      (layout .v1 p ts f) p.release = .ok out) :
    Represents w (closeLedger l s r (refundValue ts s r)) out ∧
    out.lamportSum = ts.lamportSum ∧ r.idx.val ∈ out.touched := by
  have hd : (instrAcct s).txIdx ≠ (instrAcct r).txIdx := fun e => reads.separate (Fin.ext e)
  have frame := Changes.of_readBack read
  rw [close_layout p ts f _ _ reads.accounts hd] at read
  obtain ⟨mid, hs, hr⟩ := read_pair (s := instrAcct s) (r := instrAcct r) rfl rfl read
  let value := refundValue ts s r
  rw [close_buffer_sponsor_vals p ts f _ _ reads.accounts hd value reads.fits size] at hs
  rw [close_buffer_receipt_vals p ts f _ _ reads.accounts hd value] at hr
  have a := Changes.of_readBackAcct hs
  have b := Changes.of_readBackAcct hr
  have vs : s.idx.val < ts.accts.length := rep.accountCount.symm ▸ s.idx.isLt
  have vr : r.idx.val < mid.accts.length := a.length.symm ▸ rep.accountCount.symm ▸ r.idx.isLt
  have separateR : mid.acct r.idx.val = ts.acct r.idx.val :=
    a.other _ (fun h => hd h.1.symm)
  obtain ⟨sAccount, sDelta, _⟩ := readback_account vs rfl hs
  obtain ⟨rAccount, rDelta, touched⟩ := readback_account vr rfl hr
  have sponsor : out.acct s.idx.val = {ts.acct s.idx.val with lamports := value} :=
    (b.other _ (fun h => hd h.1)).trans sAccount
  change out.acct r.idx.val = {mid.acct r.idx.val with
    lamports := 0, data := [], owner := Ids.systemProgram} at rAccount
  rw [separateR] at rAccount
  have receipt : (mid.acct r.idx.val).owner ≠ Ids.systemProgram := by
    rw [separateR, reads.owner, program, ← system_pubkey]
    exact fun eq => w.program_distinct (by simpa only [address_pubkey] using congrArg address eq)
  refine ⟨⟨frame.keys ▸ rep.keyCount, frame.length ▸ rep.accountCount, ?_, ?_⟩, ?_, touched receipt⟩
  · intro i
    simpa only [TxState.key, frame.keys] using rep.key i
  · intro i
    by_cases atReceipt : i = r.idx
    · subst i
      rw [rAccount]
      simp only [closeLedger, Shell.put_here, Shell.closedReceipt]
      exact ⟨system_pubkey.symm, rfl, rfl, (rep.cell r.idx).executable⟩
    · by_cases atSponsor : i = s.idx
      · subst i
        rw [sponsor]
        simp only [closeLedger, Shell.put_other _ _ _ _ atReceipt, Shell.put_here]
        exact ⟨(rep.cell _).owner, (word64_val reads.fits).symm, (rep.cell _).data,
          (rep.cell _).executable⟩
      · have right := b.other i.val (fun h => atReceipt (Fin.ext h.1))
        have left := a.other i.val (fun h => atSponsor (Fin.ext h.1))
        simpa only [right, left, closeLedger, Shell.put_other _ _ _ _ atReceipt,
          Shell.put_other _ _ _ _ atSponsor] using rep.cell i
  · change mid.lamportsDelta = ts.lamportsDelta +
      ((refundValue ts s r : Nat) - ((ts.acct s.idx.val).lamports : Int)) at sDelta
    change out.lamportsDelta = mid.lamportsDelta + (0 - ((mid.acct r.idx.val).lamports : Int))
      at rDelta
    rw [separateR] at rDelta
    simp only [refundValue, Nat.cast_add] at sDelta
    have conserved := frame.balance
    omega

/-- Both close schedules leave precisely the canonical buffer and all other invocation fields. -/
theorem close_trace_buffer {W : World} {ts : TxState} {f : Frame} {s r : InstrAcct}
    {value : Nat} {ops : List (Nat × Bytes)} {last : InvState}
    (accounts : f.accounts = [s, r]) (separate : s.txIdx ≠ r.txIdx) (copied : W.prof.memConfig = .L)
    (shape : ops = closeStores W.prof ts f value ∨ ops = guardedCloseStores W.prof ts f value)
    (written : foldE (fun state op => storeRegion (invCtxOf W .v1 ts f) state op.1 op.2)
      (invStateOf W .v1 ts f) ops = .ok last) :
    last = {invStateOf W .v1 ts f with buf := closeBuffer W.prof ts f value} := by
  let c := invCtxOf W .v1 ts f
  let st := invStateOf W .v1 ts f
  have stores : foldE (fun state (op : Nat × Bytes) => storeRegion c state op.1 op.2) st
      (closeStores W.prof ts f value) = .ok last := by
    rcases shape with rfl | rfl
    · exact written
    · let off := recordOffset .v1 W.prof ts f 1
      change foldE (fun state (op : Nat × Bytes) => storeRegion c state op.1 op.2) st
        ((MM_INPUT_START + off, [254]) :: (MM_INPUT_START + off, [255]) ::
          closeStores W.prof ts f value) = .ok last at written
      have free := (close_guard_byte W.prof ts f s r accounts separate value).1
      cases acquire : storeRegion c st (MM_INPUT_START + off) [254] with
      | error e =>
        simp only [foldE, acquire] at written
        cases written
      | ok held =>
        cases release : storeRegion c held (MM_INPUT_START + off) [255] with
        | error e =>
          simp only [foldE, acquire, release] at written
          cases written
        | ok released =>
          have restored := (close_marker_pair (c := c) copied free acquire release).2
          simpa only [foldE, acquire, release, restored] using written
  simp only [closeStores, foldE] at stores
  split at stores
  · cases stores
  · rename_i st1 first
    split at stores
    · cases stores
    · rename_i st2 second
      split at stores
      · cases stores
      · cases stores
        exact close_buffer_store_region W.prof ts f value c st st1 st2 _ copied rfl first second
          (by assumption)

/-- Actual load and hash replies in either successful trace permit readback on the close buffer. -/
theorem close_trace_readback {W : World} {ts out : TxState} {f : Frame} {s r : InstrAcct}
    {value : Nat} {run : Run} (accounts : f.accounts = [s, r]) (separate : s.txIdx ≠ r.txIdx)
    (copied : W.prof.memConfig = .L) (trace : CloseTrace W.prof ts f value run.steps)
    (ran : Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
      run.steps run.final (.ok out))) :
    readBack .v1 .L f.programIdx (closeBuffer W.prof ts f value) ts
      (layout .v1 W.prof ts f) W.prof.release = .ok out := by
  obtain ⟨ops, shape, matched⟩ : ∃ ops, (ops = closeStores W.prof ts f value ∨
      ops = guardedCloseStores W.prof ts f value) ∧ StoreTrace ops run.steps := by
    rcases trace with plain | guarded
    · exact ⟨_, Or.inl rfl, plain⟩
    · exact ⟨_, Or.inr rfl, guarded⟩
  obtain ⟨last, stores, read⟩ := trace_readback matched ran
  rw [close_trace_buffer accounts separate copied shape stores] at read
  change readBack .v1 W.prof.memConfig _ _ ts _ W.prof.release = .ok out at read
  rwa [copied] at read

/-- Every accepted SBF invocation having the handler's checked inputs and ordered stores
has a successful public Shell dispatch with the same ledger. -/
theorem close_invocation {W : World} {ts out : TxState} {f : Frame} {s r : Shell.Ref n}
    {seed : Shell.Bytes} {w : Shell.World n} {l : Shell.Ledger n} {run : Run}
    (reads : CloseReads W.prims ts f s r seed) (rep : Represents w l ts)
    (program : ts.key f.programIdx = pubkey w.program)
    (hash : ∀ bs, (pubkey (w.crypto.sha256 bs)).bytes = W.prims.sha256 (Slh.bytes bs))
    (size : (ts.acct s.idx.val).data.length < 256^8) (copied : W.prof.memConfig = .L)
    (ops : CloseTrace W.prof ts f (refundValue ts s r) run.steps)
    (ran : Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
      run.steps run.final (.ok out)))
    (callee : Shell.Callee n) (oracle : Shell.Oracle w callee) (slot : U64) :
    ∃ l', Shell.dispatch w callee oracle l slot [s, r] (shellBytes f.data) = .ok l' ∧
      Represents w l' out ∧ out.lamportSum = ts.lamportSum ∧ r.idx.val ∈ out.touched := by
  have separate : (instrAcct s).txIdx ≠ (instrAcct r).txIdx :=
    fun h => reads.separate (Fin.ext h)
  have read := close_trace_readback reads.accounts separate copied ops ran
  exact ⟨_, close_dispatch reads rep program hash callee oracle slot,
    close_readback reads rep program size read⟩

/-- The three-store schedule specializes the close correspondence directly. -/
theorem close_invocation_of_stores {W : World} {ts out : TxState} {f : Frame} {s r : Shell.Ref n}
    {seed : Shell.Bytes} {w : Shell.World n} {l : Shell.Ledger n} {run : Run}
    (reads : CloseReads W.prims ts f s r seed) (rep : Represents w l ts)
    (program : ts.key f.programIdx = pubkey w.program)
    (hash : ∀ bs, (pubkey (w.crypto.sha256 bs)).bytes = W.prims.sha256 (Slh.bytes bs))
    (size : (ts.acct s.idx.val).data.length < 256^8) (copied : W.prof.memConfig = .L)
    (ops : StoreTrace (closeStores W.prof ts f (refundValue ts s r)) run.steps)
    (ran : Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
      run.steps run.final (.ok out)))
    (callee : Shell.Callee n) (oracle : Shell.Oracle w callee) (slot : U64) :
    ∃ l', Shell.dispatch w callee oracle l slot [s, r] (shellBytes f.data) = .ok l' ∧
      Represents w l' out ∧ out.lamportSum = ts.lamportSum ∧ r.idx.val ∈ out.touched :=
  close_invocation reads rep program hash size copied (.inl ops) ran callee oracle slot

/-- Successful close runs satisfy the checked inputs and either ordered close schedule. -/
def PerformsClose (W : World) (before : TxState) (f : Frame) (s r : Shell.Ref n)
    (seed : Shell.Bytes) : Prop :=
  ∀ pushed, push W.prof before f = .ok pushed →
    let ts := resetReturnData pushed
    ∃ code, dispatch W ts f = .sbf .v1 code ∧ ∀ run body, code (entryOf W .v1 ts f) run →
      Exec W (.invoke (invCtxOf W .v1 ts f) (invStateOf W .v1 ts f)
        run.steps run.final (.ok body)) →
      CloseReads W.prims ts f s r seed ∧
        CloseTrace W.prof ts f (refundValue ts s r) run.steps

/-- Every successful Solanalib instruction for a bound close program dispatches
successfully in the Shell, conserves loaded lamports and marks the receipt for saving. -/
theorem close_proc_instruction {W : World} {before after : TxState} {f : Frame}
    {s r : Shell.Ref n} {seed : Shell.Bytes} {w : Shell.World n} {l : Shell.Ledger n}
    (ran : ProcInstr W before f (.ok after)) (handler : PerformsClose W before f s r seed)
    (rep : Represents w l (instructionEntry before))
    (program : before.key f.programIdx = pubkey w.program)
    (hash : ∀ bs, (pubkey (w.crypto.sha256 bs)).bytes = W.prims.sha256 (Slh.bytes bs))
    (size : ((instructionEntry before).acct s.idx.val).data.length < 256^8)
    (copied : W.prof.memConfig = .L)
    (callee : Shell.Callee n) (oracle : Shell.Oracle w callee) :
    let l' := closeLedger l s r (refundValue (instructionEntry before) s r)
    Shell.dispatch w callee oracle l (word64 W.sysvars.clock.slot) [s, r] (shellBytes f.data) =
        .ok l' ∧ Represents w l' after ∧ after.lamportSum = before.lamportSum ∧
      r.idx.val ∈ after.touched := by
  obtain ⟨written, runEntry⟩ := instruction_entry ran
  obtain ⟨pushed, body, hp, hb, popped⟩ := instruction_body runEntry
  obtain ⟨code, selected, calls⟩ := handler pushed (by simpa only [push_instructionEntry] using hp)
  obtain ⟨run, emitted, exec⟩ := sbf_run selected hb
  obtain ⟨reads, trace⟩ := calls run body emitted exec
  have keys : (resetReturnData pushed).keys = before.keys := (push_spec hp).1.keys
  have accounts : (resetReturnData pushed).accts = (instructionEntry before).accts := by
    change pushed.accts = (instructionEntry before).accts
    exact push_accounts_of_coherent hp (writeIxSysvarIndex_coherent written)
  have entry := rep.of_accounts keys accounts
  have pid : (resetReturnData pushed).key f.programIdx = pubkey w.program := by
    simpa only [TxState.key, keys] using program
  have capacity : ((resetReturnData pushed).acct s.idx.val).data.length < 256^8 := by
    simpa only [TxState.acct, accounts] using size
  have totalEq : refundValue (resetReturnData pushed) s r =
      refundValue (instructionEntry before) s r := by
    simp only [refundValue, TxState.acct, accounts]
  have dispatchOk := close_dispatch reads entry pid hash callee oracle (word64 W.sysvars.clock.slot)
  obtain ⟨l', same, post, sum, touched⟩ :=
    close_invocation reads entry pid hash capacity copied trace exec callee oracle _
  rw [dispatchOk] at same
  cases same
  rw [totalEq] at dispatchOk post
  have poppedFields := pop_spec popped
  refine ⟨dispatchOk, post.of_accounts poppedFields.1 poppedFields.2.1, ?_, ?_⟩
  · have balance := (writeIxSysvarIndex_spec written).1.balance
    have same : (instructionEntry before).lamportsDelta = before.lamportsDelta := rfl
    have total : after.lamportSum = (instructionEntry before).lamportSum := by
      simpa only [TxState.lamportSum, accounts, poppedFields.2.1] using sum
    omega
  · simpa only [pop_touched popped] using touched

/-- On an index-coherent input the instruction entry is the raw account table. -/
theorem close_proc_instruction_of_coherent {W : World} {before after : TxState} {f : Frame}
    {s r : Shell.Ref n} {seed : Shell.Bytes} {w : Shell.World n} {l : Shell.Ledger n}
    (ran : ProcInstr W before f (.ok after)) (handler : PerformsClose W before f s r seed)
    (rep : Represents w l before) (coherent : IndexCoherent before)
    (program : before.key f.programIdx = pubkey w.program)
    (hash : ∀ bs, (pubkey (w.crypto.sha256 bs)).bytes = W.prims.sha256 (Slh.bytes bs))
    (size : (before.acct s.idx.val).data.length < 256^8) (copied : W.prof.memConfig = .L)
    (callee : Shell.Callee n) (oracle : Shell.Oracle w callee) :
    let l' := closeLedger l s r (refundValue before s r)
    Shell.dispatch w callee oracle l (word64 W.sysvars.clock.slot) [s, r] (shellBytes f.data) =
        .ok l' ∧ Represents w l' after ∧ after.lamportSum = before.lamportSum ∧
      r.idx.val ∈ after.touched := by
  have same := instructionEntry_of_write coherent
  simpa only [same] using close_proc_instruction ran handler
    (by rwa [same]) program hash (by rwa [same]) copied callee oracle

/-- Successful bank commit removes an eligible touched zero-balance account when message keys are
unique. -/
theorem close_removed {B : BankEnv} {tx : Tx} {old : Accounts} {finalState : TxState}
    (i : Fin tx.message.keys.length) (unique : tx.message.keys.Nodup)
    (eligible : tx.message.eligibleForSave B.prof i.val = true)
    (touched : i.val ∈ finalState.touched) (zero : (finalState.acct i.val).lamports = 0) :
    commitSuccess B tx old finalState (tx.message.keys.get i) = none := by
  have saved : savesAccount B tx finalState i.val = true := by
    simp [savesAccount, eligible, TxState.saveEligible, touched]
  rw [commit_at B tx old finalState i unique, saved, ite_eq_left zero]
  rfl

/-- A successful bank execution with the close ledger still present at its final
boundary commits a bank with no receipt at that address. -/
theorem close_transaction {B : BankEnv} {tx : Tx} {old : Accounts} {post : TxState}
    {payer : Account} {nonce : Option (Pubkey × Account)} {w : Shell.World n} {l : Shell.Ledger n}
    {s r : Shell.Ref n} {value : Nat} (admitted : tx.bankCheck = none)
    (checkedNonce : validateNonce B old tx = .ok nonce)
    (checkedPayer : validateFeePayer B old tx = .ok payer) (loaded : checkLoad B old tx = .ok ())
    (executed : Execute B tx (loadedAccounts B old tx payer) (.ok post))
    (rep : Represents w (closeLedger l s r value) post) (touched : r.idx.val ∈ post.touched)
    (keys : tx.message.keys = post.keys) (unique : tx.message.keys.Nodup)
    (eligible : tx.message.eligibleForSave B.prof r.idx.val = true) :
    ∃ bank, ProcTx B old tx bank (.executed (.ok ())) ∧ bank (pubkey (w.addr r.idx)) = none := by
  let i : Fin tx.message.keys.length := ⟨r.idx.val, by rw [keys, rep.keyCount]; exact r.idx.isLt⟩
  have zero : (post.acct i.val).lamports = 0 := by
    change (post.acct r.idx.val).lamports = (0#u64).val
    simpa only [closeLedger, Shell.put_here, Shell.closedReceipt] using (rep.cell r.idx).balance
  have k : tx.message.keys.get i = pubkey (w.addr r.idx) := by
    rw [← rep.key r.idx]
    have hi := i.isLt
    simp only [TxState.key, ← keys, List.getD_eq_getElem?_getD, i, List.get_eq_getElem]
    simp [show r.idx.val < tx.message.keys.length from hi]
  refine ⟨_, ProcTx.executedOk admitted checkedNonce checkedPayer loaded executed, ?_⟩
  rw [← k]
  exact close_removed i unique eligible touched zero

end Basalt.RuntimeBridge
