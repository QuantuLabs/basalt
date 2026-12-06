/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.UpdateTrace
import RuntimeBridge.Initialize

/-! # Loader return for an in-place account update

Two ordered frame slots account for the edited record and its peer. The serializer provides
the initial field bytes. Successful copied execution, read-back and pop give the full records.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentBuffer Basalt.RuntimeBridge.EnrollmentReadBack

namespace Basalt.RuntimeBridge.UpdateBytes

/-- The selected SBF run issues the source's elementary edits at the original frame slots.
Loads and pure verifier/SDK queries carry the replies actually checked by the runtime. -/
def Emits (W : World) (before : TxState) (f : Frame) (side : Side) (ed : List Edit) : Prop :=
  ∀ pushed, push W.prof before f = .ok pushed →
    ∃ code, dispatch W (resetReturnData pushed) f = .sbf .v1 code ∧
      ∀ run body, code (entryOf W .v1 (resetReturnData pushed) f) run →
        Exec W (.invoke (invCtxOf W .v1 (resetReturnData pushed) f)
          (invStateOf W .v1 (resetReturnData pushed) f) run.steps run.final (.ok body)) →
        ∃ ops, Ordered (recordOffset .v1 W.prof (resetReturnData pushed) f side.index)
          (recordOffset .v1 W.prof (resetReturnData pushed) f side.peerIndex) ed ops ∧
          PaymentTrace ops run.steps

/-- A represented logical data slice fits the ABI-v1 unsigned length word. -/
private theorem data_width (s : Slice U8) : (Slh.bytes s.val).length < 256^8 := by
  have bound : s.length ≤ Usize.max := by simp
  simp only [Slh.bytes, List.length_map]
  apply Nat.lt_of_le_of_lt bound
  rw [Usize.max, Usize.numBits, UScalarTy.numBits]
  rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> decide

/-- An admitted source edit schedule on a successful copied instruction changes only the target
data, preserving every other full runtime record through loader read-back and pop. -/
theorem proc_records {n : Nat} {W : World} {before after : TxState} {f : Frame}
    {w : Shell.World n} {l : Shell.Ledger n} (side : Side) (t p : Shell.Ref n)
    (frame : f.accounts = side.order (instrAcct t) (instrAcct p)) (different : t.idx ≠ p.idx)
    (rep : Represents w l before) (coherent : IndexCoherent before) (copied : W.prof.memConfig = .L)
    (ed : List Edit) (data : Slice U8)
    (safe : Admitted ((Slh.bytes (l t.idx).data.val).length + MAX_PERMITTED_DATA_INCREASE)
      (Slh.bytes (l t.idx).data.val) ed)
    (bytes : ed.foldl Edit.apply (Slh.bytes (l t.idx).data.val) = Slh.bytes data.val)
    (events : Emits W before f side ed)
    (ran : ProcInstr W before f (.ok after)) :
    Represents w (Shell.put l t.idx {l t.idx with data}) after ∧
      after.acct t.idx.val = {before.acct t.idx.val with data := Slh.bytes data.val} ∧
      ∀ i, i ≠ t.idx.val → after.acct i = before.acct i := by
  obtain ⟨pushed,body,pushOk,called,popped⟩ := instruction_body ran
  let ts := resetReturnData pushed
  let T := PaymentBuffer.recordAt W.prof ts f side.index (instrAcct t)
  let P := PaymentBuffer.recordAt W.prof ts f side.peerIndex (instrAcct p)
  obtain ⟨code,selected,runs⟩ := events pushed pushOk
  obtain ⟨run,accepted,walked⟩ := sbf_run selected called
  obtain ⟨ops,ordered,trace⟩ := runs run body accepted walked
  obtain ⟨last,stores,read⟩ := payment_trace_readback trace walked
  have accts : ts.accts = before.accts := by
    change pushed.accts = before.accts
    exact push_accounts_of_coherent pushOk coherent
  have view (i : Fin n) : ts.acct i.val = before.acct i.val := by simp only [TxState.acct,accts]
  have td : (ts.acct t.idx.val).data = Slh.bytes (l t.idx).data.val :=
    (view _ ▸ (rep.cell t.idx).data)
  have pd : (ts.acct p.idx.val).data = Slh.bytes (l p.idx).data.val :=
    (view _ ▸ (rep.cell p.idx).data)
  have tb : (ts.acct t.idx.val).lamports < 256^8 := by
    rw [view, (rep.cell t.idx).balance]; exact (l t.idx).lamports.bv.isLt
  have pb : (ts.acct p.idx.val).lamports < 256^8 := by
    rw [view, (rep.cell p.idx).balance]; exact (l p.idx).lamports.bv.isLt
  obtain ⟨initial,mt,mp⟩ := entry_pair W.prof ts f side (instrAcct t) (instrAcct p) frame
    (fun eq => different (Fin.ext eq))
  have ok : Admitted (T.entryLen + MAX_PERMITTED_DATA_INCREASE) (ts.acct t.idx.val).data ed := by
    change Admitted ((ts.acct t.idx.val).data.length + _) _ _
    rwa [td]
  have final := ordered_fields (s := invStateOf W .v1 ts f) copied initial ordered ok stores
  change Pair last.buf T.offset P.offset _ {ts.acct t.idx.val with
    data := ed.foldl Edit.apply (ts.acct t.idx.val).data} (ts.acct p.idx.val) at final
  rw [td, bytes] at final
  have unchanged := payment_stores_state copied stores
  change last.ts = ts at unchanged
  change readBack .v1 W.prof.memConfig f.programIdx last.buf last.ts
    (layout .v1 W.prof ts f) W.prof.release = .ok body at read
  rw [unchanged, copied] at read
  have tv := final.targetFields.loader (s := T) tb (data_width data)
  have pv := final.peerFields.loader (s := P) pb (pd ▸ data_width (l p.idx).data)
  have valid (i : Fin n) : i.val < ts.accts.length := by rw [accts,rep.accountCount]; exact i.isLt
  have a := selected_record (s := T) (a := instrAcct t) (layout_nonDupDistinct ..)
    (valid t.idx) mt rfl (by rw [tv]) read
  have b := selected_record (s := P) (a := instrAcct p) (layout_nonDupDistinct ..)
    (valid p.idx) mp rfl (by rw [pv]) read
  rw [tv] at a
  rw [pv] at b
  have table := (pop_spec popped).2.1
  have target : after.acct t.idx.val = {before.acct t.idx.val with data := Slh.bytes data.val} := by
    simpa only [TxState.acct,table,accts,instrAcct,applied] using a
  have peer : after.acct p.idx.val = before.acct p.idx.val := by
    simpa only [TxState.acct,table,accts,instrAcct,applied] using b
  have other (i : Nat) (ne : i ≠ t.idx.val) : after.acct i = before.acct i := by
    by_cases atP : i = p.idx.val
    · exact atP ▸ peer
    apply ran.readonly_account coherent
    rintro ⟨ia, member, eq, _⟩
    cases side <;> simp only [frame, Side.order, List.mem_cons, List.not_mem_nil,
      or_false] at member
    all_goals rcases member with rfl | rfl <;> first | exact ne eq.symm | exact atP eq.symm
  have k := ran.frame after rfl
  refine ⟨⟨k.keys ▸ rep.keyCount, k.length ▸ rep.accountCount, ?_, ?_⟩, target, other⟩
  · intro i; simpa only [TxState.key,k.keys] using rep.key i
  · intro i
    by_cases here : i = t.idx
    · subst i
      rw [Shell.put_here,target]
      exact ⟨(rep.cell _).owner,(rep.cell _).balance,rfl,(rep.cell _).executable⟩
    · rw [Shell.put_other _ _ _ _ here, other i.val (fun h => here (Fin.ext h))]
      exact rep.cell i

/-- Three-account read-back preserves both receipt and sponsor as complete records. -/
theorem proc_records_three {n : Nat} {W : World} {before after : TxState} {f : Frame}
    {w : Shell.World n} {l : Shell.Ledger n} (t p q : Shell.Ref n)
    (frame : f.accounts = [instrAcct t,instrAcct p,instrAcct q])
    (distinct : (f.accounts.map InstrAcct.txIdx).Nodup)
    (rep : Represents w l before) (coherent : IndexCoherent before) (copied : W.prof.memConfig = .L)
    (ed : List Edit) (data : Slice U8)
    (safe : Admitted ((Slh.bytes (l t.idx).data.val).length + MAX_PERMITTED_DATA_INCREASE)
      (Slh.bytes (l t.idx).data.val) ed)
    (bytes : ed.foldl Edit.apply (Slh.bytes (l t.idx).data.val) = Slh.bytes data.val)
    (events : Emits W before f .first ed)
    (ran : ProcInstr W before f (.ok after)) :
    Represents w (Shell.put l t.idx {l t.idx with data}) after ∧
      after.acct t.idx.val = {before.acct t.idx.val with data := Slh.bytes data.val} ∧
      ∀ i, i ≠ t.idx.val → after.acct i = before.acct i := by
  obtain ⟨pushed,body,pushOk,called,popped⟩ := instruction_body ran
  let ts := resetReturnData pushed
  let T := PaymentBuffer.recordAt W.prof ts f 0 (instrAcct t)
  let P := PaymentBuffer.recordAt W.prof ts f 1 (instrAcct p)
  obtain ⟨code,selected,runs⟩ := events pushed pushOk
  obtain ⟨run,accepted,walked⟩ := sbf_run selected called
  obtain ⟨ops,ordered,trace⟩ := runs run body accepted walked
  obtain ⟨last,stores,read⟩ := payment_trace_readback trace walked
  have accts : ts.accts = before.accts := by
    change pushed.accts = before.accts
    exact push_accounts_of_coherent pushOk coherent
  have view (i : Fin n) : ts.acct i.val = before.acct i.val := by simp only [TxState.acct,accts]
  have td : (ts.acct t.idx.val).data = Slh.bytes (l t.idx).data.val :=
    (view _ ▸ (rep.cell t.idx).data)
  have pd : (ts.acct p.idx.val).data = Slh.bytes (l p.idx).data.val :=
    (view _ ▸ (rep.cell p.idx).data)
  have tb : (ts.acct t.idx.val).lamports < 256^8 := by
    rw [view, (rep.cell t.idx).balance]; exact (l t.idx).lamports.bv.isLt
  have pb : (ts.acct p.idx.val).lamports < 256^8 := by
    rw [view, (rep.cell p.idx).balance]; exact (l p.idx).lamports.bv.isLt
  let Q := PaymentBuffer.recordAt W.prof ts f 2 (instrAcct q)
  obtain ⟨initial,initialQ,gap,later,mt,mp,mq⟩ :=
    entry_three W.prof ts f (instrAcct t) (instrAcct p) (instrAcct q) frame distinct
  have ok : Admitted (T.entryLen + MAX_PERMITTED_DATA_INCREASE) (ts.acct t.idx.val).data ed := by
    change Admitted ((ts.acct t.idx.val).data.length + _) _ _
    rwa [td]
  have final := ordered_fields (s := invStateOf W .v1 ts f) copied initial ordered ok stores
  change Pair last.buf T.offset P.offset _ {ts.acct t.idx.val with
    data := ed.foldl Edit.apply (ts.acct t.idx.val).data} (ts.acct p.idx.val) at final
  rw [td, bytes] at final
  have finalQ := ordered_fields_later (s := invStateOf W .v1 ts f) copied initialQ ordered gap later ok stores
  have unchanged := payment_stores_state copied stores
  change last.ts = ts at unchanged
  change readBack .v1 W.prof.memConfig f.programIdx last.buf last.ts
    (layout .v1 W.prof ts f) W.prof.release = .ok body at read
  rw [unchanged, copied] at read
  have tv := final.targetFields.loader (s := T) tb (data_width data)
  have pv := final.peerFields.loader (s := P) pb (pd ▸ data_width (l p.idx).data)
  have qd : (ts.acct q.idx.val).data = Slh.bytes (l q.idx).data.val :=
    (view _ ▸ (rep.cell q.idx).data)
  have qb : (ts.acct q.idx.val).lamports < 256^8 := by
    rw [view, (rep.cell q.idx).balance]; exact (l q.idx).lamports.bv.isLt
  have qv := finalQ.peerFields.loader (s := Q) qb (qd ▸ data_width (l q.idx).data)
  have valid (i : Fin n) : i.val < ts.accts.length := by rw [accts,rep.accountCount]; exact i.isLt
  have a := selected_record (s := T) (a := instrAcct t) (layout_nonDupDistinct ..)
    (valid t.idx) mt rfl (by rw [tv]) read
  have b := selected_record (s := P) (a := instrAcct p) (layout_nonDupDistinct ..)
    (valid p.idx) mp rfl (by rw [pv]) read
  have qread := selected_record (s := Q) (a := instrAcct q) (layout_nonDupDistinct ..)
    (valid q.idx) mq rfl (by rw [qv]) read
  rw [qv] at qread
  rw [tv] at a
  rw [pv] at b
  have table := (pop_spec popped).2.1
  have target : after.acct t.idx.val = {before.acct t.idx.val with data := Slh.bytes data.val} := by
    simpa only [TxState.acct,table,accts,instrAcct,applied] using a
  have peer : after.acct p.idx.val = before.acct p.idx.val := by
    simpa only [TxState.acct,table,accts,instrAcct,applied] using b
  have sponsor : after.acct q.idx.val = before.acct q.idx.val := by
    simpa only [TxState.acct,table,accts,instrAcct,applied] using qread
  have other (i : Nat) (ne : i ≠ t.idx.val) : after.acct i = before.acct i := by
    by_cases atP : i = p.idx.val
    · exact atP ▸ peer
    by_cases atQ : i = q.idx.val
    · exact atQ ▸ sponsor
    apply ran.readonly_account coherent
    rintro ⟨ia, member, eq, _⟩
    simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ne eq.symm
    · exact atP eq.symm
    · exact atQ eq.symm
  have k := ran.frame after rfl
  refine ⟨⟨k.keys ▸ rep.keyCount, k.length ▸ rep.accountCount, ?_, ?_⟩, target, other⟩
  · intro i; simpa only [TxState.key,k.keys] using rep.key i
  · intro i
    by_cases here : i = t.idx
    · subst i
      rw [Shell.put_here,target]
      exact ⟨(rep.cell _).owner,(rep.cell _).balance,rfl,(rep.cell _).executable⟩
    · rw [Shell.put_other _ _ _ _ here, other i.val (fun h => here (Fin.ext h))]
      exact rep.cell i

/-- The public account dispatcher, extracted ledger entry and translated Rust dispatcher all
return the specified application ledger for the same wire and ordered account views. -/
structure Returned {n : Nat} (w : Shell.World n) {c : Shell.Callee n} (o : Shell.Oracle w c)
    (l out : Shell.Ledger n) (slot : U64) (refs : Slice (Shell.Ref n))
      (wire : Slice U8) : Prop where
  shell : Shell.dispatch w c o l slot refs.val wire.val = .ok out
  raw : EntryLedger.raw w o l slot refs wire = .ok out
  rust : basalt.entry.dispatch (EntryLedger.runtime w o slot (refs.val.head?.map Shell.Ref.idx))
    l refs wire = .ok (.Ok (), out)

/-- A public account-model dispatch result fixes the translated Rust dispatcher return. -/
theorem from_dispatch {n : Nat} {w : Shell.World n} {c : Shell.Callee n} {o : Shell.Oracle w c}
    {l out : Shell.Ledger n} {slot : U64} {refs : Slice (Shell.Ref n)} {wire : Slice U8}
    (h : Shell.dispatch w c o l slot refs.val wire.val = .ok out) :
    Returned w o l out slot refs wire := by
  have raw := (EntryLedger.raw_eq_dispatch w o l slot refs wire).trans h
  exact ⟨h,raw,((EntryLedger.raw_returned_iff w o l out slot refs wire).mp raw).2.2⟩

end Basalt.RuntimeBridge.UpdateBytes
