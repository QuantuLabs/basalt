/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentBuffer

/-! # The child's view of pending caller stores

Copied ABI-v1 account infos read the live caller buffer. The runtime changes precisely the
three writable fields of translated indices. Unpassed indices keep their entry records.
-/

open Solanalib.Runtime
open Basalt.RuntimeBridge.EnrollmentBuffer

namespace Basalt.RuntimeBridge.ExecuteCopyIn

/-- The SDK supplies owner, lamports and logical data; the runtime retains executable and rent
epoch. -/
def applyView (original view : Account) : Account :=
  {original with lamports := view.lamports,owner := view.owner,data := view.data}

/-- One admitted in-region copy-in applies the four observed fields through the actual setters
and preserves every other record as well as the entire caller buffer. -/
private theorem one {p : Profile} {c : InvCtx} {s t : InvState} {x : Translated} {a : Account}
    (abi : c.abi = .v1) (cfg : c.cfg = .L) (region : x.inRegion = true)
    (live : x.info.dataLen = a.data.length) (fields : Fields s.buf x.ser.offset a)
    (lam : a.lamports < 256^8) (valid : x.t < s.ts.accts.length)
    (ok : updateCalleeOne p c s x = .ok t) :
    t.buf = s.buf ∧ t.ts.acct x.t = applyView (s.ts.acct x.t) a ∧
      ∀ i, i ≠ x.t → t.ts.acct i = s.ts.acct i := by
  let sc : SetterCtx := ⟨s.ts.key c.frame.programIdx,x.t,x.callerWritable,p.release⟩
  have views := fields.caller abi region live lam
  have ch := Changes.of_updateCalleeOne ok
  have other (i : Nat) (neq : i ≠ x.t) := ch.other i (fun hit => neq hit.1)
  unfold updateCalleeOne at ok
  rw [views] at ok
  simp only [cfg] at ok
  split at ok
  · contradiction
  · rename_i u first
    split at ok
    · contradiction
    · rename_i mid pass
      split at pass
      · contradiction
      · rename_i v second
        cases pass
        split at ok
        · contradiction
        · rename_i z third
          cases ok
          have va : sc.txIdx < s.ts.accts.length := valid
          have vb : sc.txIdx < u.accts.length := (Changes.of_lamportStep first).length.symm ▸ va
          have vc : sc.txIdx < v.accts.length := (Changes.of_dataStep (cfg :=
            .L) second).length.symm ▸ vb
          have e1 : u.acct x.t = {s.ts.acct x.t with lamports := a.lamports} :=
            (lamportStep_result va first).1
          have e2 : v.acct x.t = {u.acct x.t with data := a.data} :=
            (dataStepL_result vb rfl second).1
          have e3 : z.acct x.t = {v.acct x.t with owner := a.owner} := (ownerStep_result vc third).1
          exact ⟨rfl,by rw [e3,e2,e1]; rfl,other⟩

/-- The synchronized child table contains the caller's observed buffer fields for precisely the
translated indices. Duplicate occurrences of the same view are harmless. An omitted index keeps
its entire unsynchronized entry record, even when its caller bytes have pending stores. -/
theorem accounts {p : Profile} {c : InvCtx} {s t : InvState} {tr : List Translated}
    (view : Nat → Account) (abi : c.abi = .v1) (cfg : c.cfg = .L)
    (images : ∀ x ∈ tr, x.inRegion = true ∧ x.info.dataLen = (view x.t).data.length ∧
      Fields s.buf x.ser.offset (view x.t) ∧ (view x.t).lamports < 256^8 ∧ x.t < s.ts.accts.length)
    (ok : updateCallee p c s tr = .ok t) :
    t.buf = s.buf ∧ ∀ i, t.ts.acct i = if tr.any (fun x => x.t == i) then
      applyView (s.ts.acct i) (view i) else s.ts.acct i := by
  induction tr generalizing s with
  | nil => cases ok; exact ⟨rfl,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [updateCallee] at ok
    split at ok
    · contradiction
    · rename_i mid first
      obtain ⟨reg,live,fields,lam,valid⟩ := images x (List.mem_cons_self ..)
      obtain ⟨buf,own,other⟩ := one abi cfg reg live fields lam valid first
      have len := (Changes.of_updateCalleeOne first).length
      obtain ⟨same,tail⟩ := ih (s := mid) (fun y mem => by
        simpa only [buf,len] using images y (List.mem_cons_of_mem _ mem)) ok
      refine ⟨same.trans buf,fun i => ?_⟩
      rw [tail i]
      by_cases hit : i = x.t
      · subst i
        cases seen : xs.any (fun y => y.t == x.t) <;> simp [own,List.any_cons,seen,applyView]
      · simp [other i hit,List.any_cons,Ne.symm hit]


/-- If every translated peer exposes its entry record, copy-in preserves the represented
ledger even when an omitted account has pending bytes in the caller buffer. -/
theorem represented {n : Nat} {w : Shell.World n} {l : Shell.Ledger n}
    {p : Profile} {c : InvCtx} {s t : InvState} {tr : List Translated}
    (rep : Represents w l s.ts) (abi : c.abi = .v1) (cfg : c.cfg = .L)
    (peers : ∀ x ∈ tr, x.inRegion = true ∧ x.info.dataLen = (s.ts.acct x.t).data.length ∧
      Fields s.buf x.ser.offset (s.ts.acct x.t) ∧ x.t < s.ts.accts.length)
    (ok : updateCallee p c s tr = .ok t) : Represents w l t.ts := by
  obtain ⟨_, view⟩ := accounts s.ts.acct abi cfg (fun x mem => by
    obtain ⟨region, len, fields, valid⟩ := peers x mem
    let i : Fin n := ⟨x.t, rep.accountCount ▸ valid⟩
    refine ⟨region, len, fields, ?_, valid⟩
    rw [(rep.cell i).balance]
    exact (l i).lamports.bv.isLt) ok
  have shape := Changes.of_updateCallee ok
  refine ⟨shape.keys ▸ rep.keyCount, shape.length ▸ rep.accountCount, ?_, ?_⟩
  · intro i; simpa only [TxState.key, shape.keys] using rep.key i
  · intro i; simpa only [view, applyView, ite_self] using rep.cell i

end Basalt.RuntimeBridge.ExecuteCopyIn
