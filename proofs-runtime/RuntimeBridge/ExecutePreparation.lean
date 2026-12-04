/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.ExecuteMetas

/-! # The external-call frame of execute

The vault loader validates the stored seeds. Real CPI preparation checks and re-expands the
metas selected by execute, bounds every requested privilege and preserves the call data.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentTranslation

namespace Basalt.RuntimeBridge.ExecuteMetas

/-- Each resolved CPI position refers to an actual input view of the extracted handler. -/
theorem resolved_members {n : Nat} {accounts : List (Shell.Ref n)} {count : Usize}
    {bs : Shell.Bytes} (resolved : Shell.MetaReads accounts count bs) :
    ∀ e ∈ resolved.entries, e.outer ∈ accounts := by
  induction resolved with
  | nil => simp [Shell.MetaReads.entries]
  | cons h tail ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_of_getElem? h.selected
    · exact ih _ rest

/-- A flag observed at an index in a consistent caller belongs to the actual resolved entry. -/
private theorem outer_flag {f : Frame} {a : InstrAcct} (consistent : f.FlagsConsistent)
    (member : a ∈ f.accounts) (flag : InstrAcct → Bool)
    (yes : f.accounts.any (fun x => x.txIdx == a.txIdx && flag x) = true) : flag a = true := by
  obtain ⟨x,seen,eq,on⟩ := by simpa only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] using yes
  exact consistent x seen a member eq ▸ on

/-- The signer required by the normalized call is derived from the exact stored-bump PDA check
of the loaded vault in the projected runtime world. -/
theorem loaded_signer {W : World} {ts : TxState} (unique : ts.keys.Nodup) {pid : Pubkey}
    (other : pid ≠ Ids.systemProgram) {l : Shell.Ledger ts.keys.length} (vault : Fin ts.keys.length)
    (x : Shell.Loaded (shellWorld W ts.keys unique pid other) l vault)
    (rep : Represents (shellWorld W ts.keys unique pid other) l ts) :
    pdaSigners W.prims pid [InitCpi.vaultSeeds x.record.domain x.record.key x.record.bump] =
      .ok [ts.key vault.val] := by
  rw [rep.key]
  have derived := (InitCpi.signer_iff W.prims (address pid) x.record.domain x.record.key
    ((shellWorld W ts.keys unique pid other).addr vault) x.record.bump).2 x.derived
  simpa only [pubkey_address] using derived

/-- The prepared raw request for the extracted call uses the actual target, ordered positions,
merged privileges and data. A requested signer is an outer signer or the uniquely derived vault. -/
theorem call_prepared {n : Nat} {ts : TxState} {ctx : InvCtx} {req : CpiReq} {prep : CpiPrep}
    (p : Profile) (pr : Prims) (call : Shell.Call n) (count : ts.keys.length = n)
    (unique : ts.keys.Nodup) (valid : ∀ ia ∈ ctx.frame.accounts, ia.txIdx < ts.keys.length)
    (outer : ∀ e ∈ call.entries, instrAcct e.outer ∈ ctx.frame.accounts)
    (consistent : ctx.frame.FlagsConsistent) (ix : req.ix = instruction ts call)
    (groups : req.signers = [InitCpi.vaultSeeds call.domain call.key call.bump])
    (vault : pdaSigners pr (ts.key ctx.frame.programIdx)
      [InitCpi.vaultSeeds call.domain call.key call.bump] = .ok [ts.key call.vault.val])
    (ran : cpiPrepare p pr ctx ts req = .ok prep) :
    let qs := call.entries.map request
    prep.callee.programIdx = call.target.val ∧
      prep.callee.accounts = qs.map (fun a => effective qs a.txIdx) ∧
      prep.callee.data = Slh.bytes call.data ∧ call.privileges ∧
      translateInfos p ctx ts req prep.callee = .ok prep.translated := by
  let qs := call.entries.map request
  have bounded (i : Fin n) : i.val < ts.keys.length := count ▸ i.isLt
  have eqIndex {i j : Nat} (hi : i < ts.keys.length) (hj : j < ts.keys.length)
      (equal : ts.key i = ts.key j) : i = j := by
    have lookupEq := congrArg (txIndexOf ts) equal
    rw [key_lookup unique hi,key_lookup unique hj] at lookupEq
    exact Option.some.inj lookupEq
  have indexed (a : InstrAcct) (mem : a ∈ qs) : txIndexOf ts (ts.key a.txIdx) = some a.txIdx := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact key_lookup unique (bounded e.outer.idx)
  obtain ⟨pdas,derived,checked,infos⟩ := InitCpi.prepared_frame ran
  rw [groups,vault] at derived
  cases derived
  rw [ix] at checked
  have model : instruction ts call =
      ⟨ts.key call.target.val,qs.map (wireMeta ts),Slh.bytes call.data⟩ := by
    simp [instruction,qs,List.map_map,Function.comp_def]
  rw [model] at checked
  obtain ⟨⟨pid,found,pi⟩,data,positions,allowed⟩ := prepared qs _ _ _ indexed checked
  have pidMember := List.mem_of_find?_eq_some found
  have keyEq : ts.key pid.txIdx = ts.key call.target.val := by simpa using List.find?_some found
  refine ⟨pi.trans (eqIndex (valid pid pidMember) (bounded _) keyEq),positions,data,?_,infos⟩
  intro e mem
  have present : request e ∈ qs := List.mem_map_of_mem mem
  obtain ⟨_,w,s⟩ := allowed _ present
  refine ⟨fun h => outer_flag consistent (outer e mem) InstrAcct.writable (w h),?_⟩
  intro signer
  rcases s signer with outside | pda
  · exact Or.inl (outer_flag consistent (outer e mem) InstrAcct.signer outside)
  · exact Or.inr (Fin.ext (eqIndex (bounded _) (bounded _) (List.mem_singleton.mp pda)))

end Basalt.RuntimeBridge.ExecuteMetas
