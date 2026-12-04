/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import RuntimeBridge.ExecuteNested
import RuntimeBridge.ExecutePreparation

/-! # From child execution to the public callee permissions

The returned ledger restrictions come from actual foreign instruction execution. The signer
and writable checks and ordered frame used here are those produced by CPI preparation.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.ExecuteAuthority Basalt.RuntimeBridge.ExecuteMetas

namespace Basalt.RuntimeBridge

/-- A runtime record determines all four public cell fields uniquely. -/
theorem CellRep.unique {x y : Shell.Cell} {a : Account} (left : CellRep x a)
    (right : CellRep y a) : x = y := by
  have own : x.owner = y.owner := by
    simpa using congrArg address (left.owner.symm.trans right.owner)
  have money := UScalar.eq_of_val_eq (left.balance.symm.trans right.balance)
  have bytes : x.data = y.data := (Slice.eq_iff ..).2 (by
    simpa using congrArg shellBytes (left.data.symm.trans right.data))
  have exe := left.executable.symm.trans right.executable
  cases x; cases y
  simp_all

/-- A represented finite ledger sums exactly the runtime account array, including unpassed
indices. -/
theorem Represents.total {n : Nat} {w : Shell.World n} {l : Shell.Ledger n} {s : TxState}
    (rep : Represents w l s) : Shell.total l = s.lamportSum := by
  have table : List.ofFn (fun i : Fin n => (l i).lamports.val) = s.accts.map Account.lamports := by
    apply List.ext_getElem
    · simp [rep.accountCount]
    · intro i hi hj
      have valid : i < n := by simpa using hi
      have bound : i < s.accts.length := rep.accountCount ▸ valid
      simpa only [List.getElem_ofFn,List.getElem_map,TxState.acct,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem bound,Option.getD_some] using (rep.cell ⟨i,valid⟩).balance.symm
  simpa only [Shell.total,TxState.lamportSum,List.sum_ofFn] using congrArg List.sum table

/-- Effective runtime writability is exactly a requested writable occurrence, including
duplicates. -/
theorem ExecuteMetas.writable {n : Nat} (call : Shell.Call n) {f : Frame}
    (positions : f.accounts = (call.entries.map request).map
      (fun a => effective (call.entries.map request) a.txIdx)) (i : Fin n) :
    WritableTx f i.val ↔ call.writes i := by
  constructor
  · rintro ⟨a,member,eq,yes⟩
    rw [positions] at member
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp member
    change q.txIdx = i.val at eq
    obtain ⟨entry,member,flag⟩ := List.any_eq_true.mp yes
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp member
    simp only [Bool.and_eq_true,beq_iff_eq] at flag
    exact ⟨e,mem,Fin.ext (flag.1.trans eq),flag.2⟩
  · rintro ⟨e,mem,eq,yes⟩
    have q : request e ∈ call.entries.map request := List.mem_map_of_mem mem
    refine ⟨effective (call.entries.map request) (request e).txIdx,
      positions ▸ List.mem_map_of_mem q,
      congrArg Fin.val eq,?_⟩
    exact List.any_eq_true.mpr ⟨request e,q,by simp [request,yes]⟩

/-- At synchronized child entry and return, Solanalib implies all six public callee obligations.
The PDA and privilege inputs are the call preparation results. Owner, funds, writability,
zero assignment, and conservation follow from execution, for native and SBF descendants alike. -/
theorem execute_permitted {n : Nat} {w : Shell.World n} {before after : Shell.Ledger n}
    {s t : TxState} {W : World} {f : Frame} (call : Shell.Call n)
    (copied : W.prof.memConfig = .L) (ordinary : Ids.sysvarOwner ≠ pubkey w.program)
    (caller : s.currentProgram = some (pubkey w.program)) (coherent : IndexCoherent s)
    (positions : f.accounts = (call.entries.map request).map
      (fun a => effective (call.entries.map request) a.txIdx)) (target : f.programIdx =
        call.target.val)
    (privileges : call.privileges)
    (pda : w.derivePda w.program call.domain call.key call.bump = some (w.addr call.vault))
    (input : Represents w before s) (output : Represents w after t) (ran : ProcInstr W s f
      (.ok t)) :
    Shell.Permitted w call before after := by
  have rights (foreign : w.addr call.target ≠ w.program) : Protects (pubkey w.program) s t := by
    apply nested copied ordinary caller _ ran
    rw [target,input.key]
    exact fun eq => foreign (by simpa using congrArg address eq)
  refine ⟨privileges,pda,?_,?_,?_,?_⟩
  · intro i absent
    have same := ran.readonly_account coherent i.val (fun yes => absent
      ((writable call positions i).mp yes))
    exact (output.cell i).unique (same ▸ input.cell i)
  · intro foreign i own
    have pre := input.cell i
    have ret := output.cell i
    obtain ⟨owner,bytes,funds⟩ := (rights foreign i.val).owned (pre.owner.trans
      (congrArg pubkey own))
    refine ⟨?_,(Slice.eq_iff ..).2 ?_,?_⟩
    · simpa only [ret.owner,pre.owner,address_pubkey] using congrArg address owner
    · simpa only [ret.data,pre.data,shell_bytes] using congrArg shellBytes bytes
    · simpa only [pre.balance,ret.balance] using funds
  · intro foreign i changed newOwner
    have pre := input.cell i
    have ret := output.cell i
    have previous : (s.acct i.val).owner ≠ pubkey w.program := by
      intro eq
      have was : (before i).owner = w.program := by simpa [pre.owner] using congrArg address eq
      exact changed (newOwner.trans was.symm)
    have zero := (rights foreign i.val).assigned previous (ret.owner.trans
      (congrArg pubkey newOwner))
    have same := List.eq_replicate_of_mem (a := (0 : UInt8)) (l := (t.acct i.val).data)
      (fun b mem => beq_iff_eq.mp (List.all_eq_true.mp zero b mem))
    have size : (t.acct i.val).data.length = (after i).data.length := by
      simp [ret.data,Slh.bytes,Slice.length]
    have zeroByte : (⟨(0 : UInt8).toBitVec⟩ : U8) = 0#u8 := by decide
    calc
      (after i).data.val = shellBytes (t.acct i.val).data := by rw [ret.data,shell_bytes]
      _ = shellBytes (List.replicate (t.acct i.val).data.length 0) := congrArg shellBytes same
      _ = _ := by simp only [shellBytes,List.map_replicate,size,zeroByte]
  · have active : s.stack ≠ [] := by intro nil; simp [TxState.currentProgram,nil] at caller
    exact output.total.trans ((ran.lamports (ran.entry_balanced active)).1.trans input.total.symm)

end Basalt.RuntimeBridge
