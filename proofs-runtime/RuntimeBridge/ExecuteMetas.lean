/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.EnrollmentTranslation
import Basalt.EntryCorrespondence

/-! # Ordered external calls and CPI privileges

Solanalib first merges repeated account flags by transaction index and then re-expands the
original ordered metas. Every requested privilege is checked against the outer frame or PDA.
-/

open Solanalib.Runtime Aeneas.Std

namespace Basalt.RuntimeBridge.ExecuteMetas

/-- Raw metadata at the normalized SDK boundary, with the supplied account's transaction key. -/
def wireMeta (ts : TxState) (a : InstrAcct) : CpiMeta :=
  ⟨ts.key a.txIdx, if a.signer then 1 else 0, if a.writable then 1 else 0⟩

/-- The signer and writable bits requested at one occurrence, independently of outer privileges. -/
def request {n : Nat} (e : Shell.CallEntry n) : InstrAcct := ⟨e.outer.idx.val,e.signer,e.writable⟩

/-- The exact target, ordered metadata occurrences and instruction payload issued by the SDK. -/
def instruction {n : Nat} (ts : TxState) (c : Shell.Call n) : CpiInstruction :=
  ⟨ts.key c.target.val, c.entries.map (fun e => wireMeta ts (request e)), Slh.bytes c.data⟩

/-- The first merged account for one transaction index. -/
private def lookup (xs : List InstrAcct) (i : Nat) : Option InstrAcct := xs.find? (·.txIdx == i)

/-- The disjunction of each requested flag over all occurrences of an index. -/
def effective (xs : List InstrAcct) (i : Nat) : InstrAcct :=
  ⟨i,xs.any (fun a => a.txIdx == i && a.signer),xs.any (fun a => a.txIdx == i && a.writable)⟩

/-- Adds one requested occurrence to the observed privilege state at the selected index. -/
private def collect (i : Nat) (old : Option InstrAcct) (a : InstrAcct) : Option InstrAcct :=
  if a.txIdx = i then some ⟨i, old.any InstrAcct.signer || a.signer,
    old.any InstrAcct.writable || a.writable⟩ else old

/-- Looking up the runtime's mapped merge retains the originals' transaction indices. -/
private theorem map_lookup (ts : TxState) (acc : List InstrAcct) (a : InstrAcct) (i : Nat) :
    let upd := fun x : InstrAcct => if x.txIdx == a.txIdx then mergeFlags x (wireMeta ts a) else x
    lookup (acc.map upd) i = (lookup acc i).map upd := by
  dsimp only
  unfold lookup
  rw [List.find?_map]
  congr 2
  funext x
  by_cases same : x.txIdx = a.txIdx <;> simp [same,mergeFlags]

/-- A successful single runtime merge is exactly one pointwise Boolean disjunction. -/
private theorem merge_lookup {ts : TxState} {acc out : List InstrAcct} {a : InstrAcct}
    (idx : txIndexOf ts (ts.key a.txIdx) = some a.txIdx)
    (step : mergeMeta ts acc (wireMeta ts a) = .ok out) (i : Nat) :
    lookup out i = collect i (lookup acc i) a := by
  have found : (lookup acc a.txIdx).isSome = acc.any (·.txIdx == a.txIdx) := List.isSome_find?
  unfold mergeMeta at step
  change (match txIndexOf ts (ts.key a.txIdx) with | none => _ | some _ => _) = _ at step
  rw [idx] at step
  by_cases here : acc.any (·.txIdx == a.txIdx) = true
  · simp only [here,↓reduceIte,Except.ok.injEq] at step
    subst out
    rw [map_lookup]
    cases h : lookup acc i with
    | none =>
      by_cases same : a.txIdx = i
      · subst i; rw [h] at found; simp [here] at found
      · simp [collect,same]
    | some x =>
      have ix : x.txIdx = i := by simpa using List.find?_some h
      by_cases same : a.txIdx = i
      · cases s : a.signer <;> cases w : a.writable <;>
          simp [collect,ix,same,mergeFlags,wireMeta,s,w]
      · simp [collect,ix,Ne.symm same,same]
  · simp only [Bool.not_eq_true] at here
    simp only [here,Bool.false_eq_true,↓reduceIte,Except.ok.injEq] at step
    subst out
    by_cases same : a.txIdx = i
    · subst i
      have no : lookup acc a.txIdx = none := by
        cases h : lookup acc a.txIdx with
        | none => rfl
        | some x => rw [h] at found; simp [here] at found
      simp only [lookup] at no ⊢
      cases s : a.signer <;> cases w : a.writable <;>
        simp [no,collect,wireMeta,s,w]
    · simp [lookup,List.find?_append,collect,wireMeta,same]

/-- The successful complete runtime merge gives its pointwise fold at every address. -/
private theorem merge_fold {ts : TxState} (xs : List InstrAcct) (acc out : List InstrAcct)
    (valid : ∀ a ∈ xs, txIndexOf ts (ts.key a.txIdx) = some a.txIdx)
    (ran : foldE (mergeMeta ts) acc (xs.map (wireMeta ts)) = .ok out) (i : Nat) :
    lookup out i = xs.foldl (collect i) (lookup acc i) := by
  induction xs generalizing acc with
  | nil => cases ran; rfl
  | cons a xs ih =>
    simp only [List.map_cons,foldE] at ran
    split at ran
    · contradiction
    · rename_i mid first
      rw [ih mid (fun x mem => valid x (List.mem_cons_of_mem _ mem)) ran,
        merge_lookup (valid a (List.mem_cons_self ..)) first]
      rfl

/-- The fold has the disjunction of the incoming and all requested flags, including repeated
accounts. This calculation is independent of privilege-check success. -/
private theorem totals (i : Nat) (xs : List InstrAcct) (start : Option InstrAcct) :
    let out := xs.foldl (collect i) start
    out.isSome = (start.isSome || xs.any (·.txIdx == i)) ∧
      out.any InstrAcct.signer = (start.any InstrAcct.signer || (effective xs i).signer) ∧
      out.any InstrAcct.writable = (start.any InstrAcct.writable || (effective xs i).writable) := by
  induction xs generalizing start with
  | nil => simp [effective]
  | cons a xs ih =>
    obtain ⟨present,signer,write⟩ := ih (collect i start a)
    simp only [List.foldl_cons]
    rw [present,signer,write]
    by_cases atI : a.txIdx = i
    · simp [collect,effective,atI,List.any_cons,Bool.or_assoc]
    · have off : (a.txIdx == i) = false := by simpa using atI
      simp [collect,effective,atI,off,List.any_cons]

/-- Every requested index is present in the deduplicated runtime table with both exact OR bits. -/
private theorem merged {ts : TxState} {xs dedup : List InstrAcct}
    (valid : ∀ a ∈ xs, txIndexOf ts (ts.key a.txIdx) = some a.txIdx)
    (ran : foldE (mergeMeta ts) [] (xs.map (wireMeta ts)) = .ok dedup) (a : InstrAcct)
      (mem : a ∈ xs) :
    lookup dedup a.txIdx = some (effective xs a.txIdx) := by
  have eq := merge_fold xs [] dedup valid ran a.txIdx
  have h := totals a.txIdx xs none
  change lookup dedup a.txIdx = xs.foldl (collect a.txIdx) none at eq
  rw [← eq] at h
  have present : xs.any (·.txIdx == a.txIdx) = true := List.any_eq_true.mpr ⟨a,mem,by simp⟩
  cases k : lookup dedup a.txIdx with
  | none => simp [k,present] at h
  | some v =>
    have index : v.txIdx = a.txIdx := by simpa using List.find?_some k
    have flags : v.signer = (effective xs a.txIdx).signer ∧
        v.writable = (effective xs a.txIdx).writable := by simpa [k,present] using h
    obtain ⟨vi,vs,vw⟩ := v
    simp only at index flags
    cases index
    exact congrArg some (by cases flags.1; cases flags.2; rfl)

/-- A filter-map that finds every requested value re-expands the entire list in order. -/
private theorem filter_all {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (all : ∀ x ∈ xs, f x = some (g x)) : xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.filterMap_cons,all a (List.mem_cons_self ..),
      ih (fun x mem => all x (List.mem_cons_of_mem _ mem)),List.map_cons]

/-- The runtime membership and privilege checks bound both flags of a merged account. -/
private theorem checked {ts : TxState} {f : Frame} {pdas : List Pubkey} {a : InstrAcct}
    (ok : checkPrivileges ts f pdas a = .ok ()) : f.hasTx a.txIdx = true ∧
      (a.writable = true → f.writableTx a.txIdx = true) ∧
      (a.signer = true → f.signerTx a.txIdx = true ∨ ts.key a.txIdx ∈ pdas) := by
  unfold checkPrivileges at ok
  split at ok
  · cases ok
  · rename_i present
    split at ok
    · cases ok
    · rename_i write
      split at ok
      · cases ok
      · rename_i sign
        refine ⟨by simpa using present,?_,?_⟩
        · intro w; simpa [w] using write
        · intro s
          by_cases signed : f.signerTx a.txIdx = true
          · exact Or.inl signed
          · exact Or.inr (by simpa [s,signed] using sign)

/-- Successful Agave CPI preparation retains the original target lookup and payload. The
callee has one account per ordered occurrence, with the OR of every flag for its index. Each
requested write or signer bit was authorized by the caller or one of its runtime-derived PDAs. -/
theorem prepared {ts : TxState} {caller callee : Frame} (qs : List InstrAcct)
    (target : Pubkey) (data : Bytes) (pdas : List Pubkey)
    (valid : ∀ a ∈ qs, txIndexOf ts (ts.key a.txIdx) = some a.txIdx)
    (ran : prepareCallee ts caller ⟨target,qs.map (wireMeta ts),data⟩ pdas = .ok callee) :
    (∃ pid, instrAcctOf ts caller target = some pid ∧ callee.programIdx = pid.txIdx) ∧
    callee.data = data ∧ callee.accounts = qs.map (fun a => effective qs a.txIdx) ∧
      ∀ a ∈ qs, caller.hasTx a.txIdx = true ∧
        (a.writable = true → caller.writableTx a.txIdx = true) ∧
        (a.signer = true → caller.signerTx a.txIdx = true ∨ ts.key a.txIdx ∈ pdas) := by
  unfold prepareCallee at ran
  split at ran
  · contradiction
  · rename_i dedup table
    split at ran
    · contradiction
    · split at ran
      · contradiction
      · rename_i pid pidFound
        cases ran
        have atIndex (a : InstrAcct) (mem : a ∈ qs) := merged valid table a mem
        refine ⟨⟨pid,pidFound,rfl⟩,rfl,?_,?_⟩
        · unfold calleeAccounts
          rw [List.filterMap_map]
          apply filter_all
          intro a mem
          simpa only [Function.comp_apply,wireMeta,lookup,valid a mem,
            Option.bind_some] using atIndex a mem
        · intro a mem
          have selected := atIndex a mem
          have member := List.mem_of_find?_eq_some selected
          have checks := forE_mem (by assumption) _ member
          change checkPrivileges ts caller pdas (effective qs a.txIdx) = .ok () at checks
          have w (hw : a.writable = true) : (effective qs a.txIdx).writable = true :=
            List.any_eq_true.mpr ⟨a,mem,by simp [hw]⟩
          have s (hs : a.signer = true) : (effective qs a.txIdx).signer = true :=
            List.any_eq_true.mpr ⟨a,mem,by simp [hs]⟩
          obtain ⟨has,cw,cs⟩ := checked checks
          exact ⟨has,fun hw => cw (w hw),fun hs => cs (s hs)⟩

end Basalt.RuntimeBridge.ExecuteMetas
