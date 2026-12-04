/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Entry
import Basalt.Shell

/-! # Entry account prelude

Correspondence for `program/src/entry.rs` at source digest 17235294f2dd: account counts and
Pinocchio duplicate flags. Account loading and the loader's parsing remain external.
-/
open Aeneas Aeneas.Std Result WP

namespace Basalt.EntryLedger

set_option autoImplicit false

/-- The production account-count check accepts exactly the inclusive range 1 through 64. -/
theorem account_count_eq (count : Usize) :
    basalt.entry.account_count count =
      ok (if 0 < count.val ∧ count.val ≤ 64 then .Ok () else
        .Err basalt.solana_program_error.ProgramError.InvalidArgument) := by
  unfold basalt.entry.account_count basalt.entry.MAX_ACCOUNTS
  simp only [basalt_core.MAX_CPI_ACCOUNTS]
  have hadd : 3#usize + 61#usize = ok 64#usize := by
    have hs : 3#usize + 61#usize ⦃ r => r = 64#usize ⦄ := by
      apply spec_mono (UScalar.add_spec (by scalar_tac))
      intro r hr
      apply UScalar.eq_of_val_eq
      simpa using hr
    cases he : 3#usize + 61#usize <;> simp_all
  rw [hadd]
  simp only [bind_ok]
  by_cases hz : count = 0#usize
  · subst count
    simp
  · have hn : 0 < count.val := by
      have : count.val ≠ 0 := by
        intro h
        apply hz
        exact UScalar.eq_of_val_eq h
      omega
    by_cases hb : count > 64#usize
    · have hnot : ¬ count.val ≤ 64 := by simpa using hb
      simp [hz, hb, hnot]
    · have hle : count.val ≤ 64 := by simpa using hb
      simp [hz, hb, hn, hle]

/-- Pinocchio's flag is false precisely when the current identity occurs in the prior prefix.
An out-of-range query has no current account and returns true; the generated loop never uses it. -/
def accountFresh {n : Nat} (refs : List (Shell.Ref n)) (i : Nat) : Bool :=
  match (refs.map Shell.Ref.idx)[i]? with
  | none => true
  | some idx => decide (idx ∉ (refs.map Shell.Ref.idx).take i)

/-- A stateless callback for the generated `read_accounts`; only the duplicate flag is modelled. -/
def accountReader {n : Nat} (refs : List (Shell.Ref n)) :
    core.ops.function.FnMut Unit Usize
      (core.result.Result Bool basalt.solana_program_error.ProgramError) where
  FnOnceInst := { call_once := fun _ i => ok (.Ok (accountFresh refs i.val)) }
  call_mut := fun _ i => ok (.Ok (accountFresh refs i.val), ())

/-- Each representable in-range item has the exact prefix-membership flag. -/
theorem account_fresh_eq {n : Nat} (refs : List (Shell.Ref n)) (i : Nat)
    (hi : i < refs.length) :
    accountFresh refs i = decide
      ((refs.map Shell.Ref.idx)[i]'(by simpa using hi) ∉ (refs.map Shell.Ref.idx).take i) := by
  simp [accountFresh, hi]

/-- Extending a distinct prefix succeeds exactly when the current identity is fresh. -/
theorem prefix_nodup_succ {n : Nat} (refs : List (Shell.Ref n)) (i : Nat)
    (hi : i < refs.length) (hp : ((refs.map Shell.Ref.idx).take i).Nodup) :
    ((refs.map Shell.Ref.idx).take (i + 1)).Nodup ↔ accountFresh refs i = true := by
  rw [account_fresh_eq refs i hi,
    List.take_succ_eq_append_getElem (by simpa using hi)]
  simp only [List.nodup_append, hp, List.nodup_cons, List.not_mem_nil,
    List.nodup_nil, true_and, List.mem_singleton, forall_eq, not_false_eq_true,
    decide_eq_true_eq]
  exact ⟨fun h hm => h _ hm rfl, fun h a ha he => h (he ▸ ha)⟩

/-- The count check accepts the upper endpoint. -/
theorem account_count_positive : basalt.entry.account_count 64#usize = ok (.Ok ()) := by
  rw [account_count_eq]
  rfl

/-- The count check refuses the first count beyond the upper endpoint. -/
theorem account_count_negative : basalt.entry.account_count 65#usize =
    ok (.Err basalt.solana_program_error.ProgramError.InvalidArgument) := by
  rw [account_count_eq]
  rfl

/-- The actual Aeneas loop decides distinct account indices for every representable list. -/
theorem read_accounts_spec {n : Nat} (refs : List (Shell.Ref n)) (count : Usize)
    (hc : count.val = refs.length) :
    basalt.entry.read_accounts (accountReader refs) count () ⦃ r =>
      r = (if (refs.map Shell.Ref.idx).Nodup then (.Ok (), ()) else
        (.Err basalt.solana_program_error.ProgramError.InvalidArgument, ())) ⦄ := by
  unfold basalt.entry.read_accounts basalt.entry.read_accounts_loop
  apply loop.spec_decr_nat (fun s => count.val - s.2.val)
    (fun s => s.2.val ≤ refs.length ∧
      ((refs.map Shell.Ref.idx).take s.2.val).Nodup)
  · intro s inv
    obtain ⟨u, i⟩ := s
    cases u
    change i.val ≤ refs.length ∧
      ((refs.map Shell.Ref.idx).take i.val).Nodup at inv
    unfold basalt.entry.read_accounts_loop.body
    by_cases hi : i < count
    · have hival : i.val < refs.length := by simpa [hc] using hi
      simp only [hi, ↓reduceIte, accountReader, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
      by_cases fresh : accountFresh refs i.val = true
      · simp only [fresh, ↓reduceIte]
        have hb : i.val + (1#usize).val ≤ UScalar.max .Usize := by
          have bound : count.val ≤ UScalar.max .Usize := by scalar_tac
          have one : (1#usize).val = 1 := rfl
          omega
        apply spec_bind (UScalar.add_spec hb)
        intro next hn
        simp only [spec_ok]
        have hn' : next.val = i.val + 1 := by simpa using hn
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hn']
        exact (prefix_nodup_succ refs i.val hival inv.2).mpr fresh
      · have notnodup : ¬ (refs.map Shell.Ref.idx).Nodup := by
          intro h
          have hs := (List.take_sublist (i.val + 1) (refs.map Shell.Ref.idx)).nodup h
          exact fresh ((prefix_nodup_succ refs i.val hival inv.2).mp hs)
        simp [fresh, notnodup]
    · have hieq : i.val = refs.length := by
        have : ¬ i.val < count.val := by simpa using hi
        omega
      have full : (refs.map Shell.Ref.idx).Nodup := by
        simpa only [hieq, ← List.length_map (f := Shell.Ref.idx), List.take_length]
          using inv.2
      simp [hi, full]
  · simp

/-- The generated reader returns `Ok` exactly for distinct identities and `InvalidArgument`
otherwise. The count equals the representable input length; this includes the 1..64 prelude. -/
theorem read_accounts_eq {n : Nat} (refs : List (Shell.Ref n)) (count : Usize)
    (hc : count.val = refs.length) :
    basalt.entry.read_accounts (accountReader refs) count () =
      ok (if (refs.map Shell.Ref.idx).Nodup then (.Ok (), ()) else
        (.Err basalt.solana_program_error.ProgramError.InvalidArgument, ())) := by
  have h := read_accounts_spec refs count hc
  cases he : basalt.entry.read_accounts (accountReader refs) count () <;> simp_all

/-- A single current account is accepted. -/
theorem read_accounts_positive :
    basalt.entry.read_accounts
      (accountReader ([⟨⟨0, by decide⟩, false, false⟩] : List (Shell.Ref 1)))
      1#usize () = ok (.Ok (), ()) := by
  rw [read_accounts_eq _ _ (by rfl)]
  rfl

/-- Reusing the first identity is refused even when the reference flags differ. -/
theorem read_accounts_negative :
    basalt.entry.read_accounts
      (accountReader ([⟨⟨0, by decide⟩, false, false⟩,
        ⟨⟨0, by decide⟩, true, true⟩] : List (Shell.Ref 1)))
      2#usize () =
      ok (.Err basalt.solana_program_error.ProgramError.InvalidArgument, ()) := by
  rw [read_accounts_eq _ _ (by rfl)]
  rfl

end Basalt.EntryLedger
