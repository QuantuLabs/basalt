/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellWitness
import Basalt.ShellIntegrity

/-! # Nominal enrollment and PDA examples

Proves successful nominal initialization, unique derivation tuples for its vault address, and
reachability of the fixture's initial ledger.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

/-- The raw nominal initialize instruction produces the expected initialized ledger. -/
theorem nominal_initialize :
    dispatch (world withdrawBytes) unchangedCallee unusedOracle initial 90#u64
      [sponsorRef, vaultRef, systemRef] initializeData = .ok initializedLedger := by
  have topup : UScalar.saturating_sub 10#u64 100#u64 = 0#u64 := by decide
  have nzD : domain ≠ systemId := by decide
  have nzK : key ≠ systemId := by decide
  change (do
    let x ← «initialize» (world withdrawBytes) initial sponsorRef vaultRef systemRef
      (domain.val ++ key.val)
    pure x.ledger) = .ok initializedLedger
  unfold «initialize»
  rw [observe_of_ok initialize_fields]
  dsimp only [Bind.bind, Except.bind]
  simp [observe, check, World.rent, world, sponsorRef, vaultRef, systemRef, empty, Slice.length,
    nzD, nzK, fromOption, topup, initTransfer, initAllocate, initAssign, Initialized.ledger, Initialized.payerCell, Initialized.vaultCell,
    initializedLedger, Bind.bind, Except.bind, pure, Except.pure]
  change put (put initial 0 (initial 0)) 1 _ = put initial 1 _
  congr 1
  exact Function.update_eq_self ..

/-- Any two derivations of the nominal fixture vault address agree on program, domain, key and bump.
-/
theorem nominal_pda_unique : PdaUniqueAt (world withdrawBytes) (address 2) := by
  intro p d k b p' d' k' b' h h'
  simp only [world] at h h'
  split at h
  · rename_i same
    split at h'
    · rename_i same'
      rcases same with ⟨rfl, rfl, rfl, rfl⟩
      rcases same' with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · cases h'
  · cases h

theorem initial_reachable : Reachable (world withdrawBytes) unchangedCallee initial := by
  let l : Ledger 6 := put initial 4 ⟨systemId, 10#u64, empty, false⟩
  have genesis : Reachable (world withdrawBytes) unchangedCallee l := by
    apply Reachable.genesis
    intro i
    fin_cases i <;> simp [l, put, initial, world] <;> decide
  let a : SystemAllocation (world withdrawBytes) l 4 :=
    ⟨by simp [l, empty, Slice.length], 93#usize, program⟩
  have allocated : a.ledger = initial := by
    funext i
    by_cases same : i = 4
    · subst i
      rfl
    · simp [SystemAllocation.ledger, a, l, same]
  rw [← allocated]
  exact Reachable.system genesis a

end Basalt.Shell.Fixture
