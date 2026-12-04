/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Fixtures.EnrollmentRun

/-! # Nested owner participation

The enrollment fixture actually calls System. The foreign outer instruction can therefore
succeed while an account initially owned by System changes both owner and length.
-/

open Solanalib.Runtime Aeneas.Std
open Basalt.RuntimeBridge.EnrollmentEntryFixture
open Basalt.RuntimeBridge.InitSystem.Fixtures

namespace Basalt.RuntimeBridge.ExternalOwnerFixture

/-- A non-System outer instruction changes the owner and length of an initially System-owned
account through authorized child instructions. Whole-call protection applies to an excluded
ancestor, not to the initial owners of all accounts. -/
theorem nested_owner_changes (base : World) :
    ∃ (W : World) (after : TxState), ProcInstr W before frame (.ok after) ∧
      (before.acct 1).owner = Ids.systemProgram ∧ before.key frame.programIdx ≠ Ids.systemProgram ∧
      (after.acct 1).owner ≠ (before.acct 1).owner ∧
      (before.acct 1).data.length = 0 ∧ (after.acct 1).data.length = 81 := by
  have run := EnrollmentRunFixture.enrollment_execution base
  refine ⟨_,_,run.1,rfl,by decide,?_,rfl,?_⟩
  · rw [run.2.1]
    decide
  · rw [run.2.2]
    simpa only [Slh.bytes,List.length_map,Slice.length] using
      Shell.initialData_length (address (fixtureKey 4)) (address (fixtureKey 5)) 255#u8

end Basalt.RuntimeBridge.ExternalOwnerFixture
