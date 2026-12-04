/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Uniform

/-! # Invocation metadata uniformity examples

Checks the extracted uniformity predicate on empty, duplicate, admitted and refused metadata
byte slices.
-/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt

private def emptyMetas : Slice U8 := Slice.from [] (by simp)
private def duplicateMetas : Slice U8 := Slice.from [7#u8, 7#u8] (by scalar_tac)
private def positiveMetas : Slice U8 := Slice.from [1#u8, 66#u8] (by scalar_tac)
private def negativeMetas : Slice U8 := Slice.from [1#u8, 65#u8] (by scalar_tac)
/-- Uniform accepts the empty metadata fixture. -/
theorem uniform_empty : uniform emptyMetas = ok true := by
  apply (uniform_true_iff _).mpr
  intro i j hi
  simp [emptyMetas] at hi
/-- Uniform accepts the fixture containing two identical metadata bytes equal to seven. -/
theorem uniform_duplicates : uniform duplicateMetas = ok true := by
  apply (uniform_true_iff _).mpr
  intro i j hi hj _
  have hi' : i < 2 := hi
  have hj' : j < 2 := hj
  have ii : i = 0 ∨ i = 1 := by omega
  have jj : j = 0 ∨ j = 1 := by omega
  rcases ii with rfl | rfl <;> rcases jj with rfl | rfl <;> rfl
/-- Uniform accepts the fixture bytes one and sixty-six, which request different flags for different
indices. -/
theorem uniform_positive : uniform positiveMetas = ok true := by
  apply (uniform_true_iff _).mpr
  intro i j hi hj heq
  have hi' : i < 2 := hi
  have hj' : j < 2 := hj
  have ii : i = 0 ∨ i = 1 := by omega
  have jj : j = 0 ∨ j = 1 := by omega
  rcases ii with rfl | rfl <;> rcases jj with rfl | rfl <;>
    first
    | rfl
    | (change (1#u8 &&& 63#u8) = (66#u8 &&& 63#u8) at heq
       exact False.elim ((by decide : ¬ (1#u8 &&& 63#u8) = (66#u8 &&& 63#u8)) heq))
    | (change (66#u8 &&& 63#u8) = (1#u8 &&& 63#u8) at heq
       exact False.elim ((by decide : ¬ (66#u8 &&& 63#u8) = (1#u8 &&& 63#u8)) heq))
/-- Uniform rejects the fixture bytes one and sixty-five, which request different flags for the same
index. -/
theorem uniform_negative : uniform negativeMetas = ok false := by
  apply (uniform_false_iff _).mpr
  intro h
  have eq := h 0 1 (by decide) (by decide) (by decide)
  exact (by decide : ¬ (1#u8 = 65#u8)) eq

end Basalt
