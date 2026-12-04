import Basalt.Uniform

/-! # Uniform fixtures

Concrete examples of the extracted wallet core. -/

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt

private def emptyMetas : Slice U8 := Slice.from [] (by simp)
private def duplicateMetas : Slice U8 := Slice.from [7#u8, 7#u8] (by scalar_tac)
private def positiveMetas : Slice U8 := Slice.from [1#u8, 66#u8] (by scalar_tac)
private def negativeMetas : Slice U8 := Slice.from [1#u8, 65#u8] (by scalar_tac)
/-- Rust `uniform` — empty input is accepted. Account lookup is external. -/
theorem uniform_empty : uniform emptyMetas = ok true := by
  apply (uniform_true_iff _).mpr
  intro i j hi
  simp [emptyMetas] at hi
/-- Rust `uniform` — repeated identical metadata is accepted. Account lookup is external. -/
theorem uniform_duplicates : uniform duplicateMetas = ok true := by
  apply (uniform_true_iff _).mpr
  intro i j hi hj _
  have hi' : i < 2 := hi
  have hj' : j < 2 := hj
  have ii : i = 0 ∨ i = 1 := by omega
  have jj : j = 0 ∨ j = 1 := by omega
  rcases ii with rfl | rfl <;> rcases jj with rfl | rfl <;> rfl
/-- Rust `uniform` — different low-six-bit indices allow different flags. Account lookup is
external. -/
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
/-- Rust `uniform` — equal indices with different flags are refused. Account lookup is external. -/
theorem uniform_negative : uniform negativeMetas = ok false := by
  apply (uniform_false_iff _).mpr
  intro h
  have eq := h 0 1 (by decide) (by decide) (by decide)
  exact (by decide : ¬ (1#u8 = 65#u8)) eq

end Basalt
