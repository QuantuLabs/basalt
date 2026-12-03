import BasaltSlh.Funs
import Slh.Spec

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh

namespace Slh.Verification

/-- A total Aeneas postcondition singles out the returned value. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {v : α}
    (h : m ⦃ r => r = v ⦄) : m = .ok v := by
  cases m using Result.cases <;> simp_all

theorem invalid_length [HashModel] (pk : Array U8 32#usize) (ctx msg : Slice U8)
    (sig : Array U8 7856#usize) (invalid : 255 < ctx.length ∨ 256 < msg.length) :
    verify pk ctx msg sig = .ok false := by
  apply eq_ok_of_spec
  unfold verify
  step
  · simp [HEAD_LEN]
  unfold basalt_slh.begin
  rcases invalid with h | h
  · have hc : Slice.len ctx > 255#usize := by scalar_tac
    simp [hc]
  · have hm : Slice.len msg > 256#usize := by scalar_tac
    by_cases hc : Slice.len ctx > 255#usize <;> simp [hc, hm]

/-- The slice comparison used for public keys and message bindings. -/
@[step] theorem byte_slice_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b
      ⦃ r => r ↔ a.val = b.val ⦄ := by
  have hNe : ∀ x y : U8, core.cmp.PartialEqU8.ne x y ⦃ r => r ↔ x ≠ y ⦄ := by
    intro x y
    change (Result.ok (decide (x ≠ y)) : Result Bool) ⦃ r => r ↔ x ≠ y ⦄
    simp
  apply spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b hNe)
  intro r hr
  exact hr.trans (Slice.eq_iff a b)

@[step] theorem full_slice (a : Array U8 n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) a () ⦃ r => r.val = a.val ⦄ := by
  change Result.ok a.to_slice ⦃ r => r.val = a.val ⦄
  simp

/-- All sixteen bytes of the public root, and the number of layers, determine acceptance. -/
@[step] theorem complete_spec (pk : Array U8 32#usize) (p : Progress) :
    complete pk p ⦃ b => b ↔ p.layers = 7#u8 ∧ pk.val.drop 16 = p.node.val ⦄ := by
  unfold complete
  split
  · step*
    simp_all [LAYERS, Array.to_slice]
  · simp_all [LAYERS]

theorem complete_result (pk : Array U8 32#usize) (p : Progress) :
    complete pk p = .ok (decide (p.layers = 7#u8 ∧ pk.val.drop 16 = p.node.val)) := by
  apply eq_ok_of_spec
  apply spec_mono (complete_spec pk p)
  intro b hb
  cases b <;> simp_all

end Slh.Verification
