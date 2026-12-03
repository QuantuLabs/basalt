import Slh.Receipt

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh
namespace Slh.Receipt.History
variable [HashModel]

/-- The original chunks, in call order; each edge is an actual successful advance. -/
inductive Advances (sd : Array U8 16#usize) : Progress → List (Slice U8) → Progress → Prop where
  | nil (p) : Advances sd p [] p
  | snoc {first p q groups chunk} (previous : Advances sd first groups p)
      (success : advance sd p chunk = .ok (some q)) :
      Advances sd first (groups ++ [chunk]) q

inductive Steps : Slice U8 → List (Slice U8) → Slice U8 → Prop where
  | nil (state) : Steps state [] state
  | snoc {initial state out groups chunk} (previous : Steps initial groups state)
      (success : receipt.step state chunk = .ok (.Ok (), out)) :
      Steps initial (groups ++ [chunk]) out

theorem advance_bounds {sd : Array U8 16#usize} {p q : Progress} {chunk : Slice U8}
    (success : advance sd p chunk = .ok (some q)) :
    q.layers.val = p.layers.val + chunk.length / 704 ∧
      q.layers.val ≤ 7 ∧ p.layers.val < q.layers.val := by
  have h := Stages.advance_count sd p chunk
  rw [success] at h
  simpa only [WP.spec_ok] using h

theorem advances_count {sd : Array U8 16#usize} {p q : Progress} {groups : List (Slice U8)}
    (trace : Advances sd p groups q) :
    q.layers.val = p.layers.val + (groups.map (fun g => g.length / 704)).sum := by
  induction trace with
  | nil => simp
  | @snoc p q groups chunk previous success ih =>
    have hb := advance_bounds success
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

end Slh.Receipt.History
