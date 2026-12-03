import Slh.Digits

set_option linter.concreteInstances false

open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Paths
variable [HashModel]

 theorem chain_body_total (block : Aeneas.Std.Array U8 646#usize) (step : Usize) :
    basalt_slh.chain_loop.body block step ⦃ r =>
      match r with
      | .done _ => True
      | .cont p => step.val < 15 ∧ p.2.val = step.val + 1 ⦄ := by
  unfold basalt_slh.chain_loop.body
  split
  · step*
    unfold basalt_slh.hash.sha256
    step*
  · simp

@[step] theorem chain_total (block : Aeneas.Std.Array U8 646#usize) (step : Usize) :
    basalt_slh.chain block step ⦃ _ => True ⦄ := by
  unfold basalt_slh.chain basalt_slh.chain_loop
  apply loop.spec_decr_nat (fun p => 15 - p.2.val) (fun _ => True)
    (fun _ => True) _ _ ?_ trivial
  rintro ⟨b, s⟩ _
  apply WP.spec_mono (chain_body_total b s)
  intro r hr
  cases r with
  | done b => trivial
  | cont p =>
    simp only at hr ⊢
    constructor
    · trivial
    · obtain ⟨hlt, heq⟩ := hr
      omega

omit [HashModel] in
@[step] theorem truncate_total (hash : Aeneas.Std.Array U8 32#usize) :
    basalt_slh.truncate hash ⦃ _ => True ⦄ := by
  unfold basalt_slh.truncate
  step*

@[step] theorem hash_total (input : Slice U8) :
    basalt_slh.hash.sha256 input ⦃ _ => True ⦄ := by
  unfold basalt_slh.hash.sha256
  step*

 theorem ascend_body_total (path : Slice U8) (height j : Usize)
    (block : Aeneas.Std.Array U8 646#usize) (node : Aeneas.Std.Array U8 16#usize)
    (index : U32) (hlen : height.val * 16 ≤ path.val.length)
    (hheight : height.val ≤ 255) :
    basalt_slh.ascend_loop.body path height block node index j ⦃ r =>
      match r with
      | .done _ => True
      | .cont p => j.val < height.val ∧ p.2.2.2.val = j.val + 1 ⦄ := by
  unfold basalt_slh.ascend_loop.body
  split
  · step*
    split <;> step*
    all_goals repeat (rcases x with ⟨s, back⟩; step*)
    all_goals (simp only [Array.length_to_slice]; change (118 : Nat) ≤ 646; omega)
  · simp

@[step] theorem ascend_total (block : Aeneas.Std.Array U8 646#usize)
    (node : Aeneas.Std.Array U8 16#usize) (path : Slice U8)
    (index : U32) (height : Usize)
    (hlen : height.val * 16 ≤ path.val.length) (hheight : height.val ≤ 255) :
    basalt_slh.ascend block node path index height ⦃ _ => True ⦄ := by
  unfold basalt_slh.ascend basalt_slh.ascend_loop
  apply loop.spec_decr_nat (fun p => height.val - p.2.2.2.val)
    (fun _ => True) (fun _ => True) _ _ ?_ trivial
  rintro ⟨b, n, ix, j⟩ _
  apply WP.spec_mono (ascend_body_total path height j b n ix hlen hheight)
  intro r hr
  cases r with
  | done b => trivial
  | cont p =>
    simp only at hr ⊢
    constructor
    · trivial
    · obtain ⟨hlt, heq⟩ := hr
      omega

omit [HashModel]

attribute [local step] Slh.Digits.nibbles_spec

theorem wots_lengths_body_total (message : Aeneas.Std.Array U8 16#usize)
    (lengths : Aeneas.Std.Array U8 35#usize) (checksum : U16) (i : Usize)
    (hi : i.val ≤ 16) (hc : checksum.val ≤ 30 * i.val) :
    basalt_slh.wots_lengths_loop.body message lengths checksum i ⦃ r =>
      match r with
      | .done p => p.2.val ≤ 480
      | .cont p => p.2.2.val = i.val + 1 ∧ p.2.2.val ≤ 16 ∧
          p.2.1.val ≤ 30 * p.2.2.val ⦄ := by
  unfold basalt_slh.wots_lengths_loop.body
  split
  · step*
  · simp
    omega

@[step] theorem wots_lengths_loop_total (message : Aeneas.Std.Array U8 16#usize)
    (lengths : Aeneas.Std.Array U8 35#usize) (checksum : U16) (i : Usize)
    (hi : i.val ≤ 16) (hc : checksum.val ≤ 30 * i.val) :
    basalt_slh.wots_lengths_loop message lengths checksum i ⦃ r => r.2.val ≤ 480 ⦄ := by
  unfold basalt_slh.wots_lengths_loop
  apply loop.spec_decr_nat (fun p : Aeneas.Std.Array U8 35#usize × U16 × Usize => 16 - p.2.2.val)
    (fun p : Aeneas.Std.Array U8 35#usize × U16 × Usize => p.2.2.val ≤ 16 ∧ p.2.1.val ≤ 30 * p.2.2.val)
    (fun p : Aeneas.Std.Array U8 35#usize × U16 => p.2.val ≤ 480) _ _ ?_ ⟨hi, hc⟩
  rintro ⟨ls, cs, j⟩ ⟨hj, hcs⟩
  apply WP.spec_mono (wots_lengths_body_total message ls cs j hj hcs)
  intro r hr
  cases r with
  | done p => exact hr
  | cont p =>
    simp only at hr ⊢
    obtain ⟨heq, hle, hsum⟩ := hr
    exact ⟨⟨hle, hsum⟩, by omega⟩

@[step] theorem wots_lengths_total (message : Aeneas.Std.Array U8 16#usize) :
    basalt_slh.wots_lengths message ⦃ _ => True ⦄ := by
  unfold basalt_slh.wots_lengths
  step*

end Slh.Paths
