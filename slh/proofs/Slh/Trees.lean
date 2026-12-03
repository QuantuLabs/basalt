import Slh.Paths

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Trees
open Slh.Paths
variable [HashModel]

omit [HashModel] in
@[step] theorem address_total (block : Aeneas.Std.Array U8 646#usize)
    (layer kind : U8) (tree : U64) (keypair : U32) :
    basalt_slh.address block layer tree kind keypair ⦃ _ => True ⦄ := by
  unfold basalt_slh.address
  step*

attribute [local step] Slh.Digits.fors_digit_total

theorem xmss_body_total (sig : Slice U8) (lengths : Aeneas.Std.Array U8 35#usize)
    (block : Aeneas.Std.Array U8 646#usize) (endpoints : Aeneas.Std.Array U8 560#usize)
    (i : Usize) (hlen : 560 ≤ sig.val.length) :
    basalt_slh.xmss_pk_loop.body sig lengths block endpoints i ⦃ r =>
      match r with
      | .done _ => True
      | .cont p => i.val < 35 ∧ p.2.2.val = i.val + 1 ⦄ := by
  unfold basalt_slh.xmss_pk_loop.body
  split
  · step*
  · simp

@[step] theorem xmss_loop_total (block : Aeneas.Std.Array U8 646#usize)
    (sig : Slice U8) (lengths : Aeneas.Std.Array U8 35#usize)
    (endpoints : Aeneas.Std.Array U8 560#usize) (i : Usize)
    (hlen : 560 ≤ sig.val.length) :
    basalt_slh.xmss_pk_loop block sig lengths endpoints i ⦃ _ => True ⦄ := by
  unfold basalt_slh.xmss_pk_loop
  apply loop.spec_decr_nat (fun p => 35 - p.2.2.val)
    (fun _ => True) (fun _ => True) _ _ ?_ trivial
  rintro ⟨b, es, j⟩ _
  apply WP.spec_mono (xmss_body_total sig lengths b es j hlen)
  intro r hr
  cases r with
  | done p => trivial
  | cont p =>
    simp only at hr ⊢
    exact ⟨trivial, by obtain ⟨hlt, heq⟩ := hr; omega⟩

@[step] theorem xmss_pk_total (block : Aeneas.Std.Array U8 646#usize)
    (sig : Slice U8) (message : Aeneas.Std.Array U8 16#usize)
    (layer : U8) (tree : U64) (leaf : U32) (hlen : 704 ≤ sig.val.length) :
    basalt_slh.xmss_pk block sig message layer tree leaf ⦃ _ => True ⦄ := by
  unfold basalt_slh.xmss_pk
  step*

theorem fors_body_total (sig : Slice U8) (digest : Aeneas.Std.Array U8 32#usize)
    (block : Aeneas.Std.Array U8 646#usize) (roots : Aeneas.Std.Array U8 224#usize)
    (i : Usize) (hlen : 2928 ≤ sig.val.length) :
    basalt_slh.fors_pk_loop.body sig digest block roots i ⦃ r =>
      match r with
      | .done _ => True
      | .cont p => i.val < 14 ∧ p.2.2.val = i.val + 1 ⦄ := by
  unfold basalt_slh.fors_pk_loop.body
  split
  · step*
  · simp

@[step] theorem fors_loop_total (block : Aeneas.Std.Array U8 646#usize)
    (sig : Slice U8) (digest : Aeneas.Std.Array U8 32#usize)
    (roots : Aeneas.Std.Array U8 224#usize) (i : Usize)
    (hlen : 2928 ≤ sig.val.length) :
    basalt_slh.fors_pk_loop block sig digest roots i ⦃ _ => True ⦄ := by
  unfold basalt_slh.fors_pk_loop
  apply loop.spec_decr_nat (fun p => 14 - p.2.2.val)
    (fun _ => True) (fun _ => True) _ _ ?_ trivial
  rintro ⟨b, rs, j⟩ _
  apply WP.spec_mono (fors_body_total sig digest b rs j hlen)
  intro r hr
  cases r with
  | done p => trivial
  | cont p =>
    simp only at hr ⊢
    exact ⟨trivial, by obtain ⟨hlt, heq⟩ := hr; omega⟩

@[step] theorem fors_pk_total (block : Aeneas.Std.Array U8 646#usize)
    (sig : Slice U8) (digest : Aeneas.Std.Array U8 32#usize)
    (tree : U64) (leaf : U32) (hlen : 2928 ≤ sig.val.length) :
    basalt_slh.fors_pk block sig digest tree leaf ⦃ _ => True ⦄ := by
  unfold basalt_slh.fors_pk
  step*
end Slh.Trees
