import Slh.Public
import Slh.Indices

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh
namespace Slh.Verification

private theorem cut_slice (xs : Spec.Bytes) (start count len : Nat) (h : start + count ≤ len) :
    Spec.slice xs start count = Spec.slice (xs.take len) start count := by
  simp [Spec.slice, List.drop_take, List.take_take, Nat.min_eq_left (by omega : count ≤ len-start)]

/-- The SHA2-128s digest used by the head of a pure signature. -/
def headDigest (sha : Spec.SHA256) (pk : Array U8 32#usize) (ctx msg head : Slice U8) : Spec.Bytes :=
  Spec.hMsg sha ((Slh.bytes head.val).take 16) ((Slh.bytes pk.val).take 16)
    ((Slh.bytes pk.val).drop 16)
    ([0, UInt8.ofNat ctx.length] ++ Slh.bytes ctx.val ++ Slh.bytes msg.val)

theorem begin_indices [h : HashModel] (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) (hh : head.length = 2928) :
    basalt_slh.begin pk ctx msg head ⦃ r => ∃ p, r = some p ∧ p.layers = 0#u8 ∧
      p.tree.val = Spec.toInt (Spec.slice (headDigest h.sha256 pk ctx msg head) 21 7) % 2^54 ∧
      p.leaf.val = Spec.toInt (Spec.slice (headDigest h.sha256 pk ctx msg head) 28 2) % 512 ⦄ := by
  have hc' : ¬ ctx.len > 255#usize := by scalar_tac
  have hm' : ¬ msg.len > 256#usize := by scalar_tac
  have hh' : head.len = HEAD_LEN := by unfold HEAD_LEN; scalar_tac
  simp only [basalt_slh.begin, hc', hm', hh', ite_false, bne_self_eq_false, Bool.false_eq_true]
  step with Slh.Framing.message_digest_hMsg pk ctx msg head hc hm (by omega) as ⟨d, hd⟩
  step with Slh.Indices.digest_indices_exact d as ⟨tree, leaf, ht, hl, htree, hleaf⟩
  step*
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · rw [ht, cut_slice (Slh.bytes d.val) 21 7 30 (by omega), hd]
    rfl
  · rw [hl, cut_slice (Slh.bytes d.val) 28 2 30 (by omega), hd]
    rfl

end Slh.Verification
