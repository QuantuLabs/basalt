import Slh.Receipt
import Slh.Codec

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh
namespace Slh.Receipt

private theorem to_array (n : Usize) (s : Slice U8) (hs : s.length = n.val) :
    receipt.array n s ⦃ r => r.val = s.val ⦄ := by
  unfold receipt.array
  step*
  simp_all [Array.from_slice]

private theorem stored (s : Slice U8) (k b : Array U8 32#usize) (p : Progress)
    (hs : s.length = 93) (hp : p.layers.val ≤ 7) :
    receipt.write s k b p ⦃ r => r.val[0]!.val = p.layers.val + 1 ∧
      r.val.slice 1 33 = k.val ∧ r.val.slice 33 65 = b.val ⦄ := by
  rw [Codec.write_result s k b p hs (by omega)]
  simp only [spec_ok, Codec.encoded_val]
  have h := Codec.encode_slices k b p
  refine ⟨?_, h.1, h.2.1⟩
  have hh : (Codec.encode k b p)[0]! = (⟨BitVec.ofNat 8 (p.layers.val+1)⟩ : U8) := by
    simp [Codec.encode, List.append_assoc]
  rw [hh]
  exact Codec.stage_val p (by omega)

attribute [local step] to_array stored

theorem step_fields [HashModel] (state layers : Slice U8) :
    receipt.step state layers ⦃ r => match r.1 with
      | .Err _ => r.2 = state
      | .Ok _ => r.2.val[0]!.val = state.val[0]!.val + layers.length / 704 ∧
          state.val[0]!.val < r.2.val[0]!.val ∧
          r.2.val.slice 1 33 = state.val.slice 1 33 ∧
          r.2.val.slice 33 65 = state.val.slice 33 65 ⦄ := by
  by_cases hn : state.length = 93
  · have hl : state.len = receipt.RECEIPT_LEN := by unfold receipt.RECEIPT_LEN; scalar_tac
    have hh : Slice.index_usize state 0#usize = .ok state.val[0]! := by
      have hb : 0 < state.val.length := by change 0 < state.length; omega
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hb]
    have hv : receipt.VERIFIED = .ok 8#u8 := by unfold receipt.VERIFIED LAYERS; rfl
    simp only [receipt.step, hl, hh, hv, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    step*
    step with Slh.Stages.advance_count
    split <;> simp_all only [bind_ok] <;> step*
  · rw [step_wrong_length state layers hn]
    simp

end Slh.Receipt
