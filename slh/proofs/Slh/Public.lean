import Slh.Stages
import Slh.Framing
import Slh.Verification
import Slh.Digits
import Slh.Binding

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result

attribute [local step] Slh.Framing.message_digest_total Slh.Digits.digest_indices_total
  Slh.Stages.advance_count

namespace Slh.Public

@[step] theorem seed_total (pk : Array U8 32#usize) :
    basalt_slh.seed pk ⦃ _ => True ⦄ := by
  unfold basalt_slh.seed
  step*

variable [HashModel]

@[step] theorem begin_total (pk : Array U8 32#usize) (ctx msg head : Slice U8) :
    basalt_slh.begin pk ctx msg head ⦃ r =>
      match r with
      | none => True
      | some p => p.layers = 0#u8 ⦄ := by
  unfold basalt_slh.begin basalt_slh.HEAD_LEN
  step*

@[step] theorem verify_total (pk : Array U8 32#usize) (ctx msg : Slice U8)
    (sig : Array U8 7856#usize) :
    basalt_slh.verify pk ctx msg sig ⦃ _ => True ⦄ := by
  unfold basalt_slh.verify basalt_slh.HEAD_LEN
  step*

end Slh.Public

attribute [local step] Slh.Binding.total
namespace Slh.Public

@[step] theorem receipt_array_total (n : Usize) (bytes : Slice U8)
    (hl : bytes.length = n.val) :
    basalt_slh.receipt.array n bytes ⦃ _ => True ⦄ := by
  unfold basalt_slh.receipt.array
  step*

@[step] theorem receipt_write_total (state : Slice U8) (key binding : Array U8 32#usize)
    (p : basalt_slh.Progress) (hl : state.length = 93) (hp : p.layers.val ≤ 7) :
    basalt_slh.receipt.write state key binding p ⦃ out =>
      out.length = 93 ∧ out.val[0]!.val = p.layers.val + 1 ⦄ := by
  unfold basalt_slh.receipt.write
  step*
  simp_all [Array.to_slice]
  simp_lists
  exact i_post

variable [HashModel]

@[step] theorem start_total (state : Slice U8) (key : Array U8 32#usize)
    (ctx msg head : Slice U8) :
    basalt_slh.receipt.start state key ctx msg head ⦃ r =>
      match r.1 with
      | .Err _ => r.2 = state
      | .Ok _ => r.2.length = 93 ∧ 1 ≤ r.2.val[0]!.val ∧ r.2.val[0]!.val ≤ 8 ⦄ := by
  unfold basalt_slh.receipt.start basalt_slh.receipt.RECEIPT_LEN
    core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  step*
  split <;> simp_all only [bind_ok] <;> step*
  split <;> simp_all only [bind_ok] <;> step*
  scalar_tac

@[step] theorem step_total (state layers : Slice U8) :
    basalt_slh.receipt.step state layers ⦃ r =>
      match r.1 with
      | .Err _ => r.2 = state
      | .Ok _ => r.2.length = 93 ∧ 1 ≤ r.2.val[0]!.val ∧ r.2.val[0]!.val ≤ 8 ⦄ := by
  unfold basalt_slh.receipt.step basalt_slh.receipt.RECEIPT_LEN basalt_slh.receipt.VERIFIED basalt_slh.LAYERS
    core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  step*
  split <;> simp_all only [bind_ok] <;> step*

end Slh.Public
