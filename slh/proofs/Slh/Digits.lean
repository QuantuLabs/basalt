import BasaltSlh.Funs
import Slh.Spec

open Aeneas Aeneas.Std Result
namespace Slh.Digits

 theorem nibbles_spec (byte : U8) :
    basalt_slh.nibbles byte ⦃ r =>
      r.1.val = byte.val / 16 ∧ r.2.val = byte.val % 16 ⦄ := by
  unfold basalt_slh.nibbles
  step
  step
  simp_all [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod byte.val 4

 theorem next_layer_spec (tree : U64) :
    basalt_slh.next_layer tree ⦃ r =>
      r.1.val = tree.val / 512 ∧ r.2.val = tree.val % 512 ⦄ := by
  unfold basalt_slh.next_layer
  step
  step
  step
  simp_all [Nat.shiftRight_eq_div_pow, UScalar.cast_val_eq]
  omega
theorem digest_indices_total (digest : Array U8 32#usize) :
    basalt_slh.digest_indices digest ⦃ r => r.1.val < 2^54 ∧ r.2.val < 512 ⦄ := by
  unfold basalt_slh.digest_indices
  step*
  simp_all [UScalar.cast_val_eq, Nat.shiftLeft_eq, show U64.size = 2^64 by simp [U64.size, U64.numBits]]
  omega

theorem fors_digit_total (digest : Array U8 32#usize) (i : Usize)
    (hi : i.val < 14) : basalt_slh.fors_digit digest i ⦃ r => r.val < 4096 ⦄ := by
  unfold basalt_slh.fors_digit
  step*
  all_goals
    simp_all only [UScalar.val_or, UScalar.val_and, U8.cast_U32_val_eq,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    apply Nat.or_lt_two_pow (n := 12)
    all_goals
      try simp only [show (15#u32).val = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at *
      scalar_tac
theorem nibbles_base2b (byte : U8) :
    basalt_slh.nibbles byte ⦃ r =>
      [r.1.val, r.2.val] = Slh.Spec.base2b (Slh.bytes [byte]) 4 2 ⦄ := by
  unfold basalt_slh.nibbles
  step
  step
  simp_all [Slh.Spec.base2b, Slh.Spec.toInt, Slh.Sha256.integer,
    Slh.bytes, Nat.shiftRight_eq_div_pow]
  norm_num [List.range_succ]
  rw [show byte.val &&& 15 = byte.val % 16 from Nat.and_two_pow_sub_one_eq_mod byte.val 4]
  have hb : byte.val < 256 := byte.hmax
  omega
theorem fors_digit_formula (digest : Array U8 32#usize) (i : Usize)
    (hi : i.val < 14) : basalt_slh.fors_digit digest i ⦃ r =>
      r.val = if i.val % 2 = 0 then
        (digest.val[i.val / 2 * 3]'(by scalar_tac)).val * 16 |||
          (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val / 16
      else
        (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val % 16 * 256 |||
          (digest.val[i.val / 2 * 3 + 2]'(by scalar_tac)).val ⦄ := by
  unfold basalt_slh.fors_digit
  step*
end Slh.Digits
