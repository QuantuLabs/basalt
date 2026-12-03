import Slh.Digits
import Aeneas.Data.BitVec
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result
namespace Slh.Indices

theorem fromLEBytes_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat = b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  have hb := b.isLt
  have ht := (BitVec.fromLEBytes bs).isLt
  have hp : 2 ^ (8 * (b :: bs).length) = 256 * 2 ^ (8 * bs.length) := by
    simp [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
  simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hp]
  have hsmall : b.toNat < 256 * 2 ^ (8 * bs.length) := by
    have := Nat.two_pow_pos (8 * bs.length)
    omega
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (by omega :
    (BitVec.fromLEBytes bs).toNat < 256 * 2 ^ (8 * bs.length))]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega : (BitVec.fromLEBytes bs).toNat * 256 < 256 * 2 ^ (8 * bs.length))]
  rw [Nat.or_comm]
  symm
  simpa [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm] using
    (Nat.shiftLeft_add_eq_or_of_lt (i := 8) hb (BitVec.fromLEBytes bs).toNat)

theorem fromLEBytes_integer_reverse (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes bs).toNat =
      Slh.Spec.toInt (bs.reverse.map UInt8.ofBitVec) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [fromLEBytes_cons, ih]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Slh.Spec.toInt, Slh.Sha256.integer, List.foldl_append, List.foldl_cons,
      List.foldl_nil, UInt8.toNat_ofBitVec]
    omega

theorem fromBEBytes_integer (bs : List (BitVec 8)) :
    (BitVec.fromBEBytes bs).toNat = Slh.Spec.toInt (bs.map UInt8.ofBitVec) := by
  simp [BitVec.fromBEBytes, fromLEBytes_integer_reverse]

theorem slice_bytes (xs : List U8) (start count : Nat) (h : start + count ≤ xs.length) :
    Slh.Spec.slice (Slh.bytes xs) start count =
      Slh.bytes (List.ofFn fun i : Fin count => xs[start+i.val]'(by omega)) := by
  apply List.ext_getElem
  · simp [Slh.Spec.slice, Slh.bytes]; omega
  · intro i h₁ h₂
    simp [Slh.Spec.slice, Slh.bytes] at *

theorem digest_indices_exact (digest : Array U8 32#usize) :
    basalt_slh.digest_indices digest ⦃ r =>
      r.1.val = Slh.Spec.toInt (Slh.Spec.slice (Slh.bytes digest.val) 21 7) % 2^54 ∧
      r.2.val = Slh.Spec.toInt (Slh.Spec.slice (Slh.bytes digest.val) 28 2) % 512 ∧
      r.1.val < 2^54 ∧ r.2.val < 512 ⦄ := by
  have ht := slice_bytes digest.val 21 7 (by scalar_tac)
  have hl := slice_bytes digest.val 28 2 (by scalar_tac)
  norm_num [List.ofFn_succ] at ht hl
  unfold basalt_slh.digest_indices
  step*
  simp_all [UScalar.cast_val_eq, Nat.shiftLeft_eq]
  simp_all only [← UScalar.bv_toNat, BitVec.toNat_cast, fromBEBytes_integer]
  simp_all [Slh.bytes, Slh.Spec.toInt, Slh.Sha256.integer]
  omega
theorem fors_digit_additive (digest : Array U8 32#usize) (i : Usize)
    (hi : i.val < 14) : basalt_slh.fors_digit digest i ⦃ r =>
      r.val = if i.val % 2 = 0 then
        (digest.val[i.val / 2 * 3]'(by scalar_tac)).val * 16 +
          (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val / 16
      else
        (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val % 16 * 256 +
          (digest.val[i.val / 2 * 3 + 2]'(by scalar_tac)).val ⦄ := by
  apply WP.spec_mono (Slh.Digits.fors_digit_formula digest i hi)
  intro r hr
  rw [hr]
  split
  · have hb : (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val < 256 :=
      (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).hmax
    symm
    simpa [Nat.shiftLeft_eq] using
      (Nat.shiftLeft_add_eq_or_of_lt (i := 4) (by omega :
        (digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val / 16 < 2^4)
        (digest.val[i.val / 2 * 3]'(by scalar_tac)).val)
  · symm
    simpa [Nat.shiftLeft_eq] using
      (Nat.shiftLeft_add_eq_or_of_lt (i := 8)
        (digest.val[i.val / 2 * 3 + 2]'(by scalar_tac)).hmax
        ((digest.val[i.val / 2 * 3 + 1]'(by scalar_tac)).val % 16))
theorem fors_digit_quotient (digest : Array U8 32#usize) (i : Usize)
    (hi : i.val < 14) : basalt_slh.fors_digit digest i ⦃ r =>
      r.val = Slh.Spec.toInt ((Slh.bytes digest.val).take 21) /
        2^(168-12*(i.val+1)) % 4096 ⦄ := by
  have ht := slice_bytes digest.val 0 21 (by scalar_tac)
  simp only [Slh.Spec.slice, List.drop_zero] at ht
  apply WP.spec_mono (fors_digit_additive digest i hi)
  intro r hr
  rw [ht]
  have hb0 : (digest.val[0]'(by scalar_tac)).val < 256 :=
    (digest.val[0]'(by scalar_tac)).hmax
  have hb1 : (digest.val[1]'(by scalar_tac)).val < 256 :=
    (digest.val[1]'(by scalar_tac)).hmax
  have hb2 : (digest.val[2]'(by scalar_tac)).val < 256 :=
    (digest.val[2]'(by scalar_tac)).hmax
  have hb3 : (digest.val[3]'(by scalar_tac)).val < 256 :=
    (digest.val[3]'(by scalar_tac)).hmax
  have hb4 : (digest.val[4]'(by scalar_tac)).val < 256 :=
    (digest.val[4]'(by scalar_tac)).hmax
  have hb5 : (digest.val[5]'(by scalar_tac)).val < 256 :=
    (digest.val[5]'(by scalar_tac)).hmax
  have hb6 : (digest.val[6]'(by scalar_tac)).val < 256 :=
    (digest.val[6]'(by scalar_tac)).hmax
  have hb7 : (digest.val[7]'(by scalar_tac)).val < 256 :=
    (digest.val[7]'(by scalar_tac)).hmax
  have hb8 : (digest.val[8]'(by scalar_tac)).val < 256 :=
    (digest.val[8]'(by scalar_tac)).hmax
  have hb9 : (digest.val[9]'(by scalar_tac)).val < 256 :=
    (digest.val[9]'(by scalar_tac)).hmax
  have hb10 : (digest.val[10]'(by scalar_tac)).val < 256 :=
    (digest.val[10]'(by scalar_tac)).hmax
  have hb11 : (digest.val[11]'(by scalar_tac)).val < 256 :=
    (digest.val[11]'(by scalar_tac)).hmax
  have hb12 : (digest.val[12]'(by scalar_tac)).val < 256 :=
    (digest.val[12]'(by scalar_tac)).hmax
  have hb13 : (digest.val[13]'(by scalar_tac)).val < 256 :=
    (digest.val[13]'(by scalar_tac)).hmax
  have hb14 : (digest.val[14]'(by scalar_tac)).val < 256 :=
    (digest.val[14]'(by scalar_tac)).hmax
  have hb15 : (digest.val[15]'(by scalar_tac)).val < 256 :=
    (digest.val[15]'(by scalar_tac)).hmax
  have hb16 : (digest.val[16]'(by scalar_tac)).val < 256 :=
    (digest.val[16]'(by scalar_tac)).hmax
  have hb17 : (digest.val[17]'(by scalar_tac)).val < 256 :=
    (digest.val[17]'(by scalar_tac)).hmax
  have hb18 : (digest.val[18]'(by scalar_tac)).val < 256 :=
    (digest.val[18]'(by scalar_tac)).hmax
  have hb19 : (digest.val[19]'(by scalar_tac)).val < 256 :=
    (digest.val[19]'(by scalar_tac)).hmax
  have hb20 : (digest.val[20]'(by scalar_tac)).val < 256 :=
    (digest.val[20]'(by scalar_tac)).hmax
  have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals
    norm_num [hc, Slh.bytes, List.ofFn_succ, Slh.Spec.toInt, Slh.Sha256.integer] at hr ⊢
    omega
theorem fors_digit_base2b (digest : Array U8 32#usize) (i : Usize)
    (hi : i.val < 14) : basalt_slh.fors_digit digest i ⦃ r =>
      r.val = (Slh.Spec.base2b ((Slh.bytes digest.val).take 21) 12 14)[i.val]'(by
        simp [Slh.Spec.base2b]; exact hi) ⦄ := by
  have hd : digest.val.length = 32 := by scalar_tac
  have hl : ((Slh.bytes digest.val).take 21).length = 21 := by simp [Slh.bytes, hd]
  apply WP.spec_mono (fors_digit_quotient digest i hi)
  intro r hr
  simpa [Slh.Spec.base2b, hl] using hr
theorem fors_digits_base2b (digest : Array U8 32#usize) (indices : List Usize)
    (hlen : indices.length = 14)
    (hindices : ∀ j (hj : j < indices.length), (indices[j]'hj).val = j) :
    List.mapM_with_length (basalt_slh.fors_digit digest) indices ⦃ r =>
      r.val.map (fun d : U32 => d.val) =
        Slh.Spec.base2b ((Slh.bytes digest.val).take 21) 12 14 ⦄ := by
  have hd : digest.val.length = 32 := by scalar_tac
  have hl : ((Slh.bytes digest.val).take 21).length = 21 := by simp [Slh.bytes, hd]
  apply WP.spec_mono (List.mapM_with_length_spec
    (f := basalt_slh.fors_digit digest) (l := indices)
    (post := fun j (d : U32) => d.val = Slh.Spec.toInt ((Slh.bytes digest.val).take 21) /
      2^(168-12*(j+1)) % 4096) (by
        intro j hj
        have he := hindices j hj
        apply WP.spec_mono (fors_digit_quotient digest (indices[j]'hj) (by omega))
        intro d hd
        simpa only [he] using hd))
  intro r hr
  apply List.ext_getElem
  · simp [Slh.Spec.base2b, r.property, hlen]
  · intro j hj hk
    have hh := hr j (by simpa using hj)
    simpa [Slh.Spec.base2b, hl] using hh
end Slh.Indices
