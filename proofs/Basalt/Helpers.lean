/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import BasaltCore

/-! # Wallet arithmetic and metadata decoding

Specifies held and refunded lamports, metadata indices and flags, and normal returns for the
extracted arithmetic and byte-decoding helpers.
-/

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP basalt_core

namespace Basalt

/-- For Rust `held` and the other extracted functions, a total Aeneas postcondition supplies a
returned value. Callers are outside this result. -/
theorem returns_of_spec {m : Result α} {P : α → Prop} (h : spec m P) :
    ∃ value, m = ok value ∧ P value := by
  cases m <;> simp_all

/-- Held succeeds exactly when the final balance is at least the initial balance. -/
theorem held_ok_iff (before after : U64) :
    held before after = ok (.Ok ()) ↔ before.val ≤ after.val := by
  simp [held]

/-- Held returns Funds on a balance decrease and succeeds otherwise. -/
theorem held_result (before after : U64) :
    held before after = ok (if after.val < before.val then .Err .Funds else .Ok ()) := by
  unfold held
  split <;> simp_all

/-- Refund returns the exact natural-number sum when representable, or Overflow with a sum at least
two to the sixty-fourth power. -/
theorem refund_result (s b : U64) :
    (∃ total, refund s b = ok (.Ok total) ∧ total.val = s.val + b.val) ∨
    (refund s b = ok (.Err .Overflow) ∧ 2^64 ≤ s.val + b.val) := by
  have facts := U64.checked_add_bv_spec s b
  cases h : U64.checked_add s b with
  | none =>
    right
    refine ⟨by simp [refund, h, lift], ?_⟩
    rw [h] at facts
    simp only [U64.max_eq] at facts
    omega
  | some t =>
    left
    rw [h] at facts
    exact ⟨t, by simp [refund, h, lift], facts.2.1⟩

/-- A successful refund equals the natural-number sum of its two input balances. -/
theorem refund_exact {s b t : U64} (h : refund s b = ok (.Ok t)) :
    t.val = s.val + b.val := by
  rcases refund_result s b with ⟨_, h', _⟩ | ⟨h', _⟩ <;> simp_all

/-- The mask used by Rust `meta` isolates the selected bit. No account is accessed. -/
private theorem mask_zero (x i : Nat) :
    (x &&& 2^i) = 0 ↔ x.testBit i = false := by
  constructor
  · intro h
    simpa [Nat.testBit_two_pow] using congrArg (fun n : Nat => n.testBit i) h
  · intro h
    apply Nat.eq_iff_testBit_eq.mpr
    intro k
    by_cases hk : i = k
    · subst k
      simp [h]
    · simp [hk]

/-- Rust `meta` widens the low six index bits without loss. Account lookup is external. -/
private theorem meta_index (b : U8) :
    (UScalar.cast .Usize (b &&& 63#u8)).val = b.val % 64 := by
  rw [U8.cast_Usize_val_eq, UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 6

/-- Metadata decoding uses the low six bits as the account index and bits six and seven as writable
and signer flags, returning Meta when the index is out of range. -/
theorem meta_result (b : U8) (accounts : Usize) :
    «meta» b accounts = ok (if b.val % 64 < accounts.val then
      .Ok ⟨UScalar.cast .Usize (b &&& 63#u8), b.val.testBit 6, b.val.testBit 7⟩
      else .Err .Meta) := by
  have flag (i : Nat) (m : U8) (hm : m.val = 2^i) :
      ((b &&& m) != 0#u8) = b.val.testBit i := by
    cases hv : b.val.testBit i <;>
      simp [bne, UScalar.eq_equiv, UScalar.val_and, hm, mask_zero, hv]
  have w := flag 6 64#u8 (by decide)
  have s := flag 7 128#u8 (by decide)
  have low : (b.val &&& 63) = b.val % 64 := Nat.and_two_pow_sub_one_eq_mod b.val 6
  by_cases valid : b.val % 64 < accounts.val <;>
    simp [«meta», lift, Nat.le_of_not_gt, *]

/-- Successfully decoded metadata has an in-range low-six-bit index and writable and signer flags
equal to bits six and seven. -/
theorem meta_ok {b : U8} {accounts : Usize} {m : Meta}
    (h : «meta» b accounts = ok (.Ok m)) :
    m.index.val = b.val % 64 ∧ m.index.val < accounts.val ∧
    m.writable = b.val.testBit 6 ∧ m.signer = b.val.testBit 7 := by
  rw [meta_result] at h
  split at h
  · rename_i valid
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst m
    exact ⟨meta_index _, (meta_index _).symm ▸ valid, rfl, rfl⟩
  · simp at h

/-- Metadata flag encoding returns writable in bit zero and signer in bit one. -/
theorem meta_flags_result (m : Meta) :
    meta_flags m = ok (if m.signer then
      (if m.writable then 3#u8 else 2#u8) else (if m.writable then 1#u8 else 0#u8)) := by
  obtain ⟨shifted, hs, hv, _⟩ := returns_of_spec
    (U8.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 m.signer) (1#i32)
      (by scalar_tac) (by scalar_tac))
  simp only [meta_flags, lift, bind_ok, hs, Result.ok.injEq]
  apply UScalar.eq_imp
  rw [UScalar.val_or, hv]
  cases m.signer <;> cases m.writable <;> simp [IScalar.toNat] <;>
    simp [U8.size, U8.numBits]

end Basalt
