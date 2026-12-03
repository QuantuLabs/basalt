import BasaltCore

/-! Arithmetic and byte decoding in `core/src/lib.rs`. -/

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP basalt_core

namespace Basalt

/-- For Rust `held` and the other extracted functions, a total Aeneas postcondition supplies a
returned value. Callers are outside this result. -/
theorem returns_of_spec {m : Result α} {P : α → Prop} (h : spec m P) :
    ∃ value, m = ok value ∧ P value := by
  cases m <;> simp_all

/-- Every extracted Rust function, including `refund`, has a unique returned value
for fixed inputs. This says nothing about changes to inputs by an external caller. -/
theorem returned_value_unique {m : Result α} {x y : α} (first : m = ok x) (second : m = ok y) :
    x = y := by simpa only [Result.ok.injEq] using first.symm.trans second

/-- Rust `held` accepts exactly nondecreasing balances. The CPI is outside the core. -/
theorem held_ok_iff (before after : U64) :
    held before after = ok (.Ok ()) ↔ before.val ≤ after.val := by
  simp [held]

/-- Rust `held` returns the Funds refusal on a decrease and a value on every input. The program
supplies both balances. -/
theorem held_result (before after : U64) :
    held before after = ok (if after.val < before.val then .Err .Funds else .Ok ()) := by
  unfold held
  split <;> simp_all

/-- Rust `refund` credits the full mathematical sum or reports overflow. The transfer is external. -/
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

/-- Rust `refund` cannot wrap a successful sum. The buffer ownership check is external. -/
theorem refund_exact {s b t : U64} (h : refund s b = ok (.Ok t)) :
    t.val = s.val + b.val := by
  rcases refund_result s b with ⟨_, h', _⟩ | ⟨h', _⟩ <;> simp_all

/-- Rust `write_range` decides a nonempty half-open interval within the signature array.
No account identity or byte mutation is represented. -/
theorem write_range_result (offset : U16) (len : Usize) :
    if 0 < len.val ∧ offset.val + len.val ≤ 7856 then
      ∃ start finish, write_range offset len = ok (.Ok (start, finish)) ∧
        start.val = offset.val ∧ finish.val = offset.val + len.val
    else write_range offset len = ok (.Err .Range) := by
  have limit : SIGNATURE_LEN.val = 7856 := by simp [SIGNATURE_LEN]
  have zero : len = 0#usize ↔ len.val = 0 := by simp [UScalar.eq_equiv]
  unfold write_range
  simp only [lift, bind_ok]
  by_cases z : len = 0#usize
  · simp [z]
  by_cases large : SIGNATURE_LEN < len
  · have : 7856 < len.val := by change SIGNATURE_LEN.val < len.val at large; omega
    simp [z, large, show ¬ (0 < len.val ∧ offset.val + len.val ≤ 7856) by omega]
  have small : len.val ≤ SIGNATURE_LEN.val := by change ¬ SIGNATURE_LEN.val < len.val at large; omega
  obtain ⟨room, hsub, hroom, _⟩ := returns_of_spec (UScalar.sub_spec small)
  simp only [z, large, ite_false, hsub, bind_ok]
  have cast := U16.cast_Usize_val_eq offset
  have pos : 0 < len.val := Nat.pos_of_ne_zero (mt zero.mpr z)
  by_cases beyond : room < UScalar.cast .Usize offset
  · have bigger : room.val < (UScalar.cast .Usize offset).val := beyond
    have invalid : ¬ (0 < len.val ∧ offset.val + len.val ≤ 7856) := by omega
    simp only [invalid, ite_false]
    simp [beyond]
  · have fits : (UScalar.cast .Usize offset).val + len.val ≤ 7856 := by
      change ¬ room.val < (UScalar.cast .Usize offset).val at beyond
      omega
    have bound : (UScalar.cast .Usize offset).val + len.val ≤ UScalar.max .Usize := by
      scalar_tac
    obtain ⟨finish, hadd, hfinish⟩ := returns_of_spec (UScalar.add_spec bound)
    have valid : 0 < len.val ∧ offset.val + len.val ≤ 7856 := by omega
    simp only [valid, beyond, ite_false, hadd, bind_ok]
    exact ⟨_, finish, rfl, cast, by omega⟩

/-- Rust `write_range` succeeds exactly on this interval, including the last byte.
The enclosing account checks are external. -/
theorem write_range_ok_iff (offset : U16) (len start finish : Usize) :
    write_range offset len = ok (.Ok (start, finish)) ↔
      0 < len.val ∧ start.val = offset.val ∧ finish.val = start.val + len.val ∧
        finish.val ≤ 7856 := by
  have result := write_range_result offset len
  split at result
  · rename_i valid
    obtain ⟨a, b, hr, ha, hb⟩ := result
    rw [hr]
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      omega
    · intro h
      exact ⟨UScalar.eq_imp _ _ (by omega), UScalar.eq_imp _ _ (by omega)⟩
  · rename_i invalid
    simp [result]
    omega

/-- Rust `write_range` returns Range precisely on invalid inputs. Buffer ownership is checked
externally. -/
theorem write_range_err_iff (offset : U16) (len : Usize) :
    write_range offset len = ok (.Err .Range) ↔
      len.val = 0 ∨ 7856 < offset.val + len.val := by
  have result := write_range_result offset len
  split at result
  · obtain ⟨_, _, h, _, _⟩ := result
    simp [h]
    omega
  · simp [result]
    omega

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

/-- Rust `meta` returns the decoded fields or a Meta refusal for every byte and count.
Account privilege enforcement belongs to the runtime. -/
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

/-- Rust `meta` only returns an in-range index, bit 6 as writable and bit 7 as signer.
These flags describe the request before runtime privilege checks. -/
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

/-- Rust `meta_flags` puts writable in bit 0 and signer in bit 1. Hashing is external. -/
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

/-- Rust `write_range` includes the final byte and rejects both a past-end and an empty write.
These examples operate on offsets and lengths. -/
theorem write_range_witness :
    write_range 7855#u16 1#usize = ok (.Ok (7855#usize, 7856#usize)) ∧
    write_range 7856#u16 1#usize = ok (.Err .Range) ∧
    write_range 0#u16 0#usize = ok (.Err .Range) := by
  simp [write_range_ok_iff, write_range_err_iff]

/-- Rust `held` and `refund` exercise exact equality, a decrease, a credit and overflow.
Balances are scalar inputs from the caller. -/
theorem balances_witness :
    held 10#u64 10#u64 = ok (.Ok ()) ∧ held 10#u64 9#u64 = ok (.Err .Funds) ∧
    refund 5#u64 7#u64 = ok (.Ok 12#u64) ∧
    refund 18446744073709551615#u64 1#u64 = ok (.Err .Overflow) := by
  refine ⟨(held_ok_iff ..).2 (by simp), by simp [held_result], ?_, ?_⟩
  · rcases refund_result 5#u64 7#u64 with ⟨v, h, hv⟩ | ⟨_, bad⟩
    · have eq : v = 12#u64 := UScalar.eq_imp _ _ (by simpa using hv)
      simpa [eq] using h
    · simp at bad
  · rcases refund_result 18446744073709551615#u64 1#u64 with ⟨v, _, hv⟩ | ⟨h, _⟩
    · have := v.hmax
      simp at hv
      scalar_tac
    · exact h

/-- Rust `meta` and `meta_flags` decode both flags at the last valid index.
The same byte is refused for a shorter account list. Actual accounts are supplied externally. -/
theorem meta_witness :
    «meta» 195#u8 4#usize = ok (.Ok ⟨3#usize, true, true⟩) ∧
    meta_flags ⟨3#usize, true, true⟩ = ok 3#u8 ∧
    «meta» 195#u8 3#usize = ok (.Err .Meta) := by
  simp [meta_result, meta_flags_result]
  refine ⟨UScalar.eq_imp _ _ ?_, by decide, by decide⟩
  simp [UScalar.val_and]

end Basalt
