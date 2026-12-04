import Basalt.Helpers

/-! # Helpers fixtures

Concrete examples of the extracted wallet core. -/

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP basalt_core

namespace Basalt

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
