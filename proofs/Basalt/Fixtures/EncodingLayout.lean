import Basalt.EncodingLayout

/-! # EncodingLayout fixtures

Concrete examples of the extracted wallet core. -/

open Aeneas Aeneas.Std Result

namespace Basalt

/-- Concrete all-zero identity used only for encoding proof witnesses. -/
def encodingZero : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

def encodingScope : basalt_core.Scope := ⟨encodingZero, encodingZero, encodingZero, encodingZero⟩

/-- Rust `withdraw_message` — concrete success instantiates totality and exact layout. The shell
performs hashing. -/
theorem withdraw_message_bytes_witness : ∃ out : Std.Array U8 201#usize,
    basalt_core.withdraw_message encodingScope encodingZero 0#u64 0#u64 0#u64 = ok out ∧ out.val = basalt_core.WITHDRAW_TAG.val ++ scopeBytes encodingScope ++ encodingZero.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ leBytes 0#u64 := by
  obtain ⟨out, ho⟩ := withdraw_message_total encodingScope encodingZero 0#u64 0#u64 0#u64
  have hb := withdraw_message_bytes encodingScope encodingZero 0#u64 0#u64 0#u64
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- Rust `plan_message` — concrete success instantiates totality and exact layout. The shell
performs hashing. -/
theorem plan_message_bytes_witness : ∃ out : Std.Array U8 189#usize,
    basalt_core.plan_message encodingScope 0#u64 0#u64 encodingZero = ok out ∧ out.val = basalt_core.PLAN_TAG.val ++ scopeBytes encodingScope ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val := by
  obtain ⟨out, ho⟩ := plan_message_total encodingScope 0#u64 0#u64 encodingZero
  have hb := plan_message_bytes encodingScope 0#u64 0#u64 encodingZero
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- Rust `pay_message` — concrete success instantiates totality and exact layout. The shell
performs hashing. -/
theorem pay_message_bytes_witness : ∃ out : Std.Array U8 228#usize,
    basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok out ∧ out.val = basalt_core.PAY_TAG.val ++ scopeBytes encodingScope ++ encodingZero.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val := by
  obtain ⟨out, ho⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  have hb := pay_message_bytes encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- Rust `execute_header` — concrete success instantiates totality and exact layout. The shell
performs hashing. -/
theorem execute_header_bytes_witness : ∃ out : Std.Array U8 193#usize,
    basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok out ∧ out.val = basalt_core.EXECUTE_TAG.val ++ scopeBytes encodingScope ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val ++ [0#u8] := by
  obtain ⟨out, ho⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  have hb := execute_header_bytes encodingScope 0#u64 0#u64 encodingZero 0#u8
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

end Basalt
