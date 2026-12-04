import Basalt.EncodingSeparation
import Basalt.Fixtures.EncodingLayout

open Aeneas Aeneas.Std Result

namespace Basalt

/-- Rust `execute_header` with 8 suffix bytes differs from this `withdraw_message`. The comparison
precedes hashing. -/
theorem execute_suffix_ne_withdraw_message_witness :
    ∃ (header : Std.Array U8 193#usize) (out : Std.Array U8 201#usize),
      basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.withdraw_message encodingScope encodingZero 0#u64 0#u64 0#u64 = ok out ∧
      header.val ++ List.replicate 8 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := withdraw_message_total encodingScope encodingZero 0#u64 0#u64 0#u64
  exact ⟨header, out, hh, ho, execute_suffix_ne_withdraw_message
    encodingScope encodingScope 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero 0#u64 header out _ hh ho⟩

/-- Rust `execute_header` with 0 suffix bytes differs from this `plan_message`. The comparison
precedes hashing. -/
theorem execute_suffix_ne_plan_message_witness :
    ∃ (header : Std.Array U8 193#usize) (out : Std.Array U8 189#usize),
      basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.plan_message encodingScope 0#u64 0#u64 encodingZero = ok out ∧
      header.val ++ List.replicate 0 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := plan_message_total encodingScope 0#u64 0#u64 encodingZero
  exact ⟨header, out, hh, ho, execute_suffix_ne_plan_message
    encodingScope encodingScope 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero header out _ hh ho⟩

/-- Rust `execute_header` with 35 suffix bytes differs from this `pay_message`. The comparison
precedes hashing. -/
theorem execute_suffix_ne_pay_message_witness :
    ∃ (header : Std.Array U8 193#usize) (out : Std.Array U8 228#usize),
      basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok out ∧
      header.val ++ List.replicate 35 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  exact ⟨header, out, hh, ho, execute_suffix_ne_pay_message
    encodingScope encodingScope 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero encodingZero 0#u64 header out _ hh ho⟩

/-- Concrete Rust `withdraw_message`, `plan_message` and `pay_message` outputs
have different lengths on the same scope. The digest is computed externally. -/
theorem fixed_messages_distinct_witness :
    ∃ w p link,
      basalt_core.withdraw_message encodingScope encodingZero 0#u64 0#u64 0#u64 = ok w ∧
      basalt_core.plan_message encodingScope 0#u64 0#u64 encodingZero = ok p ∧
      basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok link ∧
      w.val ≠ p.val ∧ w.val ≠ link.val ∧ p.val ≠ link.val := by
  obtain ⟨w, hw⟩ := withdraw_message_total encodingScope encodingZero 0#u64 0#u64 0#u64
  obtain ⟨p, hp⟩ := plan_message_total encodingScope 0#u64 0#u64 encodingZero
  obtain ⟨link, hl⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  exact ⟨w, p, link, hw, hp, hl, fixed_messages_distinct w p link⟩

end Basalt
