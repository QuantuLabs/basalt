/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EncodingSeparation
import Basalt.Fixtures.EncodingLayout

/-! # Action message separation examples

Instantiates canonical message separation on fixed action inputs, including execute suffixes and
pairwise distinct fixed messages.
-/

open Aeneas Aeneas.Std Result

namespace Basalt

/-- With zero scope and a distinct sponsor, the fixed execute header followed by eight zero bytes
differs from the withdrawal message. -/
theorem execute_suffix_ne_withdraw_message_witness :
    ∃ (header : Std.Array U8 225#usize) (out : Std.Array U8 233#usize),
      basalt_core.execute_header encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.withdraw_message encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64 = ok out ∧
      header.val ++ List.replicate 8 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := withdraw_message_total encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64
  exact ⟨header, out, hh, ho, execute_suffix_ne_withdraw_message
    encodingScope encodingScope encodingSponsor encodingSponsor 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero 0#u64 header out _ hh ho⟩

/-- With zero scope and a distinct sponsor, the fixed execute header with an empty suffix differs
from the plan message. -/
theorem execute_suffix_ne_plan_message_witness :
    ∃ (header : Std.Array U8 225#usize) (out : Std.Array U8 221#usize),
      basalt_core.execute_header encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.plan_message encodingScope encodingSponsor 0#u64 0#u64 encodingZero = ok out ∧
      header.val ++ List.replicate 0 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := plan_message_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero
  exact ⟨header, out, hh, ho, execute_suffix_ne_plan_message
    encodingScope encodingScope encodingSponsor encodingSponsor 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero header out _ hh ho⟩

/-- With zero scope and a distinct execute sponsor, the 225-byte header followed by three zero bytes
differs from the 228-byte payment. -/
theorem execute_suffix_ne_pay_message_witness :
    ∃ (header : Std.Array U8 225#usize) (out : Std.Array U8 228#usize),
      basalt_core.execute_header encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8 = ok header ∧
      basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok out ∧
      header.val ++ List.replicate 3 0#u8 ≠ out.val := by
  obtain ⟨header, hh⟩ := execute_header_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8
  obtain ⟨out, ho⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  exact ⟨header, out, hh, ho, execute_suffix_ne_pay_message
    encodingScope encodingScope encodingSponsor 0#u64 0#u64 0#u64 0#u64 encodingZero 0#u8
    encodingZero encodingZero 0#u64 header out _ hh ho⟩

/-- With zero scope and a distinct sponsor for the signed requests, the fixed withdrawal, plan and
payment encodings succeed and are pairwise unequal. -/
theorem fixed_messages_distinct_witness :
    ∃ w p link,
      basalt_core.withdraw_message encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64 = ok w ∧
      basalt_core.plan_message encodingScope encodingSponsor 0#u64 0#u64 encodingZero = ok p ∧
      basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok link ∧
      w.val ≠ p.val ∧ w.val ≠ link.val ∧ p.val ≠ link.val := by
  obtain ⟨w, hw⟩ := withdraw_message_total encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64
  obtain ⟨p, hp⟩ := plan_message_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero
  obtain ⟨link, hl⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  exact ⟨w, p, link, hw, hp, hl, fixed_messages_distinct w p link⟩

end Basalt
