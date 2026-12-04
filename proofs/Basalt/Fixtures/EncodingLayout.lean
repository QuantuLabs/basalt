/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EncodingLayout

/-! # Canonical message layout examples

Checks concrete withdrawal, plan, payment and execute-header byte layouts using a fixed zero
signing scope.
-/

open Aeneas Aeneas.Std Result

namespace Basalt

/-- Concrete all-zero identity used only for encoding proof witnesses. -/
def encodingZero : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

/-- Supplies the fixed signing scope used by the message-layout examples. -/
def encodingScope : basalt_core.Scope := ⟨encodingZero, encodingZero, encodingZero, encodingZero⟩

/-- The zero-field withdrawal fixture encodes 201 bytes in tag, scope, recipient, little-endian
amount, nonce, and expiry order. -/
theorem withdraw_message_bytes_witness : ∃ out : Std.Array U8 201#usize,
    basalt_core.withdraw_message encodingScope encodingZero 0#u64 0#u64 0#u64 = ok out ∧ out.val = basalt_core.WITHDRAW_TAG.val ++ scopeBytes encodingScope ++ encodingZero.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ leBytes 0#u64 := by
  obtain ⟨out, ho⟩ := withdraw_message_total encodingScope encodingZero 0#u64 0#u64 0#u64
  have hb := withdraw_message_bytes encodingScope encodingZero 0#u64 0#u64 0#u64
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- The zero-field plan fixture encodes 189 bytes in tag, scope, little-endian nonce and expiry, and
head order. -/
theorem plan_message_bytes_witness : ∃ out : Std.Array U8 189#usize,
    basalt_core.plan_message encodingScope 0#u64 0#u64 encodingZero = ok out ∧ out.val = basalt_core.PLAN_TAG.val ++ scopeBytes encodingScope ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val := by
  obtain ⟨out, ho⟩ := plan_message_total encodingScope 0#u64 0#u64 encodingZero
  have hb := plan_message_bytes encodingScope 0#u64 0#u64 encodingZero
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- The zero-field payment fixture encodes 228 bytes in tag, scope, recipient, little-endian amount,
nonce and expiry, and successor order. -/
theorem pay_message_bytes_witness : ∃ out : Std.Array U8 228#usize,
    basalt_core.pay_message encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero = ok out ∧ out.val = basalt_core.PAY_TAG.val ++ scopeBytes encodingScope ++ encodingZero.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val := by
  obtain ⟨out, ho⟩ := pay_message_total encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  have hb := pay_message_bytes encodingScope encodingZero 0#u64 0#u64 0#u64 encodingZero
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- The zero-field execution fixture encodes 193 bytes in tag, scope, little-endian nonce and
expiry, target, and count-byte order. -/
theorem execute_header_bytes_witness : ∃ out : Std.Array U8 193#usize,
    basalt_core.execute_header encodingScope 0#u64 0#u64 encodingZero 0#u8 = ok out ∧ out.val = basalt_core.EXECUTE_TAG.val ++ scopeBytes encodingScope ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val ++ [0#u8] := by
  obtain ⟨out, ho⟩ := execute_header_total encodingScope 0#u64 0#u64 encodingZero 0#u8
  have hb := execute_header_bytes encodingScope 0#u64 0#u64 encodingZero 0#u8
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

end Basalt
