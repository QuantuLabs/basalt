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

/-- The sponsor has different bytes from the scope and the recipient. -/
def encodingSponsor : Std.Array U8 32#usize := Std.Array.repeat 32#usize 9#u8

/-- Supplies the fixed signing scope used by the message-layout examples. -/
def encodingScope : basalt_core.Scope := ⟨encodingZero, encodingZero, encodingZero, encodingZero⟩

/-- With zero scope and a distinct sponsor, the fixed 233-byte withdrawal encodes tag, scope,
sponsor, recipient, and little-endian amount, nonce and expiry in order. -/
theorem withdraw_message_bytes_witness : ∃ out : Std.Array U8 233#usize,
    basalt_core.withdraw_message encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64 = ok out ∧ out.val = basalt_core.WITHDRAW_TAG.val ++ scopeBytes encodingScope ++ encodingSponsor.val ++ encodingZero.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ leBytes 0#u64 := by
  obtain ⟨out, ho⟩ := withdraw_message_total encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64
  have hb := withdraw_message_bytes encodingScope encodingSponsor encodingZero 0#u64 0#u64 0#u64
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- With zero scope and a distinct sponsor, the fixed 221-byte plan encodes tag, scope, sponsor,
little-endian nonce and expiry, and head in order. -/
theorem plan_message_bytes_witness : ∃ out : Std.Array U8 221#usize,
    basalt_core.plan_message encodingScope encodingSponsor 0#u64 0#u64 encodingZero = ok out ∧ out.val = basalt_core.PLAN_TAG.val ++ scopeBytes encodingScope ++ encodingSponsor.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val := by
  obtain ⟨out, ho⟩ := plan_message_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero
  have hb := plan_message_bytes encodingScope encodingSponsor 0#u64 0#u64 encodingZero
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

/-- With zero scope and a distinct sponsor, the fixed 225-byte execute header encodes tag, scope,
sponsor, little-endian nonce and expiry, target and count in order. -/
theorem execute_header_bytes_witness : ∃ out : Std.Array U8 225#usize,
    basalt_core.execute_header encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8 = ok out ∧ out.val = basalt_core.EXECUTE_TAG.val ++ scopeBytes encodingScope ++ encodingSponsor.val ++ leBytes 0#u64 ++ leBytes 0#u64 ++ encodingZero.val ++ [0#u8] := by
  obtain ⟨out, ho⟩ := execute_header_total encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8
  have hb := execute_header_bytes encodingScope encodingSponsor 0#u64 0#u64 encodingZero 0#u8
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

end Basalt
