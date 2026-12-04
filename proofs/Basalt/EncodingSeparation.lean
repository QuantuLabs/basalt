/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EncodingLayout

/-! # Wallet action message separation

Proves pairwise separation of canonical action messages by their tags and excludes execute
messages with arbitrary suffixes from the fixed action encodings.
-/

open Aeneas Aeneas.Std Result
namespace Basalt
/-- Withdrawal-tagged and plan-tagged byte strings differ for every pair of suffixes. -/
theorem withdraw_plan_tag_separation (xs ys : List U8) :
    basalt_core.WITHDRAW_TAG.val ++ xs ≠ basalt_core.PLAN_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.WITHDRAW_TAG, basalt_core.PLAN_TAG] at he

/-- Withdrawal-tagged and payment-tagged byte strings differ for every pair of suffixes. -/
theorem withdraw_pay_tag_separation (xs ys : List U8) :
    basalt_core.WITHDRAW_TAG.val ++ xs ≠ basalt_core.PAY_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.WITHDRAW_TAG, basalt_core.PAY_TAG] at he

/-- Withdrawal-tagged and execution-tagged byte strings differ for every pair of suffixes. -/
theorem withdraw_execute_tag_separation (xs ys : List U8) :
    basalt_core.WITHDRAW_TAG.val ++ xs ≠ basalt_core.EXECUTE_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.WITHDRAW_TAG, basalt_core.EXECUTE_TAG] at he

/-- Plan-tagged and payment-tagged byte strings differ for every pair of suffixes. -/
theorem plan_pay_tag_separation (xs ys : List U8) :
    basalt_core.PLAN_TAG.val ++ xs ≠ basalt_core.PAY_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[8]?) h
  simp [basalt_core.PLAN_TAG, basalt_core.PAY_TAG] at he

/-- Plan-tagged and execution-tagged byte strings differ for every pair of suffixes. -/
theorem plan_execute_tag_separation (xs ys : List U8) :
    basalt_core.PLAN_TAG.val ++ xs ≠ basalt_core.EXECUTE_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.PLAN_TAG, basalt_core.EXECUTE_TAG] at he

/-- Payment-tagged and execution-tagged byte strings differ for every pair of suffixes. -/
theorem pay_execute_tag_separation (xs ys : List U8) :
    basalt_core.PAY_TAG.val ++ xs ≠ basalt_core.EXECUTE_TAG.val ++ ys := by
  intro h
  have he := congrArg (fun l : List U8 => l[7]?) h
  simp [basalt_core.PAY_TAG, basalt_core.EXECUTE_TAG] at he

/-- No suffix appended to a successfully encoded execution header equals a successfully encoded
withdrawal message, even across different scopes. -/
theorem execute_suffix_ne_withdraw_message (s t : basalt_core.Scope) (n e nn ee : U64)
    (target : Std.Array U8 32#usize) (count : U8) (r : Std.Array U8 32#usize) (a : U64)
    (header : Std.Array U8 193#usize) (out : Std.Array U8 201#usize) (suffix : List U8)
    (hx : basalt_core.execute_header s nn ee target count = ok header)
    (hy : basalt_core.withdraw_message t r a n e = ok out) : header.val ++ suffix ≠ out.val := by
  have bx := execute_header_bytes s nn ee target count
  have byy := withdraw_message_bytes t r a n e
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  rw [bx, byy]
  simp only [List.append_assoc]
  exact Ne.symm (withdraw_execute_tag_separation _ _)

/-- No suffix appended to a successfully encoded execution header equals a successfully encoded plan
message, even across different scopes. -/
theorem execute_suffix_ne_plan_message (s t : basalt_core.Scope) (n e nn ee : U64)
    (target : Std.Array U8 32#usize) (count : U8) (head : Std.Array U8 32#usize)
    (header : Std.Array U8 193#usize) (out : Std.Array U8 189#usize) (suffix : List U8)
    (hx : basalt_core.execute_header s nn ee target count = ok header)
    (hy : basalt_core.plan_message t n e head = ok out) : header.val ++ suffix ≠ out.val := by
  have bx := execute_header_bytes s nn ee target count
  have byy := plan_message_bytes t n e head
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  rw [bx, byy]
  simp only [List.append_assoc]
  exact Ne.symm (plan_execute_tag_separation _ _)

/-- No suffix appended to a successfully encoded execution header equals a successfully encoded
payment message, even across different scopes. -/
theorem execute_suffix_ne_pay_message (s t : basalt_core.Scope) (n e nn ee : U64)
    (target : Std.Array U8 32#usize) (count : U8) (r next : Std.Array U8 32#usize) (a : U64)
    (header : Std.Array U8 193#usize) (out : Std.Array U8 228#usize) (suffix : List U8)
    (hx : basalt_core.execute_header s nn ee target count = ok header)
    (hy : basalt_core.pay_message t r a n e next = ok out) : header.val ++ suffix ≠ out.val := by
  have bx := execute_header_bytes s nn ee target count
  have byy := pay_message_bytes t r a n e next
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  rw [bx, byy]
  simp only [List.append_assoc]
  exact Ne.symm (pay_execute_tag_separation _ _)

/-- Byte arrays of lengths 201, 189, and 228 are pairwise unequal. -/
theorem fixed_messages_distinct (w : Std.Array U8 201#usize) (p : Std.Array U8 189#usize)
    (link : Std.Array U8 228#usize) :
    w.val ≠ p.val ∧ w.val ≠ link.val ∧ p.val ≠ link.val := by
  refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> have lengths := congrArg List.length eq <;> simp at lengths

end Basalt
