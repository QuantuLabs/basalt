/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import BasaltCore

/-! # Signed wallet message encoders

Specifies the extracted scope writer under slice-length and arithmetic bounds, and proves
totality of the withdrawal, plan, payment and execute-header encoders.
-/

open Aeneas Aeneas.Std Result
namespace Basalt
/-- Rust `put` — bounded slice copies preserve the exact list update. The shell performs hashing. -/
@[step] theorem put_spec (out bytes : Slice U8) (offset : Usize)
    (bound : offset.val + bytes.length ≤ out.length)
    (fits : offset.val + bytes.length ≤ Usize.max) :
    basalt_core.put out offset bytes ⦃ p =>
      p.1.val = offset.val + bytes.length ∧
      p.2.val = out.val.setSlice! offset.val bytes.val ⦄ := by
  unfold basalt_core.put
  step
  step
  step
  all_goals simp_all [Slice.len, Slice.length, Slice.setSlice!]
/-- Rust `put_scope` — all four 32-byte identities occupy consecutive positions. The shell performs
hashing. -/
@[step] theorem put_scope_spec (out : Slice U8) (offset : Usize) (scope : basalt_core.Scope)
    (bound : offset.val + 128 ≤ out.length)
    (fits : offset.val + 128 ≤ Usize.max) :
    basalt_core.put_scope out offset scope ⦃ p =>
      p.1.val = offset.val + 128 ∧
      p.2.val = (((out.val.setSlice! offset.val scope.domain.val).setSlice!
        (offset.val + 32) scope.program.val).setSlice!
        (offset.val + 64) scope.vault.val).setSlice! (offset.val + 96) scope.key.val ⦄ := by
  unfold basalt_core.put_scope
  step
  step
  step
  step
  step
  step
  step
  step
  simp_all [Array.to_slice, Slice.length, Nat.add_assoc]
/-- Payment message encoding succeeds for every scope, recipient, amount, nonce, expiry, and
successor head. -/
theorem pay_message_total (scope : basalt_core.Scope) (recipient : Array U8 32#usize)
    (amount nonce expiry : U64) (next : Array U8 32#usize) :
    ∃ out, basalt_core.pay_message scope recipient amount nonce expiry next = ok out := by
  have h : basalt_core.pay_message scope recipient amount nonce expiry next ⦃ _ => True ⦄ := by
    unfold basalt_core.pay_message
    repeat' step
  cases he : basalt_core.pay_message scope recipient amount nonce expiry next <;> simp_all
/-- Withdrawal message encoding succeeds for every scope, sponsor, recipient, amount, nonce, and expiry. -/
theorem withdraw_message_total (scope : basalt_core.Scope) (sponsor : Array U8 32#usize) (recipient : Array U8 32#usize)
    (amount nonce expiry : U64) :
    ∃ out, basalt_core.withdraw_message scope sponsor recipient amount nonce expiry = ok out := by
  have h : basalt_core.withdraw_message scope sponsor recipient amount nonce expiry ⦃ _ => True ⦄ := by
    unfold basalt_core.withdraw_message
    repeat' step
  cases he : basalt_core.withdraw_message scope sponsor recipient amount nonce expiry <;> simp_all
/-- Plan message encoding succeeds for every scope, sponsor, nonce, expiry, and head. -/
theorem plan_message_total (scope : basalt_core.Scope) (sponsor : Array U8 32#usize) (nonce expiry : U64)
    (head : Array U8 32#usize) :
    ∃ out, basalt_core.plan_message scope sponsor nonce expiry head = ok out := by
  have h : basalt_core.plan_message scope sponsor nonce expiry head ⦃ _ => True ⦄ := by
    unfold basalt_core.plan_message
    repeat' step
  cases he : basalt_core.plan_message scope sponsor nonce expiry head <;> simp_all
/-- Execution header encoding succeeds for every scope, sponsor, nonce, expiry, target, and account count. -/
theorem execute_header_total (scope : basalt_core.Scope) (sponsor : Array U8 32#usize) (nonce expiry : U64)
    (target : Array U8 32#usize) (count : U8) :
    ∃ out, basalt_core.execute_header scope sponsor nonce expiry target count = ok out := by
  have h : basalt_core.execute_header scope sponsor nonce expiry target count ⦃ _ => True ⦄ := by
    unfold basalt_core.execute_header
    repeat' step
  cases he : basalt_core.execute_header scope sponsor nonce expiry target count <;> simp_all
end Basalt
