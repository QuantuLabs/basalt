/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EncodingLayout

/-! # Signed message injectivity

Proves that each canonical wallet message encoding uniquely determines its scope and action
fields, using little-endian word and fixed-array injectivity.
-/

open Aeneas Aeneas.Std Result
namespace Basalt
/-- Rust u64 little-endian bytes determine the integer; no hash assumption. -/
theorem leBytes_injective {x y : U64} (h : leBytes x = leBytes y) : x = y := by
  have hb := congrArg (List.map UScalar.bv) h
  simp [leBytes, List.map_map] at hb
  have hf := congrArg (fun l => (BitVec.fromLEBytes l).toNat) hb
  simp only [BitVec.fromLEBytes_toLEBytes (by decide : 64 % 8 = 0)] at hf
  have he : x.bv = y.bv := BitVec.eq_of_toNat_eq hf
  cases x
  cases y
  cases he
  rfl

/-- The fixed-size arrays used by Rust `put_scope` are determined by their bytes.
Account identity is supplied externally. -/
theorem array_val_injective {n : Usize} {x y : Std.Array U8 n} (h : x.val = y.val) : x = y := by
  exact Std.Array.ext x y h

/-- Rust `put_scope` — all four fixed-width fields are recoverable from bytes. Digest equality is
outside this result. -/
theorem scopeBytes_injective {s t : basalt_core.Scope} (h : scopeBytes s = scopeBytes t) : s = t := by
  simp only [scopeBytes, List.append_assoc] at h
  have h1 := List.append_inj h (by simp)
  have h2 := List.append_inj h1.2 (by simp)
  have h3 := List.append_inj h2.2 (by simp)
  have hd := array_val_injective h1.1
  have hp := array_val_injective h2.1
  have hv := array_val_injective h3.1
  have hk := array_val_injective h3.2
  cases s
  cases t
  simp_all
/-- Rust `withdraw_message`: equal successful preimages bind every field; before hashing. -/
theorem withdraw_message_injective (s s2 : basalt_core.Scope)
    (sponsor sponsor2 : Std.Array U8 32#usize) (r r2 : Std.Array U8 32#usize) (a a2 n n2 e e2 : U64)
    (out : Std.Array U8 233#usize)
    (hx : basalt_core.withdraw_message s sponsor r a n e = ok out)
    (hy : basalt_core.withdraw_message s2 sponsor2 r2 a2 n2 e2 = ok out) :
    s = s2 ∧ sponsor = sponsor2 ∧ r = r2 ∧ a = a2 ∧ n = n2 ∧ e = e2 := by
  have bx := withdraw_message_bytes s sponsor r a n e
  have byy := withdraw_message_bytes s2 sponsor2 r2 a2 n2 e2
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  have h := bx.symm.trans byy
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  have h0 := List.append_inj h (by simp [scopeBytes])
  have sponsors := List.append_inj h0.2 (by simp)
  have h1 := List.append_inj sponsors.2 (by simp)
  have h2 := List.append_inj h1.2 (by simp [leBytes])
  have h3 := List.append_inj h2.2 (by simp [leBytes])
  exact ⟨scopeBytes_injective h0.1, array_val_injective sponsors.1, array_val_injective h1.1, leBytes_injective h2.1, leBytes_injective h3.1, leBytes_injective h3.2⟩

/-- Rust `pay_message`: equal successful preimages bind every field; before hashing. -/
theorem pay_message_injective (s s2 : basalt_core.Scope) (r r2 : Std.Array U8 32#usize) (a a2 n n2 e e2 : U64) (next next2 : Std.Array U8 32#usize)
    (out : Std.Array U8 228#usize)
    (hx : basalt_core.pay_message s r a n e next = ok out)
    (hy : basalt_core.pay_message s2 r2 a2 n2 e2 next2 = ok out) :
    s = s2 ∧ r = r2 ∧ a = a2 ∧ n = n2 ∧ e = e2 ∧ next = next2 := by
  have bx := pay_message_bytes s r a n e next
  have byy := pay_message_bytes s2 r2 a2 n2 e2 next2
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  have h := bx.symm.trans byy
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  have h0 := List.append_inj h (by simp [scopeBytes])
  have h1 := List.append_inj h0.2 (by simp)
  have h2 := List.append_inj h1.2 (by simp [leBytes])
  have h3 := List.append_inj h2.2 (by simp [leBytes])
  have h4 := List.append_inj h3.2 (by simp [leBytes])
  exact ⟨scopeBytes_injective h0.1, array_val_injective h1.1, leBytes_injective h2.1, leBytes_injective h3.1, leBytes_injective h4.1, array_val_injective h4.2⟩

/-- Rust `plan_message`: equal successful preimages bind every field; before hashing. -/
theorem plan_message_injective (s s2 : basalt_core.Scope)
    (sponsor sponsor2 : Std.Array U8 32#usize) (n n2 e e2 : U64) (head head2 : Std.Array U8 32#usize)
    (out : Std.Array U8 221#usize)
    (hx : basalt_core.plan_message s sponsor n e head = ok out)
    (hy : basalt_core.plan_message s2 sponsor2 n2 e2 head2 = ok out) :
    s = s2 ∧ sponsor = sponsor2 ∧ n = n2 ∧ e = e2 ∧ head = head2 := by
  have bx := plan_message_bytes s sponsor n e head
  have byy := plan_message_bytes s2 sponsor2 n2 e2 head2
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  have h := bx.symm.trans byy
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  have h0 := List.append_inj h (by simp [scopeBytes])
  have sponsors := List.append_inj h0.2 (by simp)
  have h1 := List.append_inj sponsors.2 (by simp [leBytes])
  have h2 := List.append_inj h1.2 (by simp [leBytes])
  exact ⟨scopeBytes_injective h0.1, array_val_injective sponsors.1, leBytes_injective h1.1, leBytes_injective h2.1, array_val_injective h2.2⟩

/-- Rust `execute_header`: equal successful preimages bind every field; before hashing. -/
theorem execute_header_injective (s s2 : basalt_core.Scope)
    (sponsor sponsor2 : Std.Array U8 32#usize) (n n2 e e2 : U64) (target target2 : Std.Array U8 32#usize) (count count2 : U8)
    (out : Std.Array U8 225#usize)
    (hx : basalt_core.execute_header s sponsor n e target count = ok out)
    (hy : basalt_core.execute_header s2 sponsor2 n2 e2 target2 count2 = ok out) :
    s = s2 ∧ sponsor = sponsor2 ∧ n = n2 ∧ e = e2 ∧ target = target2 ∧ count = count2 := by
  have bx := execute_header_bytes s sponsor n e target count
  have byy := execute_header_bytes s2 sponsor2 n2 e2 target2 count2
  simp only [hx, WP.spec_ok] at bx
  simp only [hy, WP.spec_ok] at byy
  have h := bx.symm.trans byy
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  have h0 := List.append_inj h (by simp [scopeBytes])
  have sponsors := List.append_inj h0.2 (by simp)
  have h1 := List.append_inj sponsors.2 (by simp [leBytes])
  have h2 := List.append_inj h1.2 (by simp [leBytes])
  have h3 := List.append_inj h2.2 (by simp)
  exact ⟨scopeBytes_injective h0.1, array_val_injective sponsors.1, leBytes_injective h1.1, leBytes_injective h2.1, array_val_injective h3.1, List.singleton_injective h3.2⟩

end Basalt
