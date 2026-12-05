/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Encoding

/-! # Signed wallet message layouts

Gives the exact byte concatenations of extracted withdrawal, plan, payment and execute-header
encodings, including domain scope and little-endian words.
-/

open Aeneas Aeneas.Std Result
namespace Basalt
/-- Concatenates the domain, program, vault and signing-key bytes of a wallet scope in that order.
-/
def scopeBytes (s : basalt_core.Scope) : List U8 :=
  s.domain.val ++ s.program.val ++ s.vault.val ++ s.key.val

/-- Encodes a 64-bit wallet word as eight little-endian bytes. -/
def leBytes (x : U64) : List U8 := x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)

set_option maxRecDepth 8192 in
/-- Rust `withdraw_message`: exact preimage bytes, before hashing. -/
@[step] theorem withdraw_message_bytes (s : basalt_core.Scope) (sponsor : Array U8 32#usize) (r : Array U8 32#usize)
    (a n e : U64) :
    basalt_core.withdraw_message s sponsor r a n e ⦃ out =>
      out.val = basalt_core.WITHDRAW_TAG.val ++ scopeBytes s ++ sponsor.val ++ r.val ++
        leBytes a ++ leBytes n ++ leBytes e ⦄ := by
  unfold basalt_core.withdraw_message
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]
set_option maxRecDepth 8192 in
/-- Rust `plan_message`: exact preimage bytes, before hashing. -/
@[step] theorem plan_message_bytes (s : basalt_core.Scope) (sponsor : Array U8 32#usize) (n e : U64) (h : Array U8 32#usize) :
    basalt_core.plan_message s sponsor n e h ⦃ out => out.val = basalt_core.PLAN_TAG.val ++ scopeBytes s ++ sponsor.val ++ leBytes n ++ leBytes e ++ h.val ⦄ := by
  unfold basalt_core.plan_message
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]

set_option maxRecDepth 8192 in
/-- Rust `pay_message`: exact preimage bytes, before hashing. -/
@[step] theorem pay_message_bytes (s : basalt_core.Scope) (r : Array U8 32#usize) (a n e : U64) (next : Array U8 32#usize) :
    basalt_core.pay_message s r a n e next ⦃ out => out.val = basalt_core.PAY_TAG.val ++ scopeBytes s ++ r.val ++ leBytes a ++ leBytes n ++ leBytes e ++ next.val ⦄ := by
  unfold basalt_core.pay_message
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]

set_option maxRecDepth 8192 in
/-- Rust `execute_header`: exact preimage bytes, before hashing. -/
@[step] theorem execute_header_bytes (s : basalt_core.Scope) (sponsor : Array U8 32#usize) (n e : U64) (t : Array U8 32#usize) (c : U8) :
    basalt_core.execute_header s sponsor n e t c ⦃ out => out.val = basalt_core.EXECUTE_TAG.val ++ scopeBytes s ++ sponsor.val ++ leBytes n ++ leBytes e ++ t.val ++ [c] ⦄ := by
  unfold basalt_core.execute_header
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]

end Basalt
