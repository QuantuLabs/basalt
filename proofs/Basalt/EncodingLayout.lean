import Basalt.Encoding
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result
namespace Basalt
def scopeBytes (s : basalt_core.Scope) : List U8 :=
  s.domain.val ++ s.program.val ++ s.vault.val ++ s.key.val

def leBytes (x : U64) : List U8 := x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)

/-- Rust `withdraw_message`: exact preimage bytes, before hashing. -/
@[step] theorem withdraw_message_bytes (s : basalt_core.Scope) (r : Array U8 32#usize)
    (a n e : U64) :
    basalt_core.withdraw_message s r a n e ⦃ out =>
      out.val = basalt_core.WITHDRAW_TAG.val ++ scopeBytes s ++ r.val ++
        leBytes a ++ leBytes n ++ leBytes e ⦄ := by
  unfold basalt_core.withdraw_message
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]
/-- Rust `plan_message`: exact preimage bytes, before hashing. -/
@[step] theorem plan_message_bytes (s : basalt_core.Scope) (n e : U64) (h : Array U8 32#usize) :
    basalt_core.plan_message s n e h ⦃ out => out.val = basalt_core.PLAN_TAG.val ++ scopeBytes s ++ leBytes n ++ leBytes e ++ h.val ⦄ := by
  unfold basalt_core.plan_message
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]

/-- Rust `pay_message`: exact preimage bytes, before hashing. -/
@[step] theorem pay_message_bytes (s : basalt_core.Scope) (r : Array U8 32#usize) (a n e : U64) (next : Array U8 32#usize) :
    basalt_core.pay_message s r a n e next ⦃ out => out.val = basalt_core.PAY_TAG.val ++ scopeBytes s ++ r.val ++ leBytes a ++ leBytes n ++ leBytes e ++ next.val ⦄ := by
  unfold basalt_core.pay_message
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]

/-- Rust `execute_header`: exact preimage bytes, before hashing. -/
@[step] theorem execute_header_bytes (s : basalt_core.Scope) (n e : U64) (t : Array U8 32#usize) (c : U8) :
    basalt_core.execute_header s n e t c ⦃ out => out.val = basalt_core.EXECUTE_TAG.val ++ scopeBytes s ++ leBytes n ++ leBytes e ++ t.val ++ [c] ⦄ := by
  unfold basalt_core.execute_header
  repeat' step
  simp_all [scopeBytes, leBytes, Array.to_slice, Slice.length, Array.from_slice,
    List.setSlice!, List.take_append, List.drop_append, BitVec.toLEBytes_length,
    List.take_of_length_le, List.append_assoc]

end Basalt
