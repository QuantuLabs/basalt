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
