import BasaltSlh.Funs

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result
namespace Slh.Binding

theorem invalid_length [HashModel] (ctx msg : Slice U8)
    (invalid : 255 < ctx.length ∨ 256 < msg.length) :
    basalt_slh.receipt.binding ctx msg = .ok none := by
  unfold basalt_slh.receipt.binding
  rcases invalid with h | h
  · have hc : Slice.len ctx > 255#usize := by scalar_tac
    simp [hc]
  · have hm : Slice.len msg > 256#usize := by scalar_tac
    by_cases hc : Slice.len ctx > 255#usize <;> simp [hc, hm]

def buffer (ctx msg : Slice U8) : List U8 :=
  (((List.replicate 513 0#u8).set 1 (UScalar.cast .U8 ctx.len)).setSlice! 2 ctx.val).setSlice!
    (2 + ctx.length) msg.val

theorem valid_raw [h : HashModel] (ctx msg : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) :
    basalt_slh.receipt.binding ctx msg ⦃ r => ∃ a, r = some a ∧
      Slh.bytes a.val = (h.sha256 (Slh.bytes ((buffer ctx msg).take
        (2 + ctx.length + msg.length)))).toList ⦄ := by
  unfold basalt_slh.receipt.binding
  have hcc : ¬ ctx.len > 255#usize := by scalar_tac
  have hmm : ¬ msg.len > 256#usize := by scalar_tac
  simp only [hcc, hmm, ite_false]
  repeat' step
  all_goals simp_all [Slice.len, Slice.length, Array.to_slice, Array.repeat,
    buffer, List.slice, basalt_slh.hash.sha256, Slh.bytes, Array.from_val, List.map_map]
  change List.map (fun b : UInt8 => b) _ = _
  simp

theorem take_setSlice_exact {α : Type} (s t : List α) (i : Nat)
    (fit : i + t.length ≤ s.length) :
    (s.setSlice! i t).take (i + t.length) = s.take i ++ t := by
  have hi : i ≤ s.length := by omega
  have ht : t.length ≤ s.length - i := by omega
  simp only [List.setSlice!, Nat.min_eq_left ht, List.take_length]
  apply List.take_left'
  simp only [List.length_append, List.length_take, Nat.min_eq_left hi]

def frame (ctx msg : Slice U8) : List U8 :=
  0#u8 :: UScalar.cast .U8 ctx.len :: (ctx.val ++ msg.val)

theorem buffer_frame (ctx msg : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) :
    (buffer ctx msg).take (2 + ctx.length + msg.length) = frame ctx msg := by
  unfold buffer
  rw [take_setSlice_exact _ msg.val (2 + ctx.length) (by
    simp only [List.length_setSlice!, List.length_set, List.length_replicate]
    change 2 + ctx.length + msg.length ≤ 513
    omega)]
  rw [take_setSlice_exact _ ctx.val 2 (by
    simp only [List.length_set, List.length_replicate]
    change 2 + ctx.length ≤ 513
    omega)]
  rfl

theorem frame_injective (c d m n : Slice U8)
    (hc : c.length ≤ 255) (hd : d.length ≤ 255)
    (eq : frame c m = frame d n) : c.val = d.val ∧ m.val = n.val := by
  have he := (List.cons.inj (List.cons.inj eq).2)
  have hv := congrArg UScalar.val he.1
  have hc' : c.len.val < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  have hd' : d.len.val < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U8 c.len hc',
      UScalar.cast_val_mod_pow_of_inBounds_eq .U8 d.len hd'] at hv
  apply List.append_inj he.2
  simpa [Slice.len, Slice.length] using hv

theorem bytes_injective {xs ys : List U8} (h : Slh.bytes xs = Slh.bytes ys) : xs = ys := by
  have restore (zs : List U8) :
      (Slh.bytes zs).map (fun b => (⟨b.toBitVec⟩ : U8)) = zs := by
    simp only [Slh.bytes, List.map_map]
    change List.map (fun b => b) zs = zs
    simp
  have he := congrArg (List.map (fun b => (⟨b.toBitVec⟩ : U8))) h
  simpa only [restore] using he

theorem bytes_frame_injective (c d m n : Slice U8)
    (hc : c.length ≤ 255) (hd : d.length ≤ 255)
    (eq : Slh.bytes (frame c m) = Slh.bytes (frame d n)) :
    c.val = d.val ∧ m.val = n.val :=
  frame_injective c d m n hc hd (bytes_injective eq)

theorem valid_bytes [h : HashModel] (ctx msg : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) :
    basalt_slh.receipt.binding ctx msg ⦃ r => ∃ a, r = some a ∧
      Slh.bytes a.val = (h.sha256 (Slh.bytes (frame ctx msg))).toList ⦄ := by
  simpa only [buffer_frame ctx msg hc hm] using valid_raw ctx msg hc hm

theorem total [HashModel] (ctx msg : Slice U8) :
    basalt_slh.receipt.binding ctx msg ⦃ _ => True ⦄ := by
  by_cases hc : ctx.length ≤ 255
  · by_cases hm : msg.length ≤ 256
    · exact WP.spec_mono (valid_bytes ctx msg hc hm) (by intros; trivial)
    · rw [invalid_length ctx msg (Or.inr (by omega))]
      simp
  · rw [invalid_length ctx msg (Or.inl (by omega))]
    simp

theorem successful_lengths [HashModel] (ctx msg : Slice U8) (b : Array U8 32#usize)
    (success : basalt_slh.receipt.binding ctx msg = .ok (some b)) :
    ctx.length ≤ 255 ∧ msg.length ≤ 256 := by
  by_contra hn
  have invalid : 255 < ctx.length ∨ 256 < msg.length := by omega
  have he := invalid_length ctx msg invalid
  rw [success] at he
  simp at he

theorem successful_hash [h : HashModel] (ctx msg : Slice U8) (b : Array U8 32#usize)
    (success : basalt_slh.receipt.binding ctx msg = .ok (some b)) :
    Slh.bytes b.val = (h.sha256 (Slh.bytes (frame ctx msg))).toList := by
  obtain ⟨hc, hm⟩ := successful_lengths ctx msg b success
  have hs := valid_bytes ctx msg hc hm
  rw [success] at hs
  obtain ⟨a, ha, hh⟩ := (WP.spec_ok _).mp hs
  have hab : b = a := Option.some.inj ha
  simpa only [← hab] using hh

theorem collision_witness [h : HashModel] (c d m n : Slice U8) (b : Array U8 32#usize)
    (different : c.val ≠ d.val ∨ m.val ≠ n.val)
    (left : basalt_slh.receipt.binding c m = .ok (some b))
    (right : basalt_slh.receipt.binding d n = .ok (some b)) :
    ∃ x y : List UInt8,
      x = Slh.bytes (frame c m) ∧ y = Slh.bytes (frame d n) ∧
      x ≠ y ∧ h.sha256 x = h.sha256 y := by
  refine ⟨Slh.bytes (frame c m), Slh.bytes (frame d n), rfl, rfl, ?_, ?_⟩
  · intro eq
    have same := bytes_frame_injective c d m n
      (successful_lengths c m b left).1 (successful_lengths d n b right).1 eq
    rcases different with hc | hm
    · exact hc same.1
    · exact hm same.2
  · exact Vector.toList_inj.mp
      ((successful_hash c m b left).symm.trans (successful_hash d n b right))

theorem eq_ok_of_spec {α : Type} {r : Result α} {P : α → Prop}
    (hs : r ⦃ a => P a ⦄) : ∃ a, r = .ok a ∧ P a := by
  cases r with
  | ret a => exact ⟨a, rfl, (WP.spec_ok _).mp hs⟩
  | vis e k => simp at hs
  | div => simp at hs

theorem total_result [HashModel] (ctx msg : Slice U8) :
    ∃ r, basalt_slh.receipt.binding ctx msg = .ok r := by
  obtain ⟨r, hr, _⟩ := eq_ok_of_spec (total ctx msg)
  exact ⟨r, hr⟩

theorem valid_result [h : HashModel] (ctx msg : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) :
    ∃ b, basalt_slh.receipt.binding ctx msg = .ok (some b) ∧
      Slh.bytes b.val = (h.sha256 (Slh.bytes (frame ctx msg))).toList := by
  obtain ⟨r, hr, a, ha, hh⟩ := eq_ok_of_spec (valid_bytes ctx msg hc hm)
  exact ⟨a, ha ▸ hr, hh⟩

end Slh.Binding
