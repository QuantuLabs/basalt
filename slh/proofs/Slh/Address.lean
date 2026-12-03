import Slh.Framing
import Aeneas.Data.BitVec

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP
namespace Slh.Address

theorem toBEBytes (n : Nat) (v : BitVec (8*n)) :
    v.toBEBytes.map UInt8.ofBitVec = Spec.toByte v.toNat n := by
  have hl : v.toLEBytes.length = n := by rw [BitVec.toLEBytes_length]; omega
  apply List.ext_getElem
  · simp [BitVec.toBEBytes, hl, Spec.toByte, Sha256.be]
  · intro i hi hj
    have H : i < n := by simpa [Spec.toByte, Sha256.be] using hj
    simp only [BitVec.toBEBytes, List.getElem_map, List.getElem_reverse,
      hl, Spec.toByte, Sha256.be, List.getElem_range]
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [BitVec.getElem_toLEBytes_eq_getElem]
    · change v.toNat.testBit (8*(n-1-i)+j) =
        ((v.toNat/256^(n-1-i)%256)%2^8).testBit j
      rw [show (256:Nat)=2^8 from rfl, ← Nat.pow_mul]
      simp only [Nat.testBit_mod_two_pow, decide_eq_true_eq.mpr hj, Bool.true_and,
        Nat.testBit_div_two_pow]
      congr 1; omega
    · omega

private theorem bytes_map (bs : List (BitVec 8)) :
    Slh.bytes (bs.map (@UScalar.mk .U8)) = bs.map UInt8.ofBitVec := by
  simp only [Slh.bytes, List.map_map]
  apply List.map_congr_left
  intro b _
  rfl

theorem u32 (v : U32) : Slh.bytes (core.num.U32.to_be_bytes v).val = Spec.toByte v.val 4 := by
  unfold core.num.U32.to_be_bytes
  rw [Array.from_val, bytes_map]
  exact toBEBytes 4 v.bv

theorem u64 (v : U64) : Slh.bytes (core.num.U64.to_be_bytes v).val = Spec.toByte v.val 8 := by
  unfold core.num.U64.to_be_bytes
  rw [Array.from_val, bytes_map]
  exact toBEBytes 8 v.bv

private theorem single_after (p rest : List α) (a : α) (h : 0 < rest.length) :
    (p ++ rest).set p.length a = (p ++ [a]) ++ rest.drop 1 := by
  cases rest with
  | nil => simp at h
  | cons x xs => simp

private theorem next_slice (p xs ys : List α) (i : Nat) (hp : p.length = i)
    (room : i + ys.length ≤ xs.length) :
    (p ++ xs.drop i).setSlice! i ys = (p ++ ys) ++ xs.drop (i + ys.length) := by
  simpa only [hp, List.drop_drop, Nat.add_comm] using
    Framing.setSlice_append p ys (xs.drop i) (by simp; omega)

private theorem next_byte (p xs : List α) (i : Nat) (b : α)
    (hp : p.length = i) (room : i < xs.length) :
    (p ++ xs.drop i).set i b = (p ++ [b]) ++ xs.drop (i+1) := by
  simpa only [hp, List.drop_drop, Nat.add_comm] using
    single_after p (xs.drop i) b (by simp; omega)

/-- The generated address setter replaces exactly the 22-byte address. -/
theorem address_raw (block : Array U8 646#usize) (layer kind : U8) (tree : U64) (key : U32) :
    basalt_slh.address block layer tree kind key ⦃ r =>
      r.val = block.val.take 64 ++ [layer] ++ (core.num.U64.to_be_bytes tree).val ++
        [kind] ++ (core.num.U32.to_be_bytes key).val ++ List.replicate 8 0#u8 ++ block.val.drop 86 ⦄ := by
  apply spec_mono (Framing.address_spec block layer kind tree key)
  intro r hr
  rw [hr]
  have hl : block.val.length = 646 := by scalar_tac
  have ht : (core.num.U64.to_be_bytes tree).val.length = 8 := by scalar_tac
  have hk : (core.num.U32.to_be_bytes key).val.length = 4 := by scalar_tac
  have first : block.val.set 64 layer = (block.val.take 64 ++ [layer]) ++ block.val.drop 65 := by
    rw [List.set_eq_take_append_cons_drop]
    simp [hl]
  rw [first, next_slice _ _ _ 65 (by simp [hl]) (by omega)]
  simp only [ht]; rw [next_byte _ _ 73 _ (by simp [hl, ht]) (by omega)]
  rw [next_slice _ _ _ 74 (by simp [hl, ht]) (by omega)]
  simp only [hk]; rw [next_slice _ _ _ 78 (by simp [hl, ht, hk]) (by simp [hl])]
  rfl

private theorem one (b : U8) : Spec.toByte b.val 1 = Slh.bytes [b] := by
  simp only [Spec.toByte, Sha256.be, List.range_one, List.map_cons, List.map_nil,
    Nat.sub_self, Nat.zero_sub, Nat.pow_zero, Nat.div_one, Slh.bytes]
  congr 1
  apply UInt8.toNat_inj.mp
  change b.val % 256 % 256 = b.val
  have hb : b.val < 256 := b.hmax
  simp only [Nat.mod_eq_of_lt hb]

theorem address_compressed (block : Array U8 646#usize) (layer kind : U8) (tree : U64) (key : U32) :
    basalt_slh.address block layer tree kind key ⦃ r =>
      Slh.bytes r.val = Slh.bytes (block.val.take 64) ++
        (Spec.Address.mk layer.val tree.val kind.val key.val 0 0).compressed ++
        Slh.bytes (block.val.drop 86) ⦄ := by
  apply spec_mono (address_raw block layer kind tree key)
  intro r hr
  have ba (xs ys : List U8) : Slh.bytes (xs ++ ys) = Slh.bytes xs ++ Slh.bytes ys := List.map_append
  have hz : Slh.bytes (List.replicate 8 0#u8) = Spec.toByte 0 4 ++ Spec.toByte 0 4 := by rfl
  simp only [hr, ba, Spec.Address.compressed, one, u32, u64, hz, List.append_assoc]

/-- Truncating the SHA-256 call on a fully framed buffer implements F, H and T. -/
theorem hash_tweak [h : HashModel] (input : Slice U8) (seed m : Spec.Bytes)
    (a : Spec.Address)
    (hf : Slh.bytes input.val = seed ++ List.replicate 48 0 ++ a.compressed ++ m) :
    (do let d ← basalt_slh.hash.sha256 input; basalt_slh.truncate d) ⦃ r =>
      Slh.bytes r.val = Spec.tweak h.sha256 seed a m ⦄ := by
  step with Framing.sha256_spec input as ⟨d, hd⟩
  step with Framing.truncate_spec d as ⟨r, hr⟩
  rw [hr]
  change ((d.val.take 16).map _) = _
  rw [List.map_take]
  change (Slh.bytes d.val).take 16 = _
  rw [hd, hf]
  rfl

end Slh.Address
