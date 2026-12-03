import BasaltSlh.Funs
import Slh.Spec

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result
attribute [-simp] List.reduceReplicate
namespace Slh.Framing

theorem bytes_roundtrip (xs : List UInt8) :
    Slh.bytes (xs.map (fun b => (⟨b.toBitVec⟩ : U8))) = xs := by
  simp only [Slh.bytes, List.map_map]
  change List.map (fun b : UInt8 => b) xs = xs
  simp


theorem truncate_spec (hash : Array U8 32#usize) :
    basalt_slh.truncate hash ⦃ r => r.val = hash.val.take 16 ⦄ := by
  unfold basalt_slh.truncate
  repeat' step
  simp_all [Array.to_slice_mut, Array.to_slice, Array.repeat]

theorem address_spec (block : Array U8 646#usize)
    (layer kind : U8) (tree : U64) (keypair : U32) :
    basalt_slh.address block layer tree kind keypair ⦃ r =>
      r.val = (((block.val.set 64 layer).setSlice! 65
        (core.num.U64.to_be_bytes tree).val).set 73 kind |>.setSlice! 74
        (core.num.U32.to_be_bytes keypair).val).setSlice! 78
        (List.replicate 8 0#u8) ⦄ := by
  unfold basalt_slh.address
  repeat' step
  simp_all [Array.to_slice, Array.repeat, core.num.U64.to_be_bytes, core.num.U32.to_be_bytes, Array.from_val]

theorem sha256_spec [h : Slh.HashModel] (input : Slice U8) :
    basalt_slh.hash.sha256 input ⦃ r =>
      Slh.bytes r.val = (h.sha256 (Slh.bytes input.val)).toList ⦄ := by
  simp [basalt_slh.hash.sha256, Slh.bytes, Array.from_val, List.map_map]
  change List.map (fun b : UInt8 => b) _ = _
  simp

@[step] theorem sha256_raw_spec [h : Slh.HashModel] (input : Slice U8) :
    basalt_slh.hash.sha256 input ⦃ r =>
      r.val = (h.sha256 (Slh.bytes input.val)).toList.map (fun b => (⟨b.toBitVec⟩ : U8)) ⦄ := by
  simp [basalt_slh.hash.sha256, Array.from_val]

 theorem message_digest_total [Slh.HashModel] (pk : Array U8 32#usize)
    (ctx msg : Slice U8) (sig : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) (hs : 16 ≤ sig.length) :
    basalt_slh.message_digest pk ctx msg sig ⦃ _ => True ⦄ := by
  unfold basalt_slh.message_digest
  repeat' step
  all_goals simp_all [Slice.len, Slice.length, Array.to_slice]
  omega

def framedInput (pk sig : List U8) (ctx msg : Slice U8) : List U8 :=
  (((((List.replicate 561 0#u8).setSlice! 0 (sig.take 16)).setSlice! 16 pk).set
    49 (UScalar.cast .U8 ctx.len)).setSlice! 50 ctx.val).setSlice! (50 + ctx.length) msg.val

def mgfInput (r seed inner : List U8) : List U8 :=
  (((List.replicate 68 0#u8).setSlice! 0 r).setSlice! 16 seed).setSlice! 32 inner

theorem message_digest_bytes [h : Slh.HashModel] (pk : Array U8 32#usize)
    (ctx msg : Slice U8) (sig : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) (hs : 16 ≤ sig.length) :
    basalt_slh.message_digest pk ctx msg sig ⦃ r =>
      let inner := h.sha256 (Slh.bytes
        ((framedInput pk.val sig.val ctx msg).take (50 + ctx.length + msg.length)))
      Slh.bytes r.val = (h.sha256 (Slh.bytes (mgfInput (sig.val.take 16)
        (pk.val.take 16) (inner.toList.map (fun b => (⟨b.toBitVec⟩ : U8)))))).toList ⦄ := by
  unfold basalt_slh.message_digest
  repeat' step
  all_goals simp_all [Slice.len, Slice.length, Array.to_slice, Array.repeat,
    framedInput, mgfInput, List.slice, basalt_slh.hash.sha256, bytes_roundtrip]
  omega

theorem setSlice_append (p s t : List α) (h : s.length ≤ t.length) :
    (p ++ t).setSlice! p.length s = p ++ s ++ t.drop s.length := by
  simp [List.setSlice!, List.take_append, List.drop_append, h, Nat.min_eq_left h]

theorem setSlice_zero (s t : List α) (h : s.length ≤ t.length) :
    t.setSlice! 0 s = s ++ t.drop s.length := by
  simpa using setSlice_append ([] : List α) s t h


theorem framedInput_eq (pk : Array U8 32#usize) (sig ctx msg : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) (hs : 16 ≤ sig.length) :
    (framedInput pk.val sig.val ctx msg).take (50 + ctx.length + msg.length) =
      sig.val.take 16 ++ pk.val ++ [0#u8, UScalar.cast .U8 ctx.len] ++ ctx.val ++ msg.val := by
  have hp : pk.val.length = 32 := by scalar_tac
  have hcl : ctx.val.length ≤ 255 := hc
  have hml : msg.val.length ≤ 256 := hm
  have hsl : 16 ≤ sig.val.length := hs
  let r := sig.val.take 16
  let b := UScalar.cast .U8 ctx.len
  have hr : r.length = 16 := by simp [r, Nat.min_eq_left hsl]
  have h0 : (List.replicate 561 0#u8).setSlice! 0 r = r ++ List.replicate 545 0#u8 := by
    rw [setSlice_zero r _ (by simp [hr])]
    simp [hr, List.drop_replicate]
  have h1 : (r ++ List.replicate 545 0#u8).setSlice! 16 pk.val =
      (r ++ pk.val) ++ List.replicate 513 0#u8 := by
    rw [← hr, setSlice_append _ _ _ (by simp [hp])]
    simp [hp, List.drop_replicate]
  have h2 : ((r ++ pk.val) ++ List.replicate 513 0#u8).set 49 b =
      ((r ++ pk.val) ++ [0#u8, b]) ++ List.replicate 511 0#u8 := by
    rw [List.set_eq_take_append_cons_drop]
    simp [hr, hp, List.take_append, List.drop_append, List.take_replicate,
      List.drop_replicate, List.append_assoc]
    simp only [List.take_of_length_le (by omega : r.length ≤ 49),
      List.take_of_length_le (by omega : pk.val.length ≤ 33)]
  let p := (r ++ pk.val) ++ [0#u8, b]
  have hpl : p.length = 50 := by simp [p, hr, hp]
  have h3 : (p ++ List.replicate 511 0#u8).setSlice! 50 ctx.val =
      (p ++ ctx.val) ++ List.replicate (511 - ctx.length) 0#u8 := by
    rw [← hpl, setSlice_append _ _ _ (by simp; omega)]
    simp [List.drop_replicate, Slice.length]
  have hpcl : (p ++ ctx.val).length = 50 + ctx.length := by simp [hpl, Slice.length]
  have h4 : ((p ++ ctx.val) ++ List.replicate (511 - ctx.length) 0#u8).setSlice!
      (50 + ctx.length) msg.val =
      ((p ++ ctx.val) ++ msg.val) ++ List.replicate (511 - ctx.length - msg.length) 0#u8 := by
    rw [← hpcl, setSlice_append _ _ _ (by simp; omega)]
    simp [List.drop_replicate, Slice.length]
  change (((((List.replicate 561 0#u8).setSlice! 0 r).setSlice! 16 pk.val).set
    49 b).setSlice! 50 ctx.val |>.setSlice! (50 + ctx.length) msg.val).take _ = _
  rw [h0, h1, h2, h3, h4]
  have hlen : ((p ++ ctx.val) ++ msg.val).length = 50 + ctx.length + msg.length := by
    simp [hpl, Slice.length, Nat.add_assoc]
  rw [← hlen, List.take_append_length]

 theorem mgfInput_eq (r seed inner : List U8)
    (hr : r.length = 16) (hs : seed.length = 16) (hi : inner.length = 32) :
    mgfInput r seed inner = r ++ seed ++ inner ++ List.replicate 4 0#u8 := by
  unfold mgfInput
  rw [setSlice_zero r _ (by simp [hr])]
  simp only [hr, List.drop_replicate]
  rw [← hr, setSlice_append _ _ _ (by simp [hr, hs])]
  simp only [hr, hs, List.drop_replicate]
  have hl : (r ++ seed).length = 32 := by simp [hr, hs]
  rw [← hl, setSlice_append _ _ _ (by simp [hr, hi])]
  simp [hr, hi, List.drop_replicate]

theorem cast_byte (ctx : Slice U8) :
    UInt8.ofBitVec (UScalar.cast .U8 ctx.len).bv = UInt8.ofNat ctx.length := by
  apply UInt8.toNat_inj.1
  change (UScalar.cast .U8 ctx.len).val = ctx.length % 256
  simp [UScalar.cast_val_eq, U8.size, U8.numBits]

theorem counter_zero : Slh.Spec.toByte 0 4 = List.replicate 4 (0 : UInt8) := by
  rfl

theorem message_digest_hMsg [h : Slh.HashModel] (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) (hs : 16 ≤ sig.length) :
    basalt_slh.message_digest pk ctx msg sig ⦃ r =>
      (Slh.bytes r.val).take 30 = Slh.Spec.hMsg h.sha256
        ((Slh.bytes sig.val).take 16) ((Slh.bytes pk.val).take 16)
        ((Slh.bytes pk.val).drop 16)
        ([0, UInt8.ofNat ctx.length] ++ Slh.bytes ctx.val ++ Slh.bytes msg.val) ⦄ := by
  apply WP.spec_mono (message_digest_bytes pk ctx msg sig hc hm hs)
  intro r hr
  have hf := framedInput_eq pk sig ctx msg hc hm hs
  simp only [hf] at hr
  have hsl : (sig.val.take 16).length = 16 := by
    simp [Nat.min_eq_left (show 16 ≤ sig.val.length from hs)]
  have hpk : (pk.val.take 16).length = 16 := by
    have hp : pk.val.length = 32 := by scalar_tac
    simp [hp]
  rw [mgfInput_eq _ _ _ hsl hpk (by simp)] at hr
  have ba (xs ys : List U8) : Slh.bytes (xs ++ ys) = Slh.bytes xs ++ Slh.bytes ys := by
    simp [Slh.bytes]
  have bt (xs : List U8) : Slh.bytes (xs.take 16) = (Slh.bytes xs).take 16 := by
    simp [Slh.bytes]
  have bc : Slh.bytes [0#u8, UScalar.cast .U8 ctx.len] = [0, UInt8.ofNat ctx.length] := by
    change [0, UInt8.ofBitVec (UScalar.cast .U8 ctx.len).bv] = _
    rw [cast_byte]
  have bz : Slh.bytes (List.replicate 4 0#u8) = Slh.Spec.toByte 0 4 := by rfl
  simp only [ba, bt, bc, bz, bytes_roundtrip] at hr
  rw [hr]
  unfold Slh.Spec.hMsg
  have splitpk : ∀ a b : List UInt8,
      a ++ Slh.bytes pk.val ++ b =
        a ++ (Slh.bytes pk.val).take 16 ++ (Slh.bytes pk.val).drop 16 ++ b := by
    intro a b
    rw [List.append_assoc a ((Slh.bytes pk.val).take 16) ((Slh.bytes pk.val).drop 16),
      List.take_append_drop]
  have hi : (Slh.bytes sig.val).take 16 ++ Slh.bytes pk.val ++
      [0, UInt8.ofNat ctx.length] ++ Slh.bytes ctx.val ++ Slh.bytes msg.val =
      (Slh.bytes sig.val).take 16 ++ (Slh.bytes pk.val).take 16 ++
      (Slh.bytes pk.val).drop 16 ++
      ([0, UInt8.ofNat ctx.length] ++ Slh.bytes ctx.val ++ Slh.bytes msg.val) := by
    calc
      _ = (Slh.bytes sig.val).take 16 ++ Slh.bytes pk.val ++
          ([0, UInt8.ofNat ctx.length] ++ Slh.bytes ctx.val ++ Slh.bytes msg.val) := by
        simp only [List.append_assoc]
      _ = _ := splitpk _ _
  rw [hi]
end Slh.Framing
