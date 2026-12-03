import Slh.Paths
import Slh.Framing
import Slh.Address

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Ascent
variable [hm : Slh.HashModel]
attribute [-step] Slh.Paths.truncate_total
attribute [local step] Slh.Framing.truncate_spec

omit hm in
theorem cast_next (k : Usize) (n : Nat) (hk : k.val = n) :
    UScalar.cast .U8 k = (⟨BitVec.ofNat 8 n⟩ : U8) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  change k.val % 256 = n % 256
  rw [hk]

/-- The actual scratch writes for one authentication step. -/
def authBlock (b n s : List U8) (ix : U32) (j : Nat) : List U8 :=
  let pair := if ix.val % 2 = 0 then (n, s) else (s, n)
  (((b.setSlice! 86 pair.1).setSlice! 102 pair.2).set 81
    (⟨BitVec.ofNat 8 (j + 1)⟩ : U8)).setSlice! 82
      (core.num.U32.to_be_bytes (⟨ix.bv >>> 1⟩ : U32)).val

def authHash (b : List U8) : List U8 :=
  ((hm.sha256 (Slh.bytes (b.take 118))).toList.take 16).map
    (fun b => (⟨b.toBitVec⟩ : U8))

theorem ascend_body_bytes (path : Slice U8) (height j : Usize)
    (block : Array U8 646#usize) (node : Array U8 16#usize) (index : U32)
    (hlen : height.val * 16 ≤ path.val.length) (hheight : height.val ≤ 255) :
    basalt_slh.ascend_loop.body path height block node index j ⦃ r =>
      if j.val < height.val then
        ∃ b n ix k, r = .cont (b,n,ix,k) ∧
          b.val = authBlock block.val node.val ((path.val.drop (j.val*16)).take 16) index j.val ∧
          n.val = authHash b.val ∧ ix.val = index.val / 2 ∧ k.val = j.val + 1
      else r = .done (node,block) ⦄ := by
  unfold basalt_slh.ascend_loop.body
  split
  · step*
    split <;> step*
    all_goals repeat (rcases x with ⟨s, back⟩; step*)
    all_goals try (simp only [Array.length_to_slice]; change (118 : Nat) ≤ 646; omega)
    all_goals simp_all [authBlock, authHash, Array.to_slice, List.slice,
      basalt_slh.truncate, basalt_slh.hash.sha256, Array.repeat, Array.from_val,
      Nat.shiftRight_eq_div_pow, core.num.U32.to_be_bytes,
      Array.from_val, cast_next _ _ i3_post]
  · simp_all

omit hm in
/-- The SHA input has no scratch suffix beyond the two 16-byte children. -/
theorem authBlock_input (b n s : List U8) (ix : U32) (j : Nat)
    (hb : b.length = 646) (hn : n.length = 16) (hs : s.length = 16) :
    (authBlock b n s ix j).take 118 =
      b.take 81 ++ [(⟨BitVec.ofNat 8 (j+1)⟩ : U8)] ++
      (core.num.U32.to_be_bytes (⟨ix.bv >>> 1⟩ : U32)).val ++
      (if ix.val % 2 = 0 then n ++ s else s ++ n) := by
  have hi : (core.num.U32.to_be_bytes (⟨ix.bv >>> 1⟩ : U32)).val.length = 4 := by scalar_tac
  unfold authBlock
  split <;>
    simp [List.setSlice!, List.set_eq_take_append_cons_drop, List.take_append,
      List.drop_append, List.take_take, List.drop_drop, hb, hn, hs, hi,
      List.append_assoc, List.take_of_length_le (by omega : n.length ≤ 16),
      List.take_of_length_le (by omega : s.length ≤ 16),
      List.take_of_length_le (by omega : (core.num.U32.to_be_bytes (⟨ix.bv >>> 1⟩ : U32)).val.length ≤ 4)]

  all_goals simp only [List.take_of_length_le (by omega : n.length ≤ 32),
    List.take_of_length_le (by omega : s.length ≤ 32),
    List.take_of_length_le (by omega : (core.num.U32.to_be_bytes (⟨ix.bv >>> 1⟩ : U32)).val.length ≤ 36)]

omit hm in
theorem authBlock_prefix (b n s : List U8) (ix : U32) (j : Nat)
    (hb : b.length = 646) (hn : n.length = 16) (hs : s.length = 16) :
    (authBlock b n s ix j).take 81 = b.take 81 := by
  have h := congrArg (List.take 81) (authBlock_input b n s ix j hb hn hs)
  simpa [List.take_take, List.take_append, hb, List.append_assoc] using h

omit hm in
theorem height_bytes (j : Nat) (hj : j < 255) :
    Spec.toByte (j+1) 4 = [0,0,0,UInt8.ofNat (j+1)] := by
  have h1 : (j+1)/256 = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : (j+1)/65536 = 0 := Nat.div_eq_of_lt (by omega)
  have h3 : (j+1)/16777216 = 0 := Nat.div_eq_of_lt (by omega)
  simp [Spec.toByte, Sha256.be, List.range_succ, h1, h2, h3,
    Nat.mod_eq_of_lt (by omega : j+1 < 256)]

/-- A raw seed/address-prefix invariant identifies the exact hash with FIPS H. -/
theorem authHash_tweak (b n s : List U8) (ix : U32) (j : Nat)
    (seed : Spec.Bytes) (a : Spec.Address)
    (hb : b.length = 646) (hn : n.length = 16) (hs : s.length = 16)
    (hj : j < 255)
    (hp : Slh.bytes (b.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0]) :
    Slh.bytes (authHash (authBlock b n s ix j)) =
      Spec.tweak hm.sha256 seed {a with height := j+1, index := ix.val/2}
        (if ix.val % 2 = 0 then Slh.bytes n ++ Slh.bytes s else Slh.bytes s ++ Slh.bytes n) := by
  unfold authHash
  rw [Slh.Framing.bytes_roundtrip, authBlock_input b n s ix j hb hn hs]
  have hix : (⟨ix.bv >>> 1⟩ : U32).val = ix.val/2 := by
    change (ix.bv >>> 1).toNat = ix.val/2
    simp only [BitVec.toNat_ushiftRight, UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]
  have he := Slh.Address.u32 (⟨ix.bv >>> 1⟩ : U32)
  rw [hix] at he
  have ha (x y : List U8) : Slh.bytes (x++y) = Slh.bytes x ++ Slh.bytes y := by simp [Slh.bytes]
  simp only [ha, hp, he]
  unfold Spec.tweak Spec.Address.compressed
  rw [height_bytes j hj]
  split <;> simp_all [ha, List.append_assoc, Slh.bytes, UInt8.ofNat, UInt8.ofBitVec]

/-- Pure recurrence over successive authentication chunks, including scratch state. -/
def authFold (path : List U8) : Nat → Nat → List U8 → List U8 → U32 → List U8 × List U8
  | 0, _, b, n, _ => (n,b)
  | k+1, j, b, n, ix =>
    let b' := authBlock b n ((path.drop (j*16)).take 16) ix j
    authFold path k (j+1) b' (authHash b') (⟨ix.bv >>> 1⟩ : U32)

theorem ascend_loop_bytes (block : Array U8 646#usize) (node : Array U8 16#usize)
    (path : Slice U8) (index : U32) (height j : Usize)
    (hlen : height.val*16 ≤ path.val.length) (hh : height.val ≤ 255)
    (hj : j.val ≤ height.val) :
    basalt_slh.ascend_loop block node path index height j ⦃ r =>
      (r.1.val,r.2.val) = authFold path.val (height.val-j.val) j.val block.val node.val index ⦄ := by
  unfold basalt_slh.ascend_loop
  let target := authFold path.val (height.val-j.val) j.val block.val node.val index
  apply loop.spec_decr_nat (fun p => height.val-p.2.2.2.val)
    (fun p : Array U8 646#usize × Array U8 16#usize × U32 × Usize => p.2.2.2.val ≤ height.val ∧
      authFold path.val (height.val-p.2.2.2.val) p.2.2.2.val p.1.val p.2.1.val p.2.2.1 = target)
    (fun r : Array U8 16#usize × Array U8 646#usize => (r.1.val,r.2.val) = target) _ _ ?_ ⟨hj,rfl⟩
  rintro ⟨b,n,ix,k⟩ ⟨hk,heq⟩
  apply WP.spec_mono (ascend_body_bytes path height k b n ix hlen hh)
  intro r hr
  by_cases hlt : k.val < height.val
  · simp only [hlt, ite_true] at hr
    obtain ⟨b',n',ix',k',rfl,hb,hn,hix,hk'⟩ := hr
    have hx : ix' = (⟨ix.bv >>> 1⟩ : U32) := by
      apply UScalar.eq_of_val_eq
      change ix'.val = (ix.bv >>> 1).toNat
      simpa only [BitVec.toNat_ushiftRight, UScalar.bv_toNat, Nat.shiftRight_eq_div_pow] using hix
    have hd : height.val-k.val = (height.val-(k.val+1))+1 := by omega
    simp only [hd, authFold] at heq
    constructor
    · constructor
      · simp only; omega
      · simpa only [hk', hb, hn, hx] using heq
    · simp only; omega
  · simp only [hlt, ite_false] at hr
    subst r
    have hz : height.val-k.val = 0 := by omega
    simpa only [hz, authFold] using heq

theorem ascend_bytes (block : Array U8 646#usize) (node : Array U8 16#usize)
    (path : Slice U8) (index : U32) (height : Usize)
    (hlen : height.val*16 ≤ path.val.length) (hh : height.val ≤ 255) :
    basalt_slh.ascend block node path index height ⦃ r =>
      (r.1.val,r.2.val) = authFold path.val height.val 0 block.val node.val index ⦄ := by
  simpa [basalt_slh.ascend] using ascend_loop_bytes block node path index height 0#usize hlen hh (by simp)

/-- The shared inner recurrence of Spec.forsPkFromSig and Spec.xmssPkFromSig. -/
def authStep (sha : Spec.SHA256) (seed : Spec.Bytes) (a : Spec.Address)
    (path : Spec.Bytes) (j : Nat) (node : Spec.Bytes) (ix : Nat) : Spec.Bytes :=
  let sibling := Spec.slice path (j*16) 16
  Spec.tweak sha seed {a with height := j+1, index := ix/2}
    (if ix%2=0 then node++sibling else sibling++node)

def authSpecFold (sha : Spec.SHA256) (seed : Spec.Bytes) (a : Spec.Address)
    (path : Spec.Bytes) : Nat → Nat → Spec.Bytes → Nat → Spec.Bytes
  | 0, _, node, _ => node
  | k+1, j, node, ix => authSpecFold sha seed a path k (j+1)
      (authStep sha seed a path j node ix) (ix/2)

theorem authFold_fips (path : List U8) (count j : Nat) (b n : List U8) (ix : U32)
    (seed : Spec.Bytes) (a : Spec.Address)
    (hb : b.length = 646) (hn : n.length = 16)
    (hj : j+count ≤ 255) (hpath : (j+count)*16 ≤ path.length)
    (hp : Slh.bytes (b.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0]) :
    Slh.bytes (authFold path count j b n ix).1 =
      authSpecFold hm.sha256 seed a (Slh.bytes path) count j (Slh.bytes n) ix.val := by
  induction count generalizing j b n ix with
  | zero => rfl
  | succ count ih =>
    let sibling := (path.drop (j*16)).take 16
    have hs : sibling.length = 16 := by simp [sibling]; omega
    let b' := authBlock b n sibling ix j
    have hb' : b'.length = 646 := by simp [b',authBlock,hb]
    have hn' : (authHash b').length = 16 := by simp [authHash]
    have hp' : Slh.bytes (b'.take 81) = seed ++ List.replicate 48 0 ++
        Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
        Spec.toByte a.keypair 4 ++ [0,0,0] := by
      rw [show b'.take 81 = b.take 81 from authBlock_prefix b n sibling ix j hb hn hs]
      exact hp
    have hh := authHash_tweak b n sibling ix j seed a hb hn hs (by omega) hp
    have hx : (⟨ix.bv >>> 1⟩ : U32).val = ix.val/2 := by
      change (ix.bv >>> 1).toNat = ix.val/2
      simp only [BitVec.toNat_ushiftRight,UScalar.bv_toNat,Nat.shiftRight_eq_div_pow]
    rw [authFold]
    rw [ih (j+1) b' (authHash b') (⟨ix.bv >>> 1⟩ : U32) hb' hn' (by omega) (by omega) hp']
    simp only [authSpecFold, hx]
    congr 1
    simpa [authStep,Spec.slice,sibling,Slh.bytes] using hh

theorem ascend_fips (block : Array U8 646#usize) (node : Array U8 16#usize)
    (path : Slice U8) (index : U32) (height : Usize) (seed : Spec.Bytes) (a : Spec.Address)
    (hlen : height.val*16 ≤ path.val.length) (hh : height.val ≤ 255)
    (hp : Slh.bytes (block.val.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0]) :
    basalt_slh.ascend block node path index height ⦃ r =>
      Slh.bytes r.1.val = authSpecFold hm.sha256 seed a (Slh.bytes path.val)
        height.val 0 (Slh.bytes node.val) index.val ⦄ := by
  apply WP.spec_mono (ascend_bytes block node path index height hlen hh)
  intro r hr
  have h := congrArg (fun p => Slh.bytes p.1) hr
  exact h.trans (authFold_fips path.val height.val 0 block.val node.val index seed a
    (by scalar_tac) (by scalar_tac) (by simpa using hh) (by simpa using hlen) hp)

end Slh.Ascent
