import Slh.Address
import Slh.Indices
import Slh.Trees
import Slh.Ascent
import Slh.Scratch

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Forest
variable [hm : Slh.HashModel]
attribute [-step] Slh.Paths.hash_total Slh.Paths.truncate_total Slh.Digits.fors_digit_total
omit hm in
theorem truncate_bytes (hash : Array U8 32#usize) :
    basalt_slh.truncate hash ⦃ r => r.val = hash.val.take 16 ⦄ := Slh.Framing.truncate_spec hash
attribute [local step] truncate_bytes

theorem sha_bytes (input : Slice U8) :
    basalt_slh.hash.sha256 input ⦃ r =>
      r.val = (hm.sha256 (Slh.bytes input.val)).toList.map (fun b => (⟨b.toBitVec⟩ : U8)) ⦄ :=
  Slh.Framing.sha256_raw_spec input
attribute [local step] sha_bytes
attribute [-simp] List.reduceReplicate

/-- The actual scratch writes preceding the leaf hash. -/
def leafBlock (b sig : List U8) (i : Nat) (ix : U32) : List U8 :=
  ((b.set 81 0#u8).setSlice! 82 (core.num.U32.to_be_bytes ix).val).setSlice! 86
    ((sig.drop (16+i*208)).take 16)

def leafHash (b : List U8) : List U8 :=
  ((hm.sha256 (Slh.bytes (b.take 102))).toList.take 16).map
    (fun b => (⟨b.toBitVec⟩ : U8))

omit hm in
theorem index_add (i : Usize) (digit : U32) (hi : i.val < 14) (hd : digit.val < 4096) :
    (do let s ← (UScalar.cast .U32 i) <<< 12#i32; pure (s ||| digit)) ⦃ r =>
      r.val = i.val*4096 + digit.val ⦄ := by
  have hc : (UScalar.cast .U32 i).val = i.val := by
    rw [UScalar.cast_val_eq]; change i.val % 4294967296 = i.val
    exact Nat.mod_eq_of_lt (by omega)
  step*
  simp_all only [UScalar.val_or, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  symm
  simpa [Nat.shiftLeft_eq, Nat.add_comm] using
    (Nat.shiftLeft_add_eq_or_of_lt (i := 12) hd i.val)

omit hm in
theorem index_or (i d : Nat) (hd : d < 4096) : i*4096 ||| d = i*4096+d := by
  have h := Nat.shiftLeft_add_eq_or_of_lt (i := 12) hd i
  simpa only [Nat.shiftLeft_eq, Nat.add_comm] using h.symm

omit hm in
theorem leafBlock_input (b sig : List U8) (i : Nat) (ix : U32)
    (hb : b.length = 646) (hs : 16+i*208+16 ≤ sig.length) :
    (leafBlock b sig i ix).take 102 =
      b.take 81 ++ [0#u8] ++ (core.num.U32.to_be_bytes ix).val ++
        ((sig.drop (16+i*208)).take 16) := by
  have hi : (core.num.U32.to_be_bytes ix).val.length = 4 := by scalar_tac
  have ht : ((sig.drop (16+i*208)).take 16).length = 16 := by simp; omega
  unfold leafBlock
  simp [List.setSlice!, List.set_eq_take_append_cons_drop, List.take_append,
    List.drop_append, List.take_take, List.drop_drop, hb, hi, ht,
    List.append_assoc,
    List.take_of_length_le (by omega : (core.num.U32.to_be_bytes ix).val.length ≤ 20)]

omit hm in
theorem leafBlock_prefix (b sig : List U8) (i : Nat) (ix : U32)
    (hb : b.length = 646) (hs : 16+i*208+16 ≤ sig.length) :
    (leafBlock b sig i ix).take 81 = b.take 81 := by
  have h := congrArg (List.take 81) (leafBlock_input b sig i ix hb hs)
  simpa [List.take_take, List.take_append, hb, List.append_assoc] using h



def digit (digest : List U8) (i : Nat) : Nat :=
  (Spec.base2b ((Slh.bytes digest).take 21) 12 14)[i]!

omit hm in
theorem digit_lt (digest : List U8) (i : Nat) : digit digest i < 4096 := by
  by_cases hi : i < 14
  · simp only [digit, Spec.base2b, List.getElem!_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range, hi, Option.map_some, Option.getD_some]
    exact Nat.mod_lt _ (by decide)
  · simp [digit, Spec.base2b, List.getElem!_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range, hi]

/-- Record the actual call result without changing its computation. -/
theorem ascend_record (block : Array U8 646#usize) (node : Array U8 16#usize)
    (path : Slice U8) (index : U32) (height : Usize)
    (hlen : height.val*16 ≤ path.val.length) (hh : height.val ≤ 255) :
    basalt_slh.ascend block node path index height ⦃ r =>
      basalt_slh.ascend block node path index height = .ok r ⦄ := by
  obtain ⟨r,he,_⟩ := Slh.Scratch.result_of_spec (Slh.Paths.ascend_total block node path index height hlen hh)
  simp only [he,WP.spec_ok]

attribute [local step] ascend_record Slh.Indices.fors_digit_base2b
attribute [-step] Slh.Paths.ascend_total

/-- Exact actual body: leaf bytes, index, 192-byte path, ascent call and root write. -/
theorem body_actual (sig : Slice U8) (digest : Array U8 32#usize)
    (block : Array U8 646#usize) (roots : Array U8 224#usize)
    (i : Usize) (hlen : 2928 ≤ sig.val.length) :
    basalt_slh.fors_pk_loop.body sig digest block roots i ⦃ r =>
      if i.val < 14 then
        ∃ (ix : U32) (b3 : Array U8 646#usize) (node : Array U8 16#usize)
          (path : Slice U8) (root : Array U8 16#usize) (b4 : Array U8 646#usize)
          (rs : Array U8 224#usize) (k : Usize),
          r = .cont (b4,rs,k) ∧ ix.val = i.val*4096 + digit digest.val i.val ∧
          b3.val = leafBlock block.val sig.val i.val ix ∧
          node.val = leafHash b3.val ∧ path.val = (sig.val.drop (32+i.val*208)).take 192 ∧
          basalt_slh.ascend b3 node path ix 12#usize = .ok (root,b4) ∧
          rs.val = roots.val.setSlice! (i.val*16) root.val ∧ k.val = i.val+1
      else r = .done (block,roots) ⦄ := by
  unfold basalt_slh.fors_pk_loop.body
  split
  · rename_i h
    have hi : i.val < 14 := by scalar_tac
    simp only [hi,ite_true]
    step*
    all_goals try scalar_tac
    try (simp_all [Array.to_slice,Slice.length,List.slice]; omega)
    have hdi : i.val < (Spec.base2b ((Slh.bytes digest.val).take 21) 12 14).length := by
      simpa [Spec.base2b] using hi
    have hindex : index.val = i.val*4096 + digit digest.val i.val := by
      simp only [index_post,UScalar.val_or,i2_post,i1_post,UScalar.cast_val_eq,i3_post,Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by scalar_tac)]
      have hd : digit digest.val i.val =
          (Spec.base2b ((Slh.bytes digest.val).take 21) 12 14)[i.val]'hdi :=
        getElem!_pos (Spec.base2b ((Slh.bytes digest.val).take 21) 12 14) i.val hdi
      rw [←hd]
      have hc' : i.val % 2^UScalarTy.U32.numBits = i.val :=
        Nat.mod_eq_of_lt (by change i.val < 4294967296; omega)
      rw [hc']
      change i.val*4096 ||| digit digest.val i.val = i.val*4096 + digit digest.val i.val
      exact index_or i.val (digit digest.val i.val) (digit_lt digest.val i.val)
    have hsleaf : 32+i.val*208-(16+i.val*208) = 16 := by omega
    have hspath : 16+i.val*208+208-(32+i.val*208) = 192 := by omega
    refine ⟨index,index_mut_back1 s5,node,s7,root,block4,_,i9,rfl,hindex,?_,?_,?_,root_post,?_,i9_post⟩
    all_goals simp_all [leafBlock,leafHash,Array.to_slice,List.slice,
      core.num.U32.to_be_bytes,Array.from_val,hsleaf,hspath,show 16+i.val*208+16 = 32+i.val*208 by omega]
  · simp_all

theorem leafHash_tweak (b sig : List U8) (i : Nat) (ix : U32)
    (seed : Spec.Bytes) (a : Spec.Address)
    (hb : b.length = 646) (hs : 16+i*208+16 ≤ sig.length)
    (hp : Slh.bytes (b.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0]) :
    Slh.bytes (leafHash (leafBlock b sig i ix)) =
      Spec.tweak hm.sha256 seed {a with height := 0, index := ix.val}
        (Spec.slice (Slh.bytes sig) (16+i*208) 16) := by
  unfold leafHash
  rw [Slh.Framing.bytes_roundtrip, leafBlock_input b sig i ix hb hs]
  have ba (x y : List U8) : Slh.bytes (x++y) = Slh.bytes x ++ Slh.bytes y := by simp [Slh.bytes]
  simp only [ba, hp, Slh.Address.u32]
  unfold Spec.tweak Spec.Address.compressed
  simp only [Spec.slice,Slh.bytes,List.map_take,List.map_drop,List.append_assoc]
  congr 2

theorem authFold_shape (path : List U8) (count j : Nat) (b n : List U8) (ix : U32)
    (hb : b.length = 646) (hn : n.length = 16)
    (hpath : (j+count)*16 ≤ path.length) :
    (Slh.Ascent.authFold path count j b n ix).1.length = 16 ∧
    (Slh.Ascent.authFold path count j b n ix).2.length = 646 ∧
    (Slh.Ascent.authFold path count j b n ix).2.take 81 = b.take 81 := by
  induction count generalizing j b n ix with
  | zero => exact ⟨hn,hb,rfl⟩
  | succ k ih =>
    let sibling := (path.drop (j*16)).take 16
    have hs : sibling.length = 16 := by simp [sibling]; omega
    have hb' : (Slh.Ascent.authBlock b n sibling ix j).length = 646 := by
      simp [Slh.Ascent.authBlock,hb]
    have hn' : (Slh.Ascent.authHash (Slh.Ascent.authBlock b n sibling ix j)).length = 16 := by
      simp [Slh.Ascent.authHash]
    have hi := ih (j+1) (Slh.Ascent.authBlock b n sibling ix j)
      (Slh.Ascent.authHash (Slh.Ascent.authBlock b n sibling ix j))
      (⟨ix.bv >>> 1⟩ : U32) hb' hn' (by omega)
    simpa only [Slh.Ascent.authFold,
      Slh.Ascent.authBlock_prefix b n sibling ix j hb hn hs] using hi
omit hm in
def specAuthStep (sha : Spec.SHA256) (sig seed : Spec.Bytes) (i : Nat)
    (state : Spec.Bytes × Spec.Address) (j : Nat) : Spec.Bytes × Spec.Address :=
  let auth := Spec.slice sig (i*208+(j+1)*16) 16
  let pair := if state.2.index%2 == 0 then state.1++auth else auth++state.1
  let a := { state.2 with height := j+1, index := state.2.index/2 }
  (Spec.tweak sha seed a pair,a)

omit hm in
def specRoot (sha : Spec.SHA256) (sig md seed : Spec.Bytes) (a : Spec.Address)
    (i : Nat) : Spec.Bytes :=
  let ta := {a with height := 0, index := i*4096+(Spec.base2b md 12 14)[i]!}
  ((List.range 12).foldl (specAuthStep sha sig seed i)
    (Spec.tweak sha seed ta (Spec.slice sig (i*208) 16),ta)).1

omit hm in
theorem forsPkFromSig_fold (sha : Spec.SHA256) (sig md seed : Spec.Bytes) (a : Spec.Address) :
    Spec.forsPkFromSig sha sig md seed a =
      Spec.tweak sha seed {a.setTypeAndClear 4 with keypair := a.keypair}
        ((List.range 14).foldl (fun roots i => roots ++ specRoot sha sig md seed a i) []) := by
  unfold Spec.forsPkFromSig
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

omit hm in
theorem slice_slice (xs : Spec.Bytes) (start len off n : Nat) (h : off+n ≤ len) :
    Spec.slice (Spec.slice xs start len) off n = Spec.slice xs (start+off) n := by
  simp [Spec.slice, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (by omega : n ≤ len-off)]

omit hm in
theorem specRoot_authFold (sha : Spec.SHA256) (sig md seed : Spec.Bytes)
    (a : Spec.Address) (i : Nat) :
    specRoot sha sig md seed a i =
      Slh.Ascent.authSpecFold sha seed a (Spec.slice sig (i*208+16) 192) 12 0
        (Spec.tweak sha seed {a with height := 0, index := i*4096+(Spec.base2b md 12 14)[i]!}
          (Spec.slice sig (i*208) 16)) (i*4096+(Spec.base2b md 12 14)[i]!) := by
  have general : ∀ count j node ix h, j+count ≤ 12 →
      ((List.range' j count).foldl (specAuthStep sha sig seed i)
        (node, {a with height := h, index := ix})).1 =
      Slh.Ascent.authSpecFold sha seed a (Spec.slice sig (i*208+16) 192) count j node ix := by
    intro count
    induction count with
    | zero => intros; rfl
    | succ k ih =>
      intro j node ix h hj
      rw [List.range'_succ, List.foldl_cons]
      simp only [specAuthStep]
      rw [ih (j+1) _ (ix/2) (j+1) (by omega)]
      rw [Slh.Ascent.authSpecFold]
      congr 2
      rw [slice_slice sig (i*208+16) 192 (j*16) 16 (by omega)]
      have he : i*208+16+j*16 = i*208+(j+1)*16 := by omega
      simp only [he]
      simp only [beq_iff_eq]
  unfold specRoot
  exact general 12 0 _ _ 0 (by decide)


theorem body_fips (sig : Slice U8) (digest : Array U8 32#usize)
    (block : Array U8 646#usize) (roots : Array U8 224#usize)
    (i : Usize) (seed : Spec.Bytes) (a : Spec.Address) (hlen : 2928 ≤ sig.val.length)
    (hp : Slh.bytes (block.val.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0]) :
    basalt_slh.fors_pk_loop.body sig digest block roots i ⦃ r =>
      if i.val < 14 then
        ∃ b rs k, r = .cont (b,rs,k) ∧ b.val.take 81 = block.val.take 81 ∧
          Slh.bytes (rs.val.take (16*(i.val+1))) = Slh.bytes (roots.val.take (16*i.val)) ++
            specRoot hm.sha256 (Spec.slice (Slh.bytes sig.val) 16 2912)
              ((Slh.bytes digest.val).take 21) seed a i.val ∧ k.val = i.val+1
      else r = .done (block,roots) ⦄ := by
  apply WP.spec_mono (body_actual sig digest block roots i hlen)
  intro r hr
  by_cases hi : i.val < 14
  · simp only [hi,ite_true] at hr ⊢
    obtain ⟨ix,b3,node,path,root,b4,rs,k,rfl,hix,hb3,hn,hpath,hcall,hrs,hk⟩ := hr
    have hb : block.val.length = 646 := by scalar_tac
    have hp3 : Slh.bytes (b3.val.take 81) = seed ++ List.replicate 48 0 ++
        Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
        Spec.toByte a.keypair 4 ++ [0,0,0] := by
      rw [hb3,leafBlock_prefix block.val sig.val i.val ix hb (by omega)]
      exact hp
    have hlenpath : 12*16 ≤ path.val.length := by rw [hpath]; simp; omega
    have h12 : (12#usize).val = 12 := by scalar_tac
    have hroot := Slh.Ascent.ascend_fips b3 node path ix 12#usize seed a hlenpath (by decide) hp3
    rw [hcall] at hroot
    simp only [WP.spec_ok,h12] at hroot
    have hr : Slh.bytes root.val = specRoot hm.sha256 (Spec.slice (Slh.bytes sig.val) 16 2912)
        ((Slh.bytes digest.val).take 21) seed a i.val := by
      rw [specRoot_authFold]
      rw [slice_slice (Slh.bytes sig.val) 16 2912 (i.val*208) 16 (by omega)]
      rw [slice_slice (Slh.bytes sig.val) 16 2912 (i.val*208+16) 192 (by omega)]
      have hn' : Slh.bytes node.val = Spec.tweak hm.sha256 seed {a with height := 0,index := ix.val}
          (Spec.slice (Slh.bytes sig.val) (16+i.val*208) 16) := by
        rw [hn,hb3]
        exact leafHash_tweak block.val sig.val i.val ix seed a hb (by omega) hp
      rw [hn'] at hroot
      have he : 16+(i.val*208+16) = 32+i.val*208 := by omega
      simpa only [hpath,hix,digit,Spec.slice,Slh.bytes,List.map_take,List.map_drop,he] using hroot
    have hraw := Slh.Ascent.ascend_bytes b3 node path ix 12#usize hlenpath (by decide)
    rw [hcall] at hraw
    simp only [WP.spec_ok,h12] at hraw
    have hshape := authFold_shape path.val 12 0 b3.val node.val ix
      (by scalar_tac) (by scalar_tac) (by simpa using hlenpath)
    have hp4 : b4.val.take 81 = block.val.take 81 := by
      have he := congrArg (fun p : List U8 × List U8 => p.2.take 81) hraw
      rw [hshape.2.2,hb3,leafBlock_prefix block.val sig.val i.val ix hb (by omega)] at he
      exact he
    refine ⟨b4,rs,k,rfl,hp4,?_,hk⟩
    rw [hrs]
    have hrl : root.val.length = 16 := by scalar_tac
    have he : 16*(i.val+1) = i.val*16 + root.val.length := by omega
    rw [he,Slh.Scratch.take_setSlice_exact _ _ _ (by scalar_tac)]
    simpa only [Slh.bytes,List.map_append,hr,Nat.mul_comm] using
      congrArg (fun xs => Slh.bytes (roots.val.take (i.val*16)) ++ xs) hr
  · simpa only [hi,ite_false] using hr

def specRoots (sig digest : List U8) (seed : Spec.Bytes) (a : Spec.Address) (count : Nat) : Spec.Bytes :=
  (List.range count).foldl (fun roots i => roots ++
    specRoot hm.sha256 (Spec.slice (Slh.bytes sig) 16 2912)
      ((Slh.bytes digest).take 21) seed a i) []

theorem loop_fips (block : Array U8 646#usize) (sig : Slice U8)
    (digest : Array U8 32#usize) (roots : Array U8 224#usize)
    (seed : Spec.Bytes) (a : Spec.Address) (hlen : 2928 ≤ sig.val.length)
    (hp : Slh.bytes (block.val.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0]) :
    basalt_slh.fors_pk_loop block sig digest roots 0#usize ⦃ r =>
      r.1.val.take 81 = block.val.take 81 ∧
      Slh.bytes r.2.val = specRoots sig.val digest.val seed a 14 ⦄ := by
  unfold basalt_slh.fors_pk_loop
  apply loop.spec_decr_nat (fun p => 14-p.2.2.val)
    (fun p : Array U8 646#usize × Array U8 224#usize × Usize =>
      p.2.2.val ≤ 14 ∧ p.1.val.take 81 = block.val.take 81 ∧
      Slh.bytes (p.2.1.val.take (16*p.2.2.val)) = specRoots sig.val digest.val seed a p.2.2.val)
    (fun r : Array U8 646#usize × Array U8 224#usize =>
      r.1.val.take 81 = block.val.take 81 ∧ Slh.bytes r.2.val = specRoots sig.val digest.val seed a 14)
    _ _ ?_ (by simp [specRoots,Slh.bytes])
  rintro ⟨b,rs,j⟩ ⟨hj,hb,hrs⟩
  change j.val ≤ 14 at hj
  change b.val.take 81 = block.val.take 81 at hb
  change Slh.bytes (rs.val.take (16*j.val)) = specRoots sig.val digest.val seed a j.val at hrs
  apply WP.spec_mono (body_fips sig digest b rs j seed a hlen (by rw [hb]; exact hp))
  intro r hr
  by_cases hlt : j.val < 14
  · simp only [hlt,ite_true] at hr
    obtain ⟨b',rs',k,rfl,hb',hrs',hk⟩ := hr
    constructor
    · refine ⟨by simp only; omega, hb'.trans hb, ?_⟩
      change Slh.bytes (rs'.val.take (16*k.val)) = specRoots sig.val digest.val seed a k.val
      rw [hk,hrs',hrs]
      simp [specRoots,List.range_succ,List.foldl_append]
    · simp only; omega
  · simp only [hlt,ite_false] at hr
    subst r
    have he : j.val = 14 := by omega
    refine ⟨hb,?_⟩
    have hl : rs.val.length = 224 := by scalar_tac
    have ht : rs.val.take 224 = rs.val := List.take_of_length_le (by omega)
    simpa only [he,show 16*14 = 224 from rfl,ht] using hrs

def compressionBlock (b roots : List U8) (tree : U64) (leaf : U32) : List U8 :=
  (Slh.Scratch.addressData b 0#u8 tree 4#u8 leaf).setSlice! 86 roots


omit hm in
theorem addressData_prefix (b : List U8) (tree : U64) (leaf : U32)
    (hb : b.length = 646) :
    Slh.bytes ((Slh.Scratch.addressData b 0#u8 tree 3#u8 leaf).take 81) =
      Slh.bytes (b.take 64) ++ Spec.toByte 0 1 ++ Spec.toByte tree.val 8 ++
        Spec.toByte 3 1 ++ Spec.toByte leaf.val 4 ++ [0,0,0] := by
  have h := congrArg (List.take 81) (Slh.Scratch.addressData_view b 0#u8 tree 3#u8 leaf hb)
  have ht : (core.num.U64.to_be_bytes tree).val.length = 8 := by scalar_tac
  have hl : (core.num.U32.to_be_bytes leaf).val.length = 4 := by scalar_tac
  have hraw : (Slh.Scratch.addressData b 0#u8 tree 3#u8 leaf).take 81 =
      b.take 64 ++ [0#u8] ++ (core.num.U64.to_be_bytes tree).val ++
        [3#u8] ++ (core.num.U32.to_be_bytes leaf).val ++ List.replicate 3 0#u8 := by
    simpa [List.take_take,List.take_append,hb,ht,hl,List.append_assoc,
      List.take_replicate,
      List.take_of_length_le (by omega : (core.num.U64.to_be_bytes tree).val.length ≤ 16),
      List.take_of_length_le (by omega : (core.num.U32.to_be_bytes leaf).val.length ≤ 7)] using h
  rw [hraw]
  simp only [Slh.bytes,List.map_append]
  rw [← Slh.Address.u64, ← Slh.Address.u32]
  rfl

omit hm in
theorem compression_input (b roots : List U8) (tree : U64) (leaf : U32)
    (hb : b.length = 646) (hr : roots.length = 224) :
    Slh.bytes ((compressionBlock b roots tree leaf).take 310) =
      Slh.bytes (b.take 64) ++ (Spec.Address.mk 0 tree.val 4 leaf.val 0 0).compressed ++
        Slh.bytes roots := by
  unfold compressionBlock
  rw [Slh.Scratch.take_setSlice_to _ _ 86 310 (by simp [hr]) (by simp [Slh.Scratch.addressData,hb])]
  rw [Slh.Scratch.addressData_view b 0#u8 tree 4#u8 leaf hb]
  have ba (xs ys : List U8) : Slh.bytes (xs++ys) = Slh.bytes xs ++ Slh.bytes ys := List.map_append
  have hz : Slh.bytes (List.replicate 8 0#u8) = Spec.toByte 0 4 ++ Spec.toByte 0 4 := by rfl
  simp only [ba,Slh.Address.u32,Slh.Address.u64,hz,Spec.Address.compressed,List.append_assoc]
  rfl

omit hm in
theorem addressData_seed (b : List U8) (layer kind : U8) (tree : U64) (leaf : U32) :
    (Slh.Scratch.addressData b layer tree kind leaf).take 64 = b.take 64 := by
  unfold Slh.Scratch.addressData
  rw [Slh.Scratch.take_setSlice_before _ _ 78 64 (by decide),
    Slh.Scratch.take_setSlice_before _ _ 74 64 (by decide),
    Slh.Scratch.take_set_before _ 73 64 _ (by decide),
    Slh.Scratch.take_setSlice_before _ _ 65 64 (by decide),
    Slh.Scratch.take_set_before _ 64 64 _ (by decide)]

/-- The actual public FORS computation implements the FIPS public-key reconstruction. -/
theorem fors_pk_fips (block : Array U8 646#usize) (sig : Slice U8)
    (digest : Array U8 32#usize) (tree : U64) (leaf : U32) (seed : Spec.Bytes)
    (hlen : sig.val.length = 2928)
    (hseed : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0) :
    basalt_slh.fors_pk block sig digest tree leaf ⦃ r =>
      Slh.bytes r.1.val = Spec.forsPkFromSig hm.sha256
        (Spec.slice (Slh.bytes sig.val) 16 2912) ((Slh.bytes digest.val).take 21) seed
        {tree := tree.val,kind := 3,keypair := leaf.val} ⦄ := by
  let a : Spec.Address := {tree := tree.val,kind := 3,keypair := leaf.val}
  obtain ⟨b,haddr,hb⟩ := Slh.Scratch.result_of_spec (Slh.Framing.address_spec block 0#u8 3#u8 tree leaf)
  change b.val = Slh.Scratch.addressData block.val 0#u8 tree 3#u8 leaf at hb
  have hp : Slh.bytes (b.val.take 81) = seed ++ List.replicate 48 0 ++
      Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
      Spec.toByte a.keypair 4 ++ [0,0,0] := by
    rw [hb,addressData_prefix block.val tree leaf (by scalar_tac),hseed]
  obtain ⟨⟨b2,rs⟩,hloop,hprefix,hroots⟩ := Slh.Scratch.result_of_spec
    (loop_fips b sig digest (Array.repeat 224#usize 0#u8) seed a (by omega) hp)
  have hs2 : Slh.bytes (b2.val.take 64) = seed ++ List.replicate 48 0 := by
    have he := congrArg (List.take 64) hprefix
    have he' : b2.val.take 64 = b.val.take 64 := by simpa [List.take_take] using he
    rw [he',hb,addressData_seed,hseed]
  have hinput := compression_input b2.val rs.val tree leaf (by scalar_tac) (by scalar_tac)
  rw [hs2,hroots] at hinput
  rw [forsPkFromSig_fold]
  change basalt_slh.fors_pk block sig digest tree leaf ⦃ r =>
    Slh.bytes r.1.val = Spec.tweak hm.sha256 seed
      (Spec.Address.mk 0 tree.val 4 leaf.val 0 0) (specRoots sig.val digest.val seed a 14) ⦄
  unfold basalt_slh.fors_pk
  simp only [haddr,hloop,bind_ok]
  have h78 : b2.val.take 78 = (Slh.Scratch.addressData block.val 0#u8 tree 3#u8 leaf).take 78 := by
    have h := congrArg (List.take 78) hprefix
    simpa only [List.take_take, Nat.min_eq_left (show 78 ≤ 81 by decide), hb] using h
  have hre := Slh.Scratch.reuseAddress_after_prefix78 block b2 0#u8 3#u8 4#u8 tree leaf h78
  let finish (block4 : Array U8 646#usize) := Aeneas.Std.bind
    (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) block4 { start := 86#usize, «end» := 310#usize })
    (Aeneas.Std.uncurry fun s2 back => do
    let s3 ← lift (Array.to_slice rs)
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
    let block5 := back s4
    let s5 ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) block5 { «end» := 310#usize }
    let a ← basalt_slh.hash.sha256 s5
    let a1 ← basalt_slh.truncate a
    .ok (a1, block5))
  have heq := congrArg (fun m => Aeneas.Std.bind m finish) hre
  simp only [Slh.Scratch.reuseAddress,finish,Bind.bind,Aeneas.Std.bind_assoc,
    Slh.Scratch.bind_pair,Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair] at heq
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [heq]
  step with Slh.Framing.address_spec as ⟨b3,hb3⟩
  change b3.val = Slh.Scratch.addressData b2.val 0#u8 tree 4#u8 leaf at hb3
  step*
  simp_all [Array.to_slice,List.slice,compressionBlock,Spec.tweak,
    Slh.Framing.bytes_roundtrip,Slh.bytes,List.map_map]
  change (List.map (fun b : UInt8 => b) _).take 16 = _
  exact congrArg (List.take 16) (List.map_id' _)

end Slh.Forest
