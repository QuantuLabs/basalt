import Slh.Scratch
set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Chain
variable [HashModel]
open Slh.Scratch (Block digestBytes chainRound chain_body_content take_setSlice_exact)

omit [HashModel] in
def addressStem (a : Spec.Address) : List UInt8 :=
  Spec.toByte a.layer 1 ++ Spec.toByte a.tree 8 ++ Spec.toByte a.kind 1 ++
    Spec.toByte a.keypair 4 ++ Spec.toByte a.height 4

omit [HashModel] in
@[simp] theorem toByte_length (x n : Nat) : (Spec.toByte x n).length = n := by
  simp [Spec.toByte, Sha256.be]

omit [HashModel] in
@[simp] theorem stem_length (a : Spec.Address) : (addressStem a).length = 18 := by
  simp [addressStem]

omit [HashModel] in
theorem counter_bytes (j : Nat) (hj : j < 256) :
    Spec.toByte j 4 = [0,0,0,UInt8.ofNat j] := by
  have h1 : j / 256 = 0 := Nat.div_eq_of_lt hj
  have h2 : j / 65536 = 0 := Nat.div_eq_of_lt (by omega)
  have h3 : j / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
  simp [Spec.toByte, Sha256.be, List.range_succ, h1, h2, h3, Nat.mod_eq_of_lt hj]

omit [HashModel] in
theorem compressed_counter (a : Spec.Address) (j : Nat) (hj : j < 256) :
    ({ a with index := j } : Spec.Address).compressed =
      addressStem a ++ [0,0,0,UInt8.ofNat j] := by
  simp only [Spec.Address.compressed, addressStem, counter_bytes j hj]

omit [HashModel] in
def chainPrefix (seed : List UInt8) (a : Spec.Address) : List UInt8 :=
  seed ++ List.replicate 48 0 ++ addressStem a ++ [0,0,0]

omit [HashModel] in
@[simp] theorem chainPrefix_length (seed : List UInt8) (a : Spec.Address)
    (hs : seed.length = 16) : (chainPrefix seed a).length = 85 := by
  simp [chainPrefix, hs]

omit [HashModel] in
theorem cast_byte (s : Usize) :
    UInt8.ofBitVec (UScalar.cast .U8 s).bv = UInt8.ofNat s.val := by
  apply UInt8.toNat_inj.1
  change (UScalar.cast .U8 s).val = s.val % 256
  simp [UScalar.cast_val_eq, U8.size, U8.numBits]

theorem round_view (b : Block) (s : Usize) :
    Slh.bytes ((chainRound b.val s).take 102) =
      (Slh.bytes ((b.val.set 85 (UScalar.cast .U8 s)).take 86)) ++
      (HashModel.sha256 (Slh.bytes ((b.val.set 85 (UScalar.cast .U8 s)).take 102))).toList.take 16 := by
  have hl (xs : List U8) : ((digestBytes xs).take 16).length = 16 := by
    simp [digestBytes]
  have hv := take_setSlice_exact (b.val.set 85 (UScalar.cast .U8 s))
    ((digestBytes ((b.val.set 85 (UScalar.cast .U8 s)).take 102)).take 16) 86
    (by simp [hl])
  simp only [hl] at hv
  change Slh.bytes (((b.val.set 85 (UScalar.cast .U8 s)).setSlice! 86
    ((digestBytes ((b.val.set 85 (UScalar.cast .U8 s)).take 102)).take 16)).take 102) = _
  rw [hv]
  have hd (xs : List U8) : Slh.bytes (digestBytes xs) =
      (HashModel.sha256 (Slh.bytes xs)).toList := Slh.Framing.bytes_roundtrip _
  simp only [Slh.bytes, List.map_append]
  congr 1
  simpa only [Slh.bytes, List.map_take] using
    congrArg (List.take 16) (hd ((b.val.set 85 (UScalar.cast .U8 s)).take 102))

-- The counter byte in the input may be arbitrary: the round overwrites it.
theorem round_semantic (b : Block) (s : Usize) (seed node : List UInt8)
    (a : Spec.Address) (c : UInt8) (hs : seed.length = 16)
    (_hn : node.length = 16) (hj : s.val < 15)
    (hb : Slh.bytes (b.val.take 102) = chainPrefix seed a ++ [c] ++ node) :
    Slh.bytes ((chainRound b.val s).take 102) =
      chainPrefix seed a ++ [UInt8.ofNat s.val] ++
        Spec.tweak HashModel.sha256 seed { a with index := s.val } node := by
  have hp := chainPrefix_length seed a hs
  have indexed : Slh.bytes ((b.val.set 85 (UScalar.cast .U8 s)).take 102) =
      chainPrefix seed a ++ [UInt8.ofNat s.val] ++ node := by
    simp only [List.take_set, Slh.bytes, List.map_set] at *
    rw [hb, List.append_assoc, List.set_append_right _ _ (by omega)]
    simp only [hp, Nat.sub_self, List.cons_append, List.nil_append, List.set_cons_zero]
    rw [cast_byte]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have front : Slh.bytes ((b.val.set 85 (UScalar.cast .U8 s)).take 86) =
      chainPrefix seed a ++ [UInt8.ofNat s.val] := by
    have H := congrArg (List.take 86) indexed
    simpa [Slh.bytes, List.take_take, List.take_append, hp, List.take_of_length_le (show (chainPrefix seed a).length ≤ 86 by omega)] using H
  rw [round_view, front, indexed]
  simp only [Spec.tweak, compressed_counter a s.val (by omega), chainPrefix,
    List.append_assoc, List.cons_append, List.nil_append]

omit [HashModel] in
theorem chain_step (sha : Spec.SHA256) (node seed : List UInt8)
    (a : Spec.Address) (i n : Nat) :
    Spec.chain sha node i (n+1) seed a =
      Spec.chain sha (Spec.tweak sha seed { a with index := i } node) (i+1) n seed a := by
  simp [Spec.chain, List.range_succ_eq_map, List.foldl_map,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem chain_body_semantic (b : Block) (s : Usize) (seed node : List UInt8)
    (a : Spec.Address) (c : UInt8) (hs : seed.length = 16)
    (hn : node.length = 16) (hj : s.val < 15)
    (hb : Slh.bytes (b.val.take 102) = chainPrefix seed a ++ [c] ++ node) :
    basalt_slh.chain_loop.body b s ⦃ r =>
      ∃ b' t, r = .cont (b',t) ∧ t.val = s.val+1 ∧
        Slh.bytes (b'.val.take 102) = chainPrefix seed a ++ [UInt8.ofNat s.val] ++
          Spec.tweak HashModel.sha256 seed { a with index := s.val } node ⦄ := by
  apply WP.spec_mono (chain_body_content b s)
  intro r hr
  simp only [hj, ↓reduceIte] at hr
  obtain ⟨b', t, rfl, hv, ht⟩ := hr
  exact ⟨b', t, rfl, ht, by rw [hv]; exact round_semantic b s seed node a c hs hn hj hb⟩

theorem chain_content (b : Block) (s : Usize) (seed node : List UInt8)
    (a : Spec.Address) (c : UInt8) (hs : seed.length = 16)
    (hn : node.length = 16) (hi : s.val ≤ 15)
    (hb : Slh.bytes (b.val.take 102) = chainPrefix seed a ++ [c] ++ node) :
    basalt_slh.chain b s ⦃ r => ∃ c', Slh.bytes (r.val.take 102) =
      chainPrefix seed a ++ [c'] ++ Spec.chain HashModel.sha256 node s.val (15-s.val) seed a ⦄ := by
  let target := Spec.chain HashModel.sha256 node s.val (15-s.val) seed a
  unfold basalt_slh.chain basalt_slh.chain_loop
  refine loop.spec_decr_nat (fun p : Block × Usize => 15-p.2.val)
    (fun p : Block × Usize => p.2.val ≤ 15 ∧ ∃ c' n, n.length = 16 ∧
      Slh.bytes (p.1.val.take 102) = chainPrefix seed a ++ [c'] ++ n ∧
      Spec.chain HashModel.sha256 n p.2.val (15-p.2.val) seed a = target)
    (fun r : Block => ∃ c', Slh.bytes (r.val.take 102) = chainPrefix seed a ++ [c'] ++ target)
    (fun p : Block × Usize => basalt_slh.chain_loop.body p.1 p.2) (b,s) ?_ ?_
  swap
  · exact ⟨hi, c, node, hn, hb, rfl⟩
  rintro ⟨bb,t⟩ ⟨ht,c',n,hn',hv,he⟩
  simp only at ht hv he
  apply WP.spec_mono (chain_body_content bb t)
  intro r hr
  by_cases hj : t.val < 15
  · simp only [hj, ↓reduceIte] at hr
    obtain ⟨bb',t',rfl,hbb,htt⟩ := hr
    have hround := round_semantic bb t seed n a c' hs hn' hj hv
    have hrec : Spec.chain HashModel.sha256 n t.val (15-t.val) seed a =
        Spec.chain HashModel.sha256
          (Spec.tweak HashModel.sha256 seed { a with index := t.val } n)
          (t.val+1) (15-(t.val+1)) seed a := by
      conv_lhs => arg 4; rw [show 15-t.val = (15-(t.val+1))+1 by omega]
      exact chain_step _ _ _ _ _ _
    simp only
    constructor
    · refine ⟨by omega, UInt8.ofNat t.val,
        Spec.tweak HashModel.sha256 seed { a with index := t.val } n, ?_, ?_, ?_⟩
      · simp [Spec.tweak]
      · rw [hbb]; exact hround
      · rw [htt]; exact hrec.symm.trans he
    · omega
  · simp only [hj, ↓reduceIte] at hr
    subst r
    have ht15 : t.val = 15 := by omega
    have hnt : n = target := by simpa [ht15, Spec.chain] using he
    exact ⟨c', by simpa only [hnt] using hv⟩

theorem chain_spec (b : Block) (s : Usize) (seed node : List UInt8)
    (a : Spec.Address) (c : UInt8) (hs : seed.length = 16)
    (hn : node.length = 16) (hi : s.val ≤ 15)
    (hb : Slh.bytes (b.val.take 102) = chainPrefix seed a ++ [c] ++ node) :
    basalt_slh.chain b s ⦃ r => Slh.bytes ((r.val.drop 86).take 16) =
      Spec.chain HashModel.sha256 node s.val (15-s.val) seed a ⦄ := by
  apply WP.spec_mono (chain_content b s seed node a c hs hn hi hb)
  intro r hr
  obtain ⟨c', hv⟩ := hr
  have H := congrArg (List.drop 86) hv
  have hp : (chainPrefix seed a ++ [c']).length = 86 := by
    simp [chainPrefix_length seed a hs]
  rw [← hp, List.drop_append_length] at H
  simpa only [Slh.bytes, List.map_take, List.map_drop, List.drop_take, hp] using H

omit [HashModel] in
theorem initial_view (seed node : List UInt8) (a : Spec.Address) (ha : a.index < 256) :
    seed ++ List.replicate 48 0 ++ a.compressed ++ node =
      chainPrefix seed a ++ [UInt8.ofNat a.index] ++ node := by
  have h := compressed_counter a a.index ha
  have eta : ({ a with index := a.index } : Spec.Address) = a := by cases a; rfl
  rw [eta] at h
  rw [h]
  simp only [chainPrefix, List.append_assoc, List.cons_append, List.nil_append]

theorem chain_fips (b : Block) (s : Usize) (seed node : List UInt8)
    (a : Spec.Address) (hs : seed.length = 16) (hn : node.length = 16)
    (hi : s.val ≤ 15) (ha : a.index < 256)
    (hb : Slh.bytes (b.val.take 102) =
      seed ++ List.replicate 48 0 ++ a.compressed ++ node) :
    basalt_slh.chain b s ⦃ r => Slh.bytes ((r.val.drop 86).take 16) =
      Spec.chain HashModel.sha256 node s.val (15-s.val) seed a ⦄ := by
  apply chain_spec b s seed node a (UInt8.ofNat a.index) hs hn hi
  rw [hb, initial_view seed node a ha]


end Slh.Chain
