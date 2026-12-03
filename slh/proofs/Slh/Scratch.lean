import Slh.Trees
import Slh.Framing

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Scratch
variable [HashModel]

abbrev Block := Aeneas.Std.Array U8 646#usize

def digestBytes (input : List U8) : List U8 :=
  (HashModel.sha256 (Slh.bytes input)).toList.map (fun b => (⟨b.toBitVec⟩ : U8))

def chainRound (block : List U8) (step : Usize) : List U8 :=
  let indexed := block.set 85 (UScalar.cast .U8 step)
  indexed.setSlice! 86 ((digestBytes (indexed.take 102)).take 16)

theorem chain_body_content (block : Block) (s : Usize) :
    basalt_slh.chain_loop.body block s ⦃ r =>
      if s.val < 15 then ∃ b t, r = .cont (b,t) ∧
        b.val = chainRound block.val s ∧ t.val = s.val + 1
      else r = .done block ⦄ := by
  unfold basalt_slh.chain_loop.body
  split
  · rename_i h
    have hs : s.val < 15 := by scalar_tac
    simp only [hs, ↓reduceIte]
    step*
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp_all [chainRound, digestBytes, Array.to_slice, List.slice]
    · scalar_tac
  · rename_i h
    have hs : ¬s.val < 15 := by scalar_tac
    simp [hs]

omit [HashModel] in
theorem take_setSlice_before (xs ys : List U8) (i k : Nat) (hk : k ≤ i) :
    (xs.setSlice! i ys).take k = xs.take k := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_take]
  apply List.getElem_setSlice!_prefix
  simp only [List.length_take, List.length_setSlice!] at hj
  omega

omit [HashModel] in
theorem take_set_before (xs : List U8) (i k : Nat) (a : U8) (hk : k ≤ i) :
    (xs.set i a).take k = xs.take k := by
  rw [List.take_set]
  apply List.set_eq_of_length_le
  simp only [List.length_take]
  omega

theorem chainRound_prefix (xs : List U8) (s : Usize) (k : Nat) (hk : k ≤ 85) :
    (chainRound xs s).take k = xs.take k := by
  unfold chainRound
  rw [take_setSlice_before _ _ _ _ (by omega), take_set_before _ _ _ _ hk]

theorem chain_prefix (block : Block) (s : Usize) (k : Nat) (hk : k ≤ 85) :
    basalt_slh.chain block s ⦃ r => r.val.take k = block.val.take k ⦄ := by
  unfold basalt_slh.chain basalt_slh.chain_loop
  apply loop.spec_decr_nat (fun p : Block × Usize => 15 - p.2.val)
    (fun p : Block × Usize => p.1.val.take k = block.val.take k)
    (fun r : Block => r.val.take k = block.val.take k) _ _ ?_ rfl
  rintro ⟨b,t⟩ h
  apply WP.spec_mono (chain_body_content b t)
  intro r hr
  by_cases ht : t.val < 15
  · simp only [ht, ↓reduceIte] at hr
    obtain ⟨b', t', rfl, hb, he⟩ := hr
    exact ⟨by simpa only [hb, chainRound_prefix _ _ _ hk] using h, by simp only at *; omega⟩
  · simp only [ht, ↓reduceIte] at hr
    subst r
    exact h

omit [HashModel] in
theorem take_setSlice_exact (xs ys : List U8) (i : Nat)
    (h : i + ys.length ≤ xs.length) :
    (xs.setSlice! i ys).take (i + ys.length) = xs.take i ++ ys := by
  have hi : i ≤ xs.length := by omega
  have ht : ys.length ≤ xs.length - i := by omega
  simp only [List.setSlice!, Nat.min_eq_left ht, List.take_length]
  apply List.take_left'
  simp only [List.length_append, List.length_take, Nat.min_eq_left hi]

@[simp] theorem digestBytes_length (xs : List U8) : (digestBytes xs).length = 32 := by
  simp [digestBytes]

theorem chainRound_footprint (xs ys : List U8) (s : Usize)
    (hx : xs.length = 646) (hy : ys.length = 646)
    (he : xs.take 102 = ys.take 102) :
    (chainRound xs s).take 102 = (chainRound ys s).take 102 := by
  have hindexed : (xs.set 85 (UScalar.cast .U8 s)).take 102 =
      (ys.set 85 (UScalar.cast .U8 s)).take 102 := by
    simpa only [List.take_set] using congrArg (fun l => l.set 85 (UScalar.cast .U8 s)) he
  have h86 : (xs.set 85 (UScalar.cast .U8 s)).take 86 =
      (ys.set 85 (UScalar.cast .U8 s)).take 86 := by
    simpa only [List.take_take, Nat.min_eq_left (show 86 ≤ 102 by omega)] using
      congrArg (List.take 86) hindexed
  have hl (zs : List U8) : ((digestBytes zs).take 16).length = 16 := by simp
  have view (zs : List U8) (hz : zs.length = 646) :
      (chainRound zs s).take 102 = (zs.set 85 (UScalar.cast .U8 s)).take 86 ++
        (digestBytes ((zs.set 85 (UScalar.cast .U8 s)).take 102)).take 16 := by
    simpa only [chainRound, hl] using
      take_setSlice_exact (zs.set 85 (UScalar.cast .U8 s))
        ((digestBytes ((zs.set 85 (UScalar.cast .U8 s)).take 102)).take 16) 86
        (by simp [hz])
  rw [view xs hx, view ys hy, hindexed, h86]

omit [HashModel] in
theorem result_of_spec {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
  cases m using Result.cases <;> simp_all

theorem chain_unroll (b : Block) (s : Usize) :
    basalt_slh.chain b s = (do
      let r ← basalt_slh.chain_loop.body b s
      match r with
      | .cont (b',s') => basalt_slh.chain b' s'
      | .done b' => .ok b') := by
  unfold basalt_slh.chain basalt_slh.chain_loop
  conv_lhs => unfold loop
  congr 1
  funext r
  cases r with
  | done p => rfl
  | cont p => cases p; rfl

theorem chain_footprint (b c : Block) (s : Usize)
    (he : b.val.take 102 = c.val.take 102) :
    ∃ b' c', basalt_slh.chain b s = .ok b' ∧ basalt_slh.chain c s = .ok c' ∧
      b'.val.take 102 = c'.val.take 102 := by
  suffices ∀ n (b c : Block) (s : Usize), 15 - s.val = n →
      b.val.take 102 = c.val.take 102 →
      ∃ b' c', basalt_slh.chain b s = .ok b' ∧ basalt_slh.chain c s = .ok c' ∧
        b'.val.take 102 = c'.val.take 102 by
    exact this _ b c s rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b c s hm he
    obtain ⟨rb, erb, hb⟩ := result_of_spec (chain_body_content b s)
    obtain ⟨rc, erc, hc⟩ := result_of_spec (chain_body_content c s)
    by_cases hs : s.val < 15
    · simp only [hs, ↓reduceIte] at hb hc
      obtain ⟨b1, s1, rfl, hb1, hs1⟩ := hb
      obtain ⟨c1, s2, rfl, hc1, hs2⟩ := hc
      have hs12 : s1 = s2 := by scalar_tac
      subst s2
      have he1 : b1.val.take 102 = c1.val.take 102 := by
        rw [hb1, hc1]
        exact chainRound_footprint _ _ _ (by scalar_tac) (by scalar_tac) he
      obtain ⟨bo, co, hbo, hco, hout⟩ :=
        ih (15 - s1.val) (by omega) b1 c1 s1 rfl he1
      refine ⟨bo, co, ?_, ?_, hout⟩
      · rw [chain_unroll, erb, Aeneas.Std.bind_ok]
        exact hbo
      · rw [chain_unroll, erc, Aeneas.Std.bind_ok]
        exact hco
    · simp only [hs, ↓reduceIte] at hb hc
      subst rb
      subst rc
      refine ⟨b, c, ?_, ?_, he⟩
      · rw [chain_unroll, erb, Aeneas.Std.bind_ok]
      · rw [chain_unroll, erc, Aeneas.Std.bind_ok]

@[step] theorem chain_seed (block : Block) (s : Usize) :
    basalt_slh.chain block s ⦃ r => r.val.take 64 = block.val.take 64 ⦄ :=
  chain_prefix block s 64 (by omega)

omit [HashModel] in
@[step] theorem address_prefix (block : Block) (layer kind : U8) (tree : U64) (leaf : U32) :
    basalt_slh.address block layer tree kind leaf ⦃ r => r.val.take 64 = block.val.take 64 ⦄ := by
  apply WP.spec_mono (Slh.Framing.address_spec block layer kind tree leaf)
  intro r hr
  rw [hr]
  simp (disch := omega) only [take_setSlice_before, take_set_before]

theorem xmss_body_prefix (sig : Slice U8) (lengths : Aeneas.Std.Array U8 35#usize)
    (block : Block) (endpoints : Aeneas.Std.Array U8 560#usize) (i : Usize)
    (hlen : 560 ≤ sig.val.length) :
    basalt_slh.xmss_pk_loop.body sig lengths block endpoints i ⦃ r =>
      match r with
      | .done p => p.1.val.take 64 = block.val.take 64
      | .cont p => p.1.val.take 64 = block.val.take 64 ∧
          i.val < 35 ∧ p.2.2.val = i.val + 1 ⦄ := by
  unfold basalt_slh.xmss_pk_loop.body
  split
  · step*
    simp_all [Array.to_slice]
    simp (disch := omega) only [take_setSlice_before, take_set_before]
    scalar_tac
  · simp

@[step] theorem xmss_loop_prefix (block : Block) (sig : Slice U8)
    (lengths : Aeneas.Std.Array U8 35#usize) (endpoints : Aeneas.Std.Array U8 560#usize)
    (i : Usize) (hlen : 560 ≤ sig.val.length) :
    basalt_slh.xmss_pk_loop block sig lengths endpoints i ⦃ r =>
      r.1.val.take 64 = block.val.take 64 ⦄ := by
  unfold basalt_slh.xmss_pk_loop
  apply loop.spec_decr_nat
    (fun p : Block × Aeneas.Std.Array U8 560#usize × Usize => 35 - p.2.2.val)
    (fun p : Block × Aeneas.Std.Array U8 560#usize × Usize => p.1.val.take 64 = block.val.take 64)
    (fun p : Block × Aeneas.Std.Array U8 560#usize => p.1.val.take 64 = block.val.take 64)
    _ _ ?_ rfl
  rintro ⟨b, es, j⟩ h
  apply WP.spec_mono (xmss_body_prefix sig lengths b es j hlen)
  intro r hr
  cases r with
  | done p => exact hr.trans h
  | cont p =>
    exact ⟨hr.1.trans h, by obtain ⟨_, hj, he⟩ := hr; simp only at *; omega⟩

theorem ascend_body_prefix (path : Slice U8) (height j : Usize)
    (block : Block) (node : Aeneas.Std.Array U8 16#usize) (index : U32)
    (hlen : height.val * 16 ≤ path.val.length) (hheight : height.val ≤ 255) :
    basalt_slh.ascend_loop.body path height block node index j ⦃ r =>
      match r with
      | .done p => p.2.val.take 64 = block.val.take 64
      | .cont p => p.1.val.take 64 = block.val.take 64 ∧
          j.val < height.val ∧ p.2.2.2.val = j.val + 1 ⦄ := by
  unfold basalt_slh.ascend_loop.body
  split
  · step*
    split <;> step*
    all_goals repeat (rcases x with ⟨s, back⟩; step*)
    all_goals try (simp only [Array.length_to_slice]; change (118 : Nat) ≤ 646; omega)
    all_goals simp_all [Array.to_slice]
    all_goals simp (disch := omega) only [take_setSlice_before, take_set_before]
  · simp

@[step] theorem ascend_prefix (block : Block) (node : Aeneas.Std.Array U8 16#usize)
    (path : Slice U8) (index : U32) (height : Usize)
    (hlen : height.val * 16 ≤ path.val.length) (hheight : height.val ≤ 255) :
    basalt_slh.ascend block node path index height ⦃ r =>
      r.2.val.take 64 = block.val.take 64 ⦄ := by
  unfold basalt_slh.ascend basalt_slh.ascend_loop
  apply loop.spec_decr_nat
    (fun p : Block × Aeneas.Std.Array U8 16#usize × U32 × Usize => height.val - p.2.2.2.val)
    (fun p : Block × Aeneas.Std.Array U8 16#usize × U32 × Usize => p.1.val.take 64 = block.val.take 64)
    (fun p : Aeneas.Std.Array U8 16#usize × Block => p.2.val.take 64 = block.val.take 64)
    _ _ ?_ rfl
  rintro ⟨b, n, ix, j⟩ h
  apply WP.spec_mono (ascend_body_prefix path height j b n ix hlen hheight)
  intro r hr
  cases r with
  | done p => exact hr.trans h
  | cont p => exact ⟨hr.1.trans h, by obtain ⟨_, hj, he⟩ := hr; simp only at *; omega⟩

@[step] theorem xmss_pk_prefix (block : Block) (sig : Slice U8)
    (message : Aeneas.Std.Array U8 16#usize) (layer : U8) (tree : U64) (leaf : U32)
    (hlen : 704 ≤ sig.val.length) :
    basalt_slh.xmss_pk block sig message layer tree leaf ⦃ r =>
      r.2.val.take 64 = block.val.take 64 ⦄ := by
  unfold basalt_slh.xmss_pk
  step*
  simp_all [Array.to_slice]
  simp (disch := omega) only [take_setSlice_before, take_set_before]
  assumption

omit [HashModel] in
theorem take_set_end (xs : List U8) (i : Nat) (a : U8) (hi : i < xs.length) :
    (xs.set i a).take (i+1) = xs.take i ++ [a] := by
  induction i generalizing xs with
  | zero => cases xs <;> simp_all
  | succ i ih =>
    cases xs with
    | nil => simp_all
    | cons x xs =>
      simpa using congrArg (List.cons x) (ih xs (by simpa using hi))

omit [HashModel] in
theorem take_setSlice_to (xs ys : List U8) (i e : Nat)
    (he : i + ys.length = e) (hfit : e ≤ xs.length) :
    (xs.setSlice! i ys).take e = xs.take i ++ ys := by
  subst e
  exact take_setSlice_exact xs ys i hfit

omit [HashModel] in
def addressData (xs : List U8) (layer : U8) (tree : U64) (kind : U8) (leaf : U32) : List U8 :=
  (((xs.set 64 layer).setSlice! 65 (core.num.U64.to_be_bytes tree).val).set 73 kind |>.setSlice! 74
    (core.num.U32.to_be_bytes leaf).val).setSlice! 78 (List.replicate 8 0#u8)

omit [HashModel] in
theorem addressData_view (xs : List U8) (layer : U8) (tree : U64) (kind : U8) (leaf : U32)
    (hx : xs.length = 646) :
    (addressData xs layer tree kind leaf).take 86 =
      (((xs.take 64 ++ [layer]) ++ (core.num.U64.to_be_bytes tree).val) ++ [kind]) ++
        (core.num.U32.to_be_bytes leaf).val ++ List.replicate 8 0#u8 := by
  unfold addressData
  rw [take_setSlice_to _ _ 78 86 (by simp) (by simp [hx])]
  rw [take_setSlice_to _ _ 74 78 (by scalar_tac) (by simp [hx])]
  rw [show (74 : Nat) = 73 + 1 from rfl, take_set_end _ _ _ (by simp [hx])]
  rw [take_setSlice_to _ _ 65 73 (by scalar_tac) (by simp [hx])]
  rw [show (65 : Nat) = 64 + 1 from rfl, take_set_end _ _ _ (by simp [hx])]

omit [HashModel] in
theorem address_footprint (b c : Block) (layer : U8) (tree : U64) (kind : U8) (leaf : U32)
    (he : b.val.take 64 = c.val.take 64) :
    ∃ b' c', basalt_slh.address b layer tree kind leaf = .ok b' ∧
      basalt_slh.address c layer tree kind leaf = .ok c' ∧
      b'.val.take 86 = c'.val.take 86 := by
  obtain ⟨b', hb, hbv⟩ := result_of_spec (Slh.Framing.address_spec b layer kind tree leaf)
  obtain ⟨c', hc, hcv⟩ := result_of_spec (Slh.Framing.address_spec c layer kind tree leaf)
  refine ⟨b', c', hb, hc, ?_⟩
  change b'.val = addressData b.val layer tree kind leaf at hbv
  change c'.val = addressData c.val layer tree kind leaf at hcv
  rw [hbv, hcv, addressData_view _ _ _ _ _ (by scalar_tac),
    addressData_view _ _ _ _ _ (by scalar_tac), he]

theorem chain_footprint_results (b c bo co : Block) (s : Usize)
    (he : b.val.take 102 = c.val.take 102)
    (hb : basalt_slh.chain b s = .ok bo) (hc : basalt_slh.chain c s = .ok co) :
    bo.val.take 102 = co.val.take 102 := by
  obtain ⟨b', c', hb', hc', he'⟩ := chain_footprint b c s he
  have eb : b' = bo := by simpa [hb] using hb'.symm
  have ec : c' = co := by simpa [hc] using hc'.symm
  simpa [eb, ec] using he'

@[step] theorem chain_record (b : Block) (s : Usize) :
    basalt_slh.chain b s ⦃ r => basalt_slh.chain b s = .ok r ⦄ := by
  obtain ⟨r, hr, _⟩ := result_of_spec (Slh.Paths.chain_total b s)
  simp [hr]

omit [HashModel] in
def wotsInput (block : List U8) (sig : Slice U8) (i : Usize) : List U8 :=
  (block.set 81 (UScalar.cast .U8 i)).setSlice! 86 ((sig.val.drop (i.val * 16)).take 16)

theorem xmss_body_content (sig : Slice U8) (lengths : Aeneas.Std.Array U8 35#usize)
    (block : Block) (endpoints : Aeneas.Std.Array U8 560#usize) (i : Usize)
    (hlen : 560 ≤ sig.val.length) :
    basalt_slh.xmss_pk_loop.body sig lengths block endpoints i ⦃ r =>
      if i.val < 35 then ∃ (pre : Block) (s : Usize) (b : Block)
          (es : Aeneas.Std.Array U8 560#usize) (j : Usize),
        pre.val = wotsInput block.val sig i ∧ s.val = (lengths.val[i.val]!).val ∧
        basalt_slh.chain pre s = .ok b ∧
        es.val = endpoints.val.setSlice! (i.val * 16) ((b.val.drop 86).take 16) ∧
        j.val = i.val + 1 ∧ r = .cont (b, es, j)
      else r = .done (block, endpoints) ⦄ := by
  unfold basalt_slh.xmss_pk_loop.body
  split
  · rename_i h
    have hi : i.val < 35 := by scalar_tac
    simp only [hi, ↓reduceIte]
    step*
    refine ⟨index_mut_back s2, i4, _, _, _, ?_, ?_, block3_post, ?_, ?_, rfl⟩
    all_goals simp_all [wotsInput, Array.to_slice, List.slice]
  · rename_i h
    have hi : ¬ i.val < 35 := by scalar_tac
    simp [hi]

omit [HashModel] in
theorem slice_of_take_eq (xs ys : List U8) (n i len : Nat)
    (he : xs.take n = ys.take n) (hfit : i + len ≤ n) :
    (xs.drop i).take len = (ys.drop i).take len := by
  have h := congrArg (fun l : List U8 => (l.drop i).take len) he
  simpa only [List.drop_take, List.take_take, Nat.min_eq_left (show len ≤ n-i by omega)] using h

omit [HashModel] in
theorem wotsInput_footprint (b c : Block) (sig : Slice U8) (i : Usize)
    (hlen : 560 ≤ sig.val.length) (hi : i.val < 35)
    (he : b.val.take 86 = c.val.take 86) :
    (wotsInput b.val sig i).take 102 = (wotsInput c.val sig i).take 102 := by
  have hslice : ((sig.val.drop (i.val * 16)).take 16).length = 16 := by
    simp only [List.length_take, List.length_drop]
    omega
  have view (xs : Block) : (wotsInput xs.val sig i).take 102 =
      (xs.val.set 81 (UScalar.cast .U8 i)).take 86 ++ ((sig.val.drop (i.val * 16)).take 16) := by
    exact take_setSlice_to _ _ 86 102 (by omega) (by scalar_tac)
  rw [view b, view c, List.take_set, List.take_set, he]

theorem xmss_body_footprint (b c : Block) (sig : Slice U8)
    (lengths : Aeneas.Std.Array U8 35#usize) (es : Aeneas.Std.Array U8 560#usize) (i : Usize)
    (hlen : 560 ≤ sig.val.length) (he : b.val.take 86 = c.val.take 86) :
    ∃ rb rc, basalt_slh.xmss_pk_loop.body sig lengths b es i = .ok rb ∧
      basalt_slh.xmss_pk_loop.body sig lengths c es i = .ok rc ∧
      (match rb, rc with
       | .done (b',es'), .done (c',fs') => b'.val.take 86 = c'.val.take 86 ∧ es' = fs'
       | .cont (b',es',j), .cont (c',fs',k) =>
           b'.val.take 86 = c'.val.take 86 ∧ es' = fs' ∧ j = k ∧ j.val = i.val+1 ∧ i.val < 35
       | _, _ => False) := by
  obtain ⟨rb, erb, hb⟩ := result_of_spec (xmss_body_content sig lengths b es i hlen)
  obtain ⟨rc, erc, hc⟩ := result_of_spec (xmss_body_content sig lengths c es i hlen)
  refine ⟨rb, rc, erb, erc, ?_⟩
  by_cases hi : i.val < 35
  · simp only [hi, ↓reduceIte] at hb hc
    obtain ⟨pb, sb, bo, eb, jb, hpb, hsb, hcb, heb, hjb, rfl⟩ := hb
    obtain ⟨pc, sc, co, ec, jc, hpc, hsc, hcc, hec, hjc, rfl⟩ := hc
    have hs : sb = sc := by scalar_tac
    subst sc
    have hpre : pb.val.take 102 = pc.val.take 102 := by
      rw [hpb, hpc]
      exact wotsInput_footprint b c sig i hlen hi he
    have hout := chain_footprint_results pb pc bo co sb hpre hcb hcc
    have h86 : bo.val.take 86 = co.val.take 86 := by
      simpa only [List.take_take, Nat.min_eq_left (show 86 ≤ 102 by omega)] using
        congrArg (List.take 86) hout
    have hend : eb = ec := by
      apply (Aeneas.Std.Array.eq_iff _ _).mpr
      rw [heb, hec, slice_of_take_eq _ _ 102 86 16 hout (by omega)]
    exact ⟨h86, hend, by scalar_tac, hjb, hi⟩
  · simp only [hi, ↓reduceIte] at hb hc
    subst rb
    subst rc
    exact ⟨he, rfl⟩

theorem xmss_loop_unroll (b : Block) (sig : Slice U8)
    (lengths : Aeneas.Std.Array U8 35#usize) (es : Aeneas.Std.Array U8 560#usize) (i : Usize) :
    basalt_slh.xmss_pk_loop b sig lengths es i = (do
      let r ← basalt_slh.xmss_pk_loop.body sig lengths b es i
      match r with
      | .cont (b',es',j) => basalt_slh.xmss_pk_loop b' sig lengths es' j
      | .done p => .ok p) := by
  unfold basalt_slh.xmss_pk_loop
  conv_lhs => unfold loop
  congr 1
  funext r
  cases r with
  | done p => rfl
  | cont p => rcases p with ⟨b, es, j⟩; rfl

theorem xmss_loop_footprint (b c : Block) (sig : Slice U8)
    (lengths : Aeneas.Std.Array U8 35#usize) (es : Aeneas.Std.Array U8 560#usize) (i : Usize)
    (hlen : 560 ≤ sig.val.length) (he : b.val.take 86 = c.val.take 86) :
    ∃ bo co endpoints, basalt_slh.xmss_pk_loop b sig lengths es i = .ok (bo,endpoints) ∧
      basalt_slh.xmss_pk_loop c sig lengths es i = .ok (co,endpoints) ∧
      bo.val.take 86 = co.val.take 86 := by
  suffices ∀ n (b c : Block) (es : Aeneas.Std.Array U8 560#usize) (i : Usize),
      35 - i.val = n → b.val.take 86 = c.val.take 86 →
      ∃ bo co endpoints, basalt_slh.xmss_pk_loop b sig lengths es i = .ok (bo,endpoints) ∧
        basalt_slh.xmss_pk_loop c sig lengths es i = .ok (co,endpoints) ∧
        bo.val.take 86 = co.val.take 86 by
    exact this _ b c es i rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b c es i hm he
    obtain ⟨rb, rc, erb, erc, hr⟩ := xmss_body_footprint b c sig lengths es i hlen he
    cases rb with
    | done p =>
      cases rc with
      | cont q => contradiction
      | done q =>
        obtain ⟨bo,eb⟩ := p
        obtain ⟨co,ec⟩ := q
        obtain ⟨he', rfl⟩ := hr
        refine ⟨bo, co, eb, ?_, ?_, he'⟩
        · rw [xmss_loop_unroll, erb, Aeneas.Std.bind_ok]
        · rw [xmss_loop_unroll, erc, Aeneas.Std.bind_ok]
    | cont p =>
      cases rc with
      | done q => contradiction
      | cont q =>
        obtain ⟨b1,e1,j⟩ := p
        obtain ⟨c1,e2,k⟩ := q
        obtain ⟨he', rfl, rfl, hj, hi⟩ := hr
        obtain ⟨bo,co,endpoints,hbo,hco,hout⟩ :=
          ih (35-j.val) (by omega) b1 c1 e1 j rfl he'
        refine ⟨bo,co,endpoints,?_,?_,hout⟩
        · rw [xmss_loop_unroll, erb, Aeneas.Std.bind_ok]
          exact hbo
        · rw [xmss_loop_unroll, erc, Aeneas.Std.bind_ok]
          exact hco

def fillEndpoints (block : Block) (endpoints : Aeneas.Std.Array U8 560#usize) : Result Block := do
  let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) block { start := 86#usize, «end» := 646#usize }
  let input ← lift (Aeneas.Std.Array.to_slice endpoints)
  let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s input
  .ok (back copied)

omit [HashModel] in
theorem fillEndpoints_content (block : Block) (endpoints : Aeneas.Std.Array U8 560#usize) :
    fillEndpoints block endpoints ⦃ r => r.val = block.val.take 86 ++ endpoints.val ⦄ := by
  unfold fillEndpoints
  step*
  simp_all [Array.to_slice, List.setSlice!]

omit [HashModel] in
theorem fillEndpoints_footprint (b c : Block) (endpoints : Aeneas.Std.Array U8 560#usize)
    (he : b.val.take 86 = c.val.take 86) :
    fillEndpoints b endpoints = fillEndpoints c endpoints := by
  obtain ⟨bo,hb,hbv⟩ := result_of_spec (fillEndpoints_content b endpoints)
  obtain ⟨co,hc,hcv⟩ := result_of_spec (fillEndpoints_content c endpoints)
  have h : bo = co := (Aeneas.Std.Array.eq_iff _ _).mpr (by rw [hbv,hcv,he])
  simp [hb,hc,h]

def xmssFinish (block : Block) (sig : Slice U8) (layer : U8) (tree : U64) (leaf : U32) :
    Result (Aeneas.Std.Array U8 16#usize × Block) := do
  let input ← lift (Aeneas.Std.Array.to_slice block)
  let digest ← basalt_slh.hash.sha256 input
  let node ← basalt_slh.truncate digest
  let block' ← basalt_slh.address block layer tree 2#u8 0#u32
  let path ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    sig { start := 560#usize, «end» := 704#usize }
  basalt_slh.ascend block' node path leaf 9#usize

omit [HashModel] in
theorem bind_pair {α β γ δ : Type} (p : α × β) (f : α → β → Result γ) (g : γ → Result δ) :
    Aeneas.Std.bind (Aeneas.Std.uncurry f p) g =
      Aeneas.Std.uncurry (fun a b => Aeneas.Std.bind (f a b) g) p := by
  cases p
  rfl

omit [HashModel] in
def reuseAddress (block : Block) (kind : U8) (start : Usize) : Result Block := do
  let block ← Aeneas.Std.Array.update block 73#usize kind
  let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) block { start := start, «end» := 86#usize }
  let s ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
  .ok (back s)

omit [HashModel] in
theorem reuseAddress_content (block : Block) (kind : U8) (start : Usize)
    (hs : start.val ≤ 86) :
    reuseAddress block kind start ⦃ r =>
      r.val = (block.val.set 73 kind).setSlice! start.val
        (List.replicate (86 - start.val) 0#u8) ⦄ := by
  unfold reuseAddress
  step*

omit [HashModel] in
theorem reuseAddress_footprint (b c : Block) (kind : U8) (start : Usize)
    (hs : start.val ≤ 86) (he : b.val.take 86 = c.val.take 86) :
    ∃ b' c', reuseAddress b kind start = .ok b' ∧
      reuseAddress c kind start = .ok c' ∧ b'.val.take 86 = c'.val.take 86 := by
  obtain ⟨b',hb,hbv⟩ := result_of_spec (reuseAddress_content b kind start hs)
  obtain ⟨c',hc,hcv⟩ := result_of_spec (reuseAddress_content c kind start hs)
  refine ⟨b',c',hb,hc,?_⟩
  rw [hbv,hcv]
  rw [take_setSlice_to _ _ start.val 86 (by simp; omega) (by scalar_tac),
    take_setSlice_to _ _ start.val 86 (by simp; omega) (by scalar_tac)]
  congr 1
  simpa only [List.take_set, List.take_take, Nat.min_eq_left hs] using
    congrArg (fun xs => (xs.take start.val).set 73 kind) he

def xmssFinishReuse (block : Block) (sig : Slice U8) (leaf : U32) :
    Result (Aeneas.Std.Array U8 16#usize × Block) := do
  let input ← lift (Aeneas.Std.Array.to_slice block)
  let digest ← basalt_slh.hash.sha256 input
  let node ← basalt_slh.truncate digest
  let block' ← reuseAddress block 2#u8 74#usize
  let path ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    sig { start := 560#usize, «end» := 704#usize }
  basalt_slh.ascend block' node path leaf 9#usize

theorem xmss_pk_eq (b c : Block) (sig : Slice U8) (message : Aeneas.Std.Array U8 16#usize)
    (layer : U8) (tree : U64) (leaf : U32) (hlen : 704 ≤ sig.val.length)
    (he : b.val.take 64 = c.val.take 64) :
    basalt_slh.xmss_pk b sig message layer tree leaf =
      basalt_slh.xmss_pk c sig message layer tree leaf := by
  obtain ⟨lengths,hl,_⟩ := result_of_spec (Slh.Paths.wots_lengths_total message)
  obtain ⟨b1,c1,hb1,hc1,h1⟩ := address_footprint b c layer tree 0#u8 leaf he
  obtain ⟨b2,c2,endpoints,hb2,hc2,h2⟩ := xmss_loop_footprint b1 c1 sig lengths
    (Aeneas.Std.Array.repeat 560#usize 0#u8) 0#usize (by omega) h1
  obtain ⟨b3,c3,hb3,hc3,h3⟩ := reuseAddress_footprint b2 c2 1#u8 78#usize (by decide) h2
  have hf := fillEndpoints_footprint b3 c3 endpoints h3
  have ht := congrArg (fun m => Aeneas.Std.bind m (fun block => xmssFinishReuse block sig leaf)) hf
  unfold basalt_slh.xmss_pk
  simp only [hl,hb1,hc1,hb2,hc2,Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair]
  suffices h : (do let b ← reuseAddress b2 1#u8 78#usize; let b ← fillEndpoints b endpoints; xmssFinishReuse b sig leaf) =
      (do let b ← reuseAddress c2 1#u8 78#usize; let b ← fillEndpoints b endpoints; xmssFinishReuse b sig leaf) by
    simp only [reuseAddress,fillEndpoints,xmssFinishReuse,Bind.bind,
      Aeneas.Std.bind_assoc,bind_pair,Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair] at h
    exact h
  rw [hb3,hc3]
  simpa only [Bind.bind,Aeneas.Std.bind_ok] using ht

theorem xmss_pk_scratch_independent (b c : Block) (sig : Slice U8)
    (message : Aeneas.Std.Array U8 16#usize) (layer : U8) (tree : U64) (leaf : U32)
    (hlen : 704 ≤ sig.val.length) (he : b.val.take 64 = c.val.take 64) :
    ∃ node output,
      basalt_slh.xmss_pk b sig message layer tree leaf = .ok (node,output) ∧
      basalt_slh.xmss_pk c sig message layer tree leaf = .ok (node,output) ∧
      output.val.take 64 = b.val.take 64 ∧ output.val.take 64 = c.val.take 64 := by
  obtain ⟨⟨node,output⟩,hb,hp⟩ := result_of_spec (xmss_pk_prefix b sig message layer tree leaf hlen)
  refine ⟨node,output,hb,?_,hp,hp.trans he⟩
  rw [← xmss_pk_eq b c sig message layer tree leaf hlen he]
  exact hb

theorem xmss_body_prefix_to (sig : Slice U8) (lengths : Aeneas.Std.Array U8 35#usize)
    (block : Block) (endpoints : Aeneas.Std.Array U8 560#usize) (i : Usize)
    (hlen : 560 ≤ sig.val.length) (k : Nat) (hk : k ≤ 81) :
    basalt_slh.xmss_pk_loop.body sig lengths block endpoints i ⦃ r =>
      match r with
      | .done p => p.1.val.take k = block.val.take k
      | .cont p => p.1.val.take k = block.val.take k ∧
          i.val < 35 ∧ p.2.2.val = i.val + 1 ⦄ := by
  apply WP.spec_mono (xmss_body_content sig lengths block endpoints i hlen)
  intro r hr
  by_cases hi : i.val < 35
  · simp only [hi, ↓reduceIte] at hr
    obtain ⟨pre,s,b,es,j,hp,hs,hc,he,hj,rfl⟩ := hr
    have hb := chain_prefix pre s k (by omega)
    simp only [hc,WP.spec_ok] at hb
    refine ⟨?_,hi,hj⟩
    rw [hb,hp,wotsInput,take_setSlice_before _ _ _ _ (by omega),take_set_before _ _ _ _ hk]
  · simp only [hi, ↓reduceIte] at hr
    subst r
    rfl

theorem xmss_loop_prefix_to (block : Block) (sig : Slice U8)
    (lengths : Aeneas.Std.Array U8 35#usize) (endpoints : Aeneas.Std.Array U8 560#usize)
    (i : Usize) (hlen : 560 ≤ sig.val.length) (k : Nat) (hk : k ≤ 81) :
    basalt_slh.xmss_pk_loop block sig lengths endpoints i ⦃ r =>
      r.1.val.take k = block.val.take k ⦄ := by
  unfold basalt_slh.xmss_pk_loop
  apply loop.spec_decr_nat
    (fun p : Block × Aeneas.Std.Array U8 560#usize × Usize => 35 - p.2.2.val)
    (fun p : Block × Aeneas.Std.Array U8 560#usize × Usize => p.1.val.take k = block.val.take k)
    (fun p : Block × Aeneas.Std.Array U8 560#usize => p.1.val.take k = block.val.take k)
    _ _ ?_ rfl
  rintro ⟨b, es, j⟩ h
  apply WP.spec_mono (xmss_body_prefix_to sig lengths b es j hlen k hk)
  intro r hr
  cases r with
  | done p => exact hr.trans h
  | cont p =>
    exact ⟨hr.1.trans h, by obtain ⟨_, hj, he⟩ := hr; simp only at *; omega⟩

end Slh.Scratch

namespace Slh.Scratch
variable [HashModel]
omit [HashModel] in
theorem drop_setSlice_after (xs ys : List U8) (i k : Nat) (hk : i + ys.length ≤ k)
    (hi : i + ys.length ≤ xs.length) :
    (xs.setSlice! i ys).drop k = xs.drop k := by
  simp only [List.setSlice!, Nat.min_eq_left (show ys.length ≤ xs.length-i by omega),
    List.take_length]
  rw [List.drop_append]
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  simp only [List.nil_append, List.length_append, List.length_take,
    Nat.min_eq_left (show i ≤ xs.length by omega), List.drop_drop]
  congr 1
  omega

omit [HashModel] in
theorem addressData_tail (xs : List U8) (layer kind : U8) (tree : U64) (leaf : U32)
    (hx : xs.length = 646) :
    (addressData xs layer tree kind leaf).drop 86 = xs.drop 86 := by
  unfold addressData
  rw [drop_setSlice_after _ _ _ _ (by simp) (by simp [hx]),
    drop_setSlice_after _ _ _ _ (by scalar_tac) (by simp [hx]),
    List.drop_set_of_lt (by decide),
    drop_setSlice_after _ _ _ _ (by scalar_tac) (by simp [hx]),
    List.drop_set_of_lt (by decide)]
end Slh.Scratch
namespace Slh.Scratch
variable [HashModel]
omit [HashModel] in
theorem reuseAddress_view (block : Block) (kind : U8) (start : Usize)
    (hs : start.val ≤ 86) :
    reuseAddress block kind start ⦃ r =>
      r.val = (block.val.set 73 kind).take start.val ++
        List.replicate (86 - start.val) 0#u8 ++ block.val.drop 86 ⦄ := by
  apply WP.spec_mono (reuseAddress_content block kind start hs)
  intro r hr
  rw [hr]
  have hx : block.val.length = 646 := by scalar_tac
  simp only [List.setSlice!, List.length_replicate, List.length_set, hx,
    Nat.min_eq_left (show 86 - start.val ≤ 646 - start.val by omega),
    List.take_length, List.take_replicate, Nat.min_self, Nat.add_sub_of_le hs, List.drop_set_of_lt (show 73 < 86 by decide)]

omit [HashModel] in
theorem reuseAddress_eq_address_of_prefix (block : Block) (layer kind : U8)
    (tree : U64) (leaf : U32) (start : Usize) (hs : start.val ≤ 86)
    (hp : (addressData block.val layer tree kind leaf).take 86 =
      (block.val.set 73 kind).take start.val ++ List.replicate (86 - start.val) 0#u8) :
    reuseAddress block kind start = basalt_slh.address block layer tree kind leaf := by
  obtain ⟨r,hr,hv⟩ := result_of_spec (reuseAddress_view block kind start hs)
  obtain ⟨a,ha,hav⟩ := result_of_spec (Slh.Framing.address_spec block layer kind tree leaf)
  change a.val = addressData block.val layer tree kind leaf at hav
  have he : r = a := by
    apply (Aeneas.Std.Array.eq_iff _ _).mpr
    rw [hv,hav]
    conv_rhs => rw [← List.take_append_drop 86 (addressData block.val layer tree kind leaf)]
    rw [hp,addressData_tail _ _ _ _ _ (by scalar_tac)]
  simp only [hr,ha,he]
end Slh.Scratch

namespace Slh.Scratch
variable [HashModel]
omit [HashModel] in
theorem addressData_take78 (xs : List U8) (layer kind : U8) (tree : U64) (leaf : U32)
    (hx : xs.length = 646) :
    (addressData xs layer tree kind leaf).take 78 =
      (((xs.take 64 ++ [layer]) ++ (core.num.U64.to_be_bytes tree).val) ++ [kind]) ++
        (core.num.U32.to_be_bytes leaf).val := by
  unfold addressData
  rw [take_setSlice_before _ _ _ _ (by decide)]
  rw [take_setSlice_to _ _ 74 78 (by scalar_tac) (by simp [hx])]
  rw [show (74 : Nat) = 73 + 1 from rfl, take_set_end _ _ _ (by simp [hx])]
  rw [take_setSlice_to _ _ 65 73 (by scalar_tac) (by simp [hx])]
  rw [show (65 : Nat) = 64 + 1 from rfl, take_set_end _ _ _ (by simp [hx])]
end Slh.Scratch
namespace Slh.Scratch
variable [HashModel]
omit [HashModel] in
theorem reuseAddress_after_prefix78 (source block : Block) (layer old kind : U8)
    (tree : U64) (leaf : U32)
    (hp : block.val.take 78 = (addressData source.val layer tree old leaf).take 78) :
    reuseAddress block kind 78#usize = basalt_slh.address block layer tree kind leaf := by
  have hs : source.val.length = 646 := by scalar_tac
  have hb : block.val.length = 646 := by scalar_tac
  have ht : (core.num.U64.to_be_bytes tree).val.length = 8 := by scalar_tac
  have hl : (core.num.U32.to_be_bytes leaf).val.length = 4 := by scalar_tac
  have he : block.val.take 64 = source.val.take 64 := by
    have h := congrArg (List.take 64) hp
    simp only [List.take_take, Nat.min_eq_left (show 64 ≤ 78 by decide)] at h
    rw [addressData] at h
    simp (disch := omega) only [take_setSlice_before,take_set_before] at h
    exact h
  apply reuseAddress_eq_address_of_prefix block layer kind tree leaf 78#usize (by decide)
  change (addressData block.val layer tree kind leaf).take 86 =
    (block.val.set 73 kind).take 78 ++ List.replicate 8 0#u8
  rw [addressData_view _ _ _ _ _ hb, List.take_set, hp, addressData_take78 _ _ _ _ _ hs, he]
  simp [List.set_append, hs, ht, hl, List.append_assoc]
end Slh.Scratch
