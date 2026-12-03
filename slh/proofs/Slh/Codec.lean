import Slh.Verification
import Slh.Binding
import Slh.Stages

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result WP basalt_slh
namespace Slh.Receipt.Codec

def encode (key binding : Array U8 32#usize) (p : Progress) : List U8 :=
  [(⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8)] ++ key.val ++ binding.val ++ p.node.val ++
    (core.num.U64.to_le_bytes p.tree).val ++ (core.num.U32.to_le_bytes p.leaf).val

@[simp] theorem encode_length (key binding : Array U8 32#usize) (p : Progress) :
    (encode key binding p).length = 93 := by
  simp [encode]

theorem encode_slices (key binding : Array U8 32#usize) (p : Progress) :
    (encode key binding p).slice 1 33 = key.val ∧
    (encode key binding p).slice 33 65 = binding.val ∧
    (encode key binding p).slice 65 81 = p.node.val ∧
    (encode key binding p).slice 81 89 = (core.num.U64.to_le_bytes p.tree).val ∧
    (encode key binding p).slice 89 93 = (core.num.U32.to_le_bytes p.leaf).val := by
  simp [encode, List.slice, List.drop_append, List.take_append]

@[simp] theorem tree_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  have hb : ((core.num.U64.to_le_bytes x).val.map U8.bv) = x.bv.toLEBytes := by
    unfold core.num.U64.to_le_bytes
    rw [Array.from_val]
    simp only [List.map_map]
    change List.map (fun b => b) x.bv.toLEBytes = x.bv.toLEBytes
    exact List.map_id _
  apply U64.bv_eq_imp_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.fromLEBytes ((core.num.U64.to_le_bytes x).val.map U8.bv)).toNat = x.bv.toNat
  exact (congrArg (fun bs => (BitVec.fromLEBytes bs).toNat) hb).trans
    (congrArg (fun b => b.toNat) (BitVec.fromLEBytes_toLEBytes (w := 64) (by decide) x.bv))

@[simp] theorem leaf_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  have hb : ((core.num.U32.to_le_bytes x).val.map U8.bv) = x.bv.toLEBytes := by
    unfold core.num.U32.to_le_bytes
    rw [Array.from_val]
    simp only [List.map_map]
    change List.map (fun b => b) x.bv.toLEBytes = x.bv.toLEBytes
    exact List.map_id _
  apply U32.bv_eq_imp_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.fromLEBytes ((core.num.U32.to_le_bytes x).val.map U8.bv)).toNat = x.bv.toNat
  exact (congrArg (fun bs => (BitVec.fromLEBytes bs).toNat) hb).trans
    (congrArg (fun b => b.toNat) (BitVec.fromLEBytes_toLEBytes (w := 32) (by decide) x.bv))

@[step] theorem array_exact (n : Usize) (bytes : Slice U8) (a : Array U8 n)
    (h : bytes.val = a.val) : receipt.array n bytes ⦃ r => r = a ⦄ := by
  unfold receipt.array
  step*
  simp_all [Array.to_slice_mut, Array.to_slice, Array.from_slice, Array.eq_iff]

theorem read_array_exact (state : Slice U8) (lo hi n : Usize) (a : Array U8 n)
    (h0 : lo ≤ hi) (h1 : hi.val ≤ state.length)
    (h : state.val.slice lo.val hi.val = a.val) :
    (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        state { start := lo, «end» := hi }
      receipt.array n s) = .ok a := by
  apply Slh.Verification.eq_ok_of_spec
  step
  step with array_exact n s a (s_post.trans h)
  assumption

def encoded (key binding : Array U8 32#usize) (p : Progress) : Slice U8 :=
  .from (encode key binding p) (by rw [encode_length]; scalar_tac)

@[simp] theorem encoded_val (key binding : Array U8 32#usize) (p : Progress) :
    (encoded key binding p).val = encode key binding p := by simp [encoded]

@[simp] theorem encoded_length (key binding : Array U8 32#usize) (p : Progress) :
    (encoded key binding p).length = 93 := by simpa only [Slice.length, encoded_val] using encode_length key binding p

theorem readback (key binding : Array U8 32#usize) (p : Progress) :
    let state := encoded key binding p
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          state { start := 1#usize, «end» := 33#usize }
        receipt.array 32#usize s) = .ok key ∧
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          state { start := 33#usize, «end» := 65#usize }
        receipt.array 32#usize s) = .ok binding ∧
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          state { start := 65#usize, «end» := 81#usize }
        receipt.array 16#usize s) = .ok p.node ∧
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          state { start := 81#usize, «end» := 89#usize }
        receipt.array 8#usize s) = .ok (core.num.U64.to_le_bytes p.tree) ∧
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          state { start := 89#usize, «end» := 93#usize }
        receipt.array 4#usize s) = .ok (core.num.U32.to_le_bytes p.leaf) := by
  have hs := encode_slices key binding p
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals apply read_array_exact <;> simp [encode_length]
  · simpa only [encoded_val] using hs.1
  · simpa only [encoded_val] using hs.2.1
  · simpa only [encoded_val] using hs.2.2.1
  · simpa only [encoded_val] using hs.2.2.2.1
  · simpa only [encoded_val] using hs.2.2.2.2

theorem stage_val (p : Progress) (hp : p.layers.val < 255) :
    ((⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8)).val = p.layers.val + 1 := by
  change (p.layers.val + 1) % 256 = p.layers.val + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem stage_minus_one (p : Progress) (hp : p.layers.val < 255) :
    ((⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) - 1#u8 : Result U8) = .ok p.layers := by
  have hv := stage_val p hp
  apply Slh.Verification.eq_ok_of_spec
  apply WP.spec_mono (UScalar.sub_spec (x := (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8)) (y := 1#u8) (by scalar_tac))
  intro r hr
  scalar_tac

theorem stage_read (key binding : Array U8 32#usize) (p : Progress) :
    Slice.index_usize (encoded key binding p) 0#usize =
      .ok (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) := by
  have hl := encoded_length key binding p
  apply Slh.Verification.eq_ok_of_spec
  step*
  simp_all [encoded_val, encode]

theorem index_array_result (state : Slice U8) (lo hi n : Usize) (a : Array U8 n)
    (h0 : lo ≤ hi) (h1 : hi.val ≤ state.length)
    (h : state.val.slice lo.val hi.val = a.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      state { start := lo, «end» := hi } = .ok a.to_slice := by
  apply Slh.Verification.eq_ok_of_spec
  step
  apply (Slice.eq_iff _ _).mpr
  simp_all [Array.to_slice]

theorem write_exact (state : Slice U8) (key binding : Array U8 32#usize)
    (p : Progress) (hl : state.length = 93) (hp : p.layers.val < 255) :
    receipt.write state key binding p ⦃ out => out.val = encode key binding p ⦄ := by
  unfold receipt.write
  step*
  simp_all [Array.to_slice]
  have hi : i = (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) := by
    apply UScalar.eq_imp
    rw [stage_val p hp]
    exact i_post
  subst i
  simp [encode, core.num.U64.to_le_bytes, core.num.U32.to_le_bytes,
    List.setSlice!, hl, List.take_append, List.drop_append, List.take_set,
    List.append_assoc]
  cases hs : state.val <;> simp_all
  simp_lists
theorem write_whole (state : Slice U8) (key binding : Array U8 32#usize)
    (p : Progress) (hl : state.length = 93) (hp : p.layers.val < 255) :
    receipt.write state key binding p ⦃ out => out = encoded key binding p ⦄ := by
  apply WP.spec_mono (write_exact state key binding p hl hp)
  intro out hout
  apply (Slice.eq_iff _ _).mpr
  simpa only [encoded_val] using hout

theorem write_result (state : Slice U8) (key binding : Array U8 32#usize)
    (p : Progress) (hl : state.length = 93) (hp : p.layers.val < 255) :
    receipt.write state key binding p = .ok (encoded key binding p) :=
  Slh.Verification.eq_ok_of_spec (write_whole state key binding p hl hp)

theorem write_wp (state : Slice U8) (key binding : Array U8 32#usize)
    (p : Progress) (hl : state.length = 93) (hp : p.layers.val < 255)
    (Q : Slice U8 → Prop) :
    (receipt.write state key binding p ⦃ out => Q out ⦄) ↔ Q (encoded key binding p) := by
  rw [write_result state key binding p hl hp]
  simp

@[simp] theorem array_to_slice (a : Array U8 n) :
    receipt.array n a.to_slice = .ok a :=
  Slh.Verification.eq_ok_of_spec (array_exact n a.to_slice a (by simp [Array.to_slice]))

theorem step_decode [HashModel] (key binding : Array U8 32#usize) (p : Progress)
    (layers : Slice U8) (hp : p.layers.val < 7) :
    receipt.step (encoded key binding p) layers = (do
      let sd ← seed key
      let o ← advance sd p layers
      match o with
      | none => .ok (.Err receipt.Fault.Input, encoded key binding p)
      | some q =>
        if q.layers = LAYERS then do
          let b ← complete key q
          if b then do
            let out ← receipt.write (encoded key binding p) key binding q
            .ok (.Ok (), out)
          else .ok (.Err receipt.Fault.Signature, encoded key binding p)
        else do
          let out ← receipt.write (encoded key binding p) key binding q
          .ok (.Ok (), out)) := by
  have hs := encode_slices key binding p
  have i1 := index_array_result (encoded key binding p) 1#usize 33#usize 32#usize key
    (by scalar_tac) (by simp) (by simpa [encoded_val] using hs.1)
  have i2 := index_array_result (encoded key binding p) 33#usize 65#usize 32#usize binding
    (by scalar_tac) (by simp) (by simpa [encoded_val] using hs.2.1)
  have i3 := index_array_result (encoded key binding p) 65#usize 81#usize 16#usize p.node
    (by scalar_tac) (by simp) (by simpa [encoded_val] using hs.2.2.1)
  have i4 := index_array_result (encoded key binding p) 81#usize 89#usize 8#usize
    (core.num.U64.to_le_bytes p.tree)
    (by scalar_tac) (by simp) (by simpa [encoded_val] using hs.2.2.2.1)
  have i5 := index_array_result (encoded key binding p) 89#usize 93#usize 4#usize
    (core.num.U32.to_le_bytes p.leaf)
    (by scalar_tac) (by simp) (by simpa [encoded_val] using hs.2.2.2.2)
  have hv := stage_val p (by omega)
  have hz : (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) ≠ 0#u8 := by scalar_tac
  have ht : ¬ (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) ≥ 8#u8 := by scalar_tac
  have hlen : Slice.len (encoded key binding p) = 93#usize := by
    apply UScalar.eq_imp
    simp
  have vf : receipt.VERIFIED = .ok 8#u8 := by
    unfold receipt.VERIFIED LAYERS
    rfl
  have ht' : ¬ 8 ≤ (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8).val := by omega
  simp [receipt.step, receipt.RECEIPT_LEN, vf, lift,
    hlen, stage_read, hz, ht, ht', i1, i2, i3, i4, i5, stage_minus_one p (by omega)]
  apply congrArg (fun k => seed key >>= k)
  funext sd
  apply congrArg (fun k => advance sd p layers >>= k)
  funext o
  cases o <;> simp [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem step_result [HashModel] (key binding : Array U8 32#usize) (p : Progress)
    (layers : Slice U8) (hp : p.layers.val < 7) :
    receipt.step (encoded key binding p) layers = (do
      let sd ← seed key
      let o ← advance sd p layers
      match o with
      | none => .ok (.Err receipt.Fault.Input, encoded key binding p)
      | some q =>
        if q.layers = LAYERS then do
          let b ← complete key q
          if b then .ok (.Ok (), encoded key binding q)
          else .ok (.Err receipt.Fault.Signature, encoded key binding p)
        else .ok (.Ok (), encoded key binding q)) := by
  have st : seed key ⦃ _ => True ⦄ := by unfold seed; step*
  obtain ⟨sd, hsd, _⟩ := Slh.Binding.eq_ok_of_spec st
  obtain ⟨o, ho, hc⟩ := Slh.Binding.eq_ok_of_spec (Slh.Stages.advance_count sd p layers)
  rw [step_decode key binding p layers hp]
  cases o with
  | none => simp [hsd, ho]
  | some q =>
    have hq : q.layers.val < 255 := by simp only at hc; omega
    simp [hsd, ho, write_result (encoded key binding p) key binding q (by simp) hq]

theorem start_success [HashModel] (state : Slice U8) (key binding : Array U8 32#usize)
    (context message head : Slice U8) (p : Progress)
    (hl : state.length = 93) (hp : p.layers.val < 255)
    (hb : receipt.binding context message = .ok (some binding))
    (hbegin : basalt_slh.begin key context message head = .ok (some p)) :
    receipt.start state key context message head = .ok (.Ok (), encoded key binding p) := by
  have hlen : Slice.len state = 93#usize := by
    apply UScalar.eq_imp
    simpa using hl
  simp [receipt.start, hlen, receipt.RECEIPT_LEN, hb, hbegin,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    write_result state key binding p hl hp]

end Slh.Receipt.Codec
