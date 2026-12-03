import Slh.Trees
import Slh.Spec

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Stages

/-- The context bound is checked before digest evaluation. -/
theorem begin_context_guard [HashModel] (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (h : 255 < ctx.length) : basalt_slh.begin pk ctx msg head = .ok none := by
  have hc : Slice.len ctx > 255#usize := by scalar_tac
  simp [basalt_slh.begin, hc]

/-- The message bound is checked before digest evaluation. -/
theorem begin_message_guard [HashModel] (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (h : 256 < msg.length) : basalt_slh.begin pk ctx msg head = .ok none := by
  have hm : Slice.len msg > 256#usize := by scalar_tac
  by_cases hc : Slice.len ctx > 255#usize <;> simp [basalt_slh.begin, hc, hm]

theorem begin_head_guard [HashModel] (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (h : head.length ≠ 2928) : basalt_slh.begin pk ctx msg head = .ok none := by
  have hh : Slice.len head ≠ basalt_slh.HEAD_LEN := by
    unfold basalt_slh.HEAD_LEN
    scalar_tac
  by_cases hc : Slice.len ctx > 255#usize
  · simp [basalt_slh.begin, hc]
  · by_cases hm : Slice.len msg > 256#usize <;>
      simp [basalt_slh.begin, hc, hm, hh]

/-- The index recurrence used by every actual successful advance iteration. -/
@[step] theorem next_layer_spec (tree : U64) :
    basalt_slh.next_layer tree ⦃ r =>
      r.1.val = tree.val / 512 ∧ r.2.val = tree.val % 512 ⦄ := Slh.Digits.next_layer_spec tree

/-- The terminal iteration leaves all semantic fields untouched. -/
theorem advance_body_done [HashModel] (layer : U8) (bytes : Slice U8) (count j : Usize)
    (block : Array U8 646#usize) (node : Array U8 16#usize) (tree : U64) (leaf : U32)
    (h : ¬ j < count) :
    basalt_slh.advance_loop.body layer bytes count block node tree leaf j =
      .ok (.done (node, tree, leaf)) := by
  simp [basalt_slh.advance_loop.body, h]

/-- A pure semantic state for accumulating consecutive FIPS XMSS layers. -/
structure LayerState where
  node : Spec.Bytes
  tree : Nat
  leaf : Nat
  layer : Nat

def layerStep (sha : Spec.SHA256) (seed : Spec.Bytes) (s : LayerState)
    (sig : Spec.Bytes) : LayerState :=
  { node := Spec.xmssPkFromSig sha s.leaf sig s.node seed
      { layer := s.layer, tree := s.tree }
    tree := s.tree / 512
    leaf := s.tree % 512
    layer := s.layer + 1 }

/-- Concatenation is exact for the semantic fold, independently of cryptographic claims. -/
theorem layer_fold_append (sha : Spec.SHA256) (seed : Spec.Bytes)
    (s : LayerState) (a b : List Spec.Bytes) :
    (a ++ b).foldl (layerStep sha seed) s =
      b.foldl (layerStep sha seed) (a.foldl (layerStep sha seed) s) := by
  exact List.foldl_append

/-- Grouping independence of the pure FIPS per-layer fold, including empty groups. -/
theorem layer_fold_groups (sha : Spec.SHA256) (seed : Spec.Bytes)
    (groups : List (List Spec.Bytes)) (s : LayerState) :
    groups.foldl (fun st group => group.foldl (layerStep sha seed) st) s =
      groups.flatten.foldl (layerStep sha seed) s := by
  induction groups generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simpa only [List.foldl_cons, List.flatten_cons, List.foldl_append] using
      ih (g.foldl (layerStep sha seed) s)

theorem layer_fold_count (sha : Spec.SHA256) (seed : Spec.Bytes)
    (layers : List Spec.Bytes) (s : LayerState) :
    (layers.foldl (layerStep sha seed) s).layer = s.layer + layers.length := by
  induction layers generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, layerStep, List.length_cons]
    omega

/-- Terminal stages refuse more layers, without invoking XMSS. -/
theorem advance_stage_guard [HashModel] (seed : Array U8 16#usize)
    (p : basalt_slh.Progress) (layers : Slice U8) (h : 7 ≤ p.layers.val) :
    basalt_slh.advance seed p layers = .ok none := by
  obtain ⟨count, hd, hv⟩ := UScalar.div_spec (Slice.len layers)
    (y := basalt_slh.LAYER_LEN) (by simp [basalt_slh.LAYER_LEN])
  have hs : p.layers ≥ basalt_slh.LAYERS := by
    unfold basalt_slh.LAYERS
    scalar_tac
  simp [basalt_slh.advance, hd, hs]

/-- Less than one whole layer is always refused. -/
theorem advance_short_guard [HashModel] (seed : Array U8 16#usize)
    (p : basalt_slh.Progress) (layers : Slice U8) (h : layers.length < 704) :
    basalt_slh.advance seed p layers = .ok none := by
  obtain ⟨count, hd, hv⟩ := UScalar.div_spec (Slice.len layers)
    (y := basalt_slh.LAYER_LEN) (by simp [basalt_slh.LAYER_LEN])
  have hz : count = 0#usize := by
    have hl : (Slice.len layers).val < 704 := by scalar_tac
    have hv' : count.val = (Slice.len layers).val / 704 := by
      simpa [basalt_slh.LAYER_LEN] using hv
    have hc : count.val = 0 := by omega
    scalar_tac
  by_cases hs : p.layers ≥ basalt_slh.LAYERS <;>
    simp [basalt_slh.advance, hd, hs, hz]

theorem advance_body_recurrence [HashModel]
    (layer : U8) (bytes : Slice U8) (count j : Usize)
    (block : Array U8 646#usize) (node : Array U8 16#usize) (tree : U64) (leaf : U32)
    (hlen : count.val * 704 ≤ bytes.length) (hcount : layer.val + count.val ≤ 7) :
    basalt_slh.advance_loop.body layer bytes count block node tree leaf j ⦃ r =>
      match r with
      | .done out => out = (node, tree, leaf)
      | .cont out => j.val < count.val ∧ out.2.2.2.2.val = j.val + 1 ∧
          out.2.2.1.val = tree.val / 512 ∧ out.2.2.2.1.val = tree.val % 512 ⦄ := by
  unfold basalt_slh.advance_loop.body
  unfold basalt_slh.LAYER_LEN
  split
  · step*
  · simp

/-- Invalid public message lengths return false before invoking begin's hash work. -/
theorem verify_length_guard [HashModel] (pk : Array U8 32#usize)
    (ctx msg : Slice U8) (sig : Array U8 7856#usize)
    (h : 255 < ctx.length ∨ 256 < msg.length) :
    basalt_slh.verify pk ctx msg sig ⦃ r => r = false ⦄ := by
  unfold basalt_slh.verify basalt_slh.HEAD_LEN
  step
  rcases h with hc | hm
  · simp [begin_context_guard (h := hc)]
  · simp [begin_message_guard (h := hm)]

@[step] theorem seeded_bytes [HashModel] (seed : Slice U8) (h : seed.length = 16) :
    basalt_slh.seeded seed ⦃ block =>
      block.val = (List.replicate 646 0#u8).setSlice! 0 seed.val ⦄ := by
  unfold basalt_slh.seeded
  step*
  simp_all [Array.to_slice_mut, Array.repeat]

/-- The actual loop terminates for an admitted group of whole layers. -/
theorem advance_loop_total [HashModel]
    (layer : U8) (bytes : Slice U8) (count j : Usize)
    (block : Array U8 646#usize) (node : Array U8 16#usize) (tree : U64) (leaf : U32)
    (hlen : count.val * 704 ≤ bytes.length) (hcount : layer.val + count.val ≤ 7) :
    basalt_slh.advance_loop layer bytes count block node tree leaf j ⦃ _ => True ⦄ := by
  unfold basalt_slh.advance_loop
  apply loop.spec_decr_nat (fun p => count.val - p.2.2.2.2.val)
    (fun _ => True) (fun _ => True) _ _ ?_ trivial
  rintro ⟨b, n, t, l, k⟩ _
  apply WP.spec_mono (advance_body_recurrence layer bytes count k
    b n t l hlen hcount)
  intro r hr
  cases r with
  | done out => trivial
  | cont out =>
    simp only at hr ⊢
    exact ⟨trivial, by omega⟩

/-- Non-integral layer groups are refused before allocating scratch or calling XMSS. -/
theorem advance_alignment_guard [HashModel] (seed : Array U8 16#usize)
    (p : basalt_slh.Progress) (layers : Slice U8) (h : layers.length % 704 ≠ 0) :
    basalt_slh.advance seed p layers ⦃ r => r = none ⦄ := by
  unfold basalt_slh.advance basalt_slh.LAYER_LEN
  step
  split
  · simp
  · split
    · simp
    · step as ⟨rem, hvr⟩
      have hn : (rem != 0#usize) = true := by scalar_tac
      simp [hn]

/-- Successful calls add precisely the supplied layer count. -/
theorem advance_count [HashModel]
    (seed : Array U8 16#usize) (p : basalt_slh.Progress) (layers : Slice U8) :
    basalt_slh.advance seed p layers ⦃ r =>
      match r with
      | none => True
      | some q => q.layers.val = p.layers.val + layers.length / 704 ∧
          q.layers.val ≤ 7 ∧ p.layers.val < q.layers.val ⦄ := by
  unfold basalt_slh.advance
  unfold basalt_slh.LAYER_LEN basalt_slh.LAYERS
  step
  split
  · simp
  · split
    · simp
    · step
      split
      · simp
      · step
        step
        split
        · simp
        · step*
          step with advance_loop_total
          step*
          simp_all only [U8.cast_Usize_val_eq, UScalar.cast_val_eq]
          scalar_tac

/-- Fresh advance scratch contains precisely the seed followed by zero padding. -/
theorem seeded_initialization [HashModel] (seed : Slice U8) (h : seed.length = 16) :
    basalt_slh.seeded seed ⦃ block =>
      block.val = seed.val ++ List.replicate 630 0#u8 ⦄ := by
  apply WP.spec_mono (seeded_bytes seed h)
  intro block hb
  rw [hb]
  have hl : seed.val.length = 16 := by simpa [Slice.length] using h
  have ht : seed.val.take 16 = seed.val := List.take_of_length_le (by omega)
  simp [List.setSlice!, hl, ht]

/-- The only persistent scratch bytes needed between groups are seed and padding.
Bytes after offset 64 are scratch, with no equality requirement here. -/
def ScratchPrefix (seed : Array U8 16#usize) (block : Array U8 646#usize) : Prop :=
  block.val.take 64 = seed.val ++ List.replicate 48 0#u8

/-- The actual fresh block satisfies the prefix relation needed by grouped execution. -/
theorem seeded_prefix [HashModel] (seed : Array U8 16#usize) :
    basalt_slh.seeded seed.to_slice ⦃ block => ScratchPrefix seed block ⦄ := by
  apply WP.spec_mono (seeded_initialization seed.to_slice (by simp))
  intro block hb
  unfold ScratchPrefix
  rw [hb]
  have hl : seed.val.length = 16 := by scalar_tac
  have ht : seed.val.take 64 = seed.val := List.take_of_length_le (by omega)
  simp [Array.to_slice, List.take_append, hl, ht]

/-- The pure tree recurrence accumulates one base-512 digit per layer. -/
theorem layer_fold_tree (sha : Spec.SHA256) (seed : Spec.Bytes)
    (layers : List Spec.Bytes) (s : LayerState) :
    (layers.foldl (layerStep sha seed) s).tree = s.tree / 512 ^ layers.length := by
  induction layers generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp [List.foldl_cons, ih, layerStep, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm]

/-- Supplying more layers than remain is refused before XMSS evaluation. -/
theorem advance_excess_guard [HashModel] (seed : Array U8 16#usize)
    (p : basalt_slh.Progress) (layers : Slice U8)
    (h : 7 < p.layers.val + layers.length / 704) :
    basalt_slh.advance seed p layers ⦃ r => r = none ⦄ := by
  unfold basalt_slh.advance basalt_slh.LAYER_LEN basalt_slh.LAYERS
  step as ⟨count, hc⟩
  split
  · simp
  · split
    · simp
    · step
      split
      · simp
      · step
        step as ⟨remaining, hr⟩
        have hover : count > remaining := by
          simp_all only [U8.cast_Usize_val_eq]
          scalar_tac
        simp [hover]

/-- The seven signature slices consumed by FIPS 205 Algorithm 13. -/
def layerSlices (signature : Spec.Bytes) : List Spec.Bytes :=
  (List.range 7).map fun i => Spec.slice signature (i * 704) 704

theorem htVerify_fold (sha : Spec.SHA256) (m sig seed root : Spec.Bytes) (tree leaf : Nat) :
    Spec.htVerify sha m sig seed tree leaf root =
      (((layerSlices sig).foldl (layerStep sha seed) ⟨m, tree, leaf, 0⟩).node == root) := by
  unfold Spec.htVerify layerSlices
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem htVerify_groups (sha : Spec.SHA256) (m sig seed root : Spec.Bytes) (tree leaf : Nat)
    (groups : List (List Spec.Bytes)) (cut : groups.flatten = layerSlices sig) :
    Spec.htVerify sha m sig seed tree leaf root =
      ((groups.foldl (fun (s : LayerState) (g : List Spec.Bytes) => g.foldl (layerStep sha seed) s) ⟨m, tree, leaf, 0⟩).node == root) := by
  rw [htVerify_fold, layer_fold_groups, cut]

end Slh.Stages
