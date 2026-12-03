import Slh.Cuts
import Slh.Begin
import Slh.Binding
import Slh.Forest
import Slh.Xmss

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Whole

abbrev Node := Array U8 16#usize
abbrev Block := Array U8 646#usize

/-- The initialized SHA2-128s scratch begins with the public seed padded to a SHA-256 block. -/
private theorem initialized_prefix (seed block : List U8) (hlen : seed.length = 16)
    (init : block = seed ++ List.replicate 630 0#u8) :
    Slh.bytes (block.take 64) = Slh.bytes seed ++ List.replicate 48 0 := by
  rw [init, List.take_append, List.take_of_length_le (by omega : seed.length ≤ 64), hlen]
  change Slh.bytes (seed ++ (List.replicate 630 0#u8).take 48) = _
  rw [List.take_replicate]
  change Slh.bytes (seed ++ List.replicate 48 0#u8) = _
  simp only [Slh.bytes, List.map_append, List.map_replicate]
  rfl

private theorem fors [h : HashModel] (seed : Slice U8) (block : Block) (head : Slice U8)
    (digest : Array U8 32#usize) (tree : U64) (leaf : U32)
    (hs : seed.length = 16) (hb : block.val = seed.val ++ List.replicate 630 0#u8)
    (hlen : head.length = 2928) :
    basalt_slh.fors_pk block head digest tree leaf ⦃ r =>
      Slh.bytes r.1.val = Spec.forsPkFromSig h.sha256
        (Spec.slice (Slh.bytes head.val) 16 2912) ((Slh.bytes digest.val).take 21)
        (Slh.bytes seed.val) {tree := tree.val, kind := 3, keypair := leaf.val} ⦄ :=
  Forest.fors_pk_fips block head digest tree leaf (Slh.bytes seed.val) hlen
    (initialized_prefix seed.val block.val hs hb)

private theorem xmss [h : HashModel] (seed : Node) (block : Block) (sig : Slice U8) (node : Node)
    (layer : U8) (tree : U64) (leaf : U32) (hb : block.val = seed.val ++ List.replicate 630 0#u8)
    (hlen : sig.length = 704) :
    basalt_slh.xmss_pk block sig node layer tree leaf ⦃ r =>
      Slh.bytes r.1.val = Spec.xmssPkFromSig h.sha256 leaf.val
        (Slh.bytes sig.val) (Slh.bytes node.val) (Slh.bytes seed.val)
        {layer := layer.val, tree := tree.val} ⦄ := by
  have hs : seed.val.length = 16 := by scalar_tac
  exact Xmss.xmss_pk_spec block sig node (Slh.bytes seed.val) layer tree leaf
    (by simpa only [Slh.bytes, List.length_map] using hs) (Nat.le_of_eq hlen.symm)
    (initialized_prefix seed.val block.val hs hb)

def state (n : Nat) (s : Cuts.NodeState) : Stages.LayerState :=
  ⟨Slh.bytes s.1.val, s.2.1.val, s.2.2.val, n⟩

/-- Fresh seed allocation, the actual XMSS call, and actual index update. -/
theorem canonicalStep_refines [h : HashModel]
    (seed : Node) (layer : U8) (sig : Slice U8) (s : Cuts.NodeState)
    (hs : sig.length = 704) :
    Cuts.canonicalStep seed layer sig s ⦃ out =>
      state (layer.val + 1) out =
        Stages.layerStep h.sha256 (Slh.bytes seed.val) (state layer.val s)
          (Slh.bytes sig.val) ⦄ := by
  unfold Cuts.canonicalStep
  step with Stages.seeded_initialization seed.to_slice (by simp) as ⟨block, hb⟩
  step with xmss seed block sig s.1 layer s.2.1 s.2.2 (by simpa [Array.to_slice] using hb) hs as ⟨out, hn⟩
  step with Stages.next_layer_spec as ⟨tree, leaf, ht, hl⟩
  simp_all [state, Stages.layerStep]

/-- Induction over the real extracted canonical execution. -/
theorem canonicalRun_refines [h : HashModel]
    (seed : Node) (n : Nat) (chunks : List (Slice U8)) (s : Cuts.NodeState)
    (hc : ∀ c ∈ chunks, c.length = 704) (hbound : n + chunks.length ≤ 7) :
    Cuts.canonicalRun seed n chunks s ⦃ out =>
      state (n + chunks.length) out =
        (chunks.map (fun c => Slh.bytes c.val)).foldl
          (Stages.layerStep h.sha256 (Slh.bytes seed.val)) (state n s) ⦄ := by
  induction chunks generalizing n s with
  | nil => simp [Cuts.canonicalRun]
  | cons c cs ih =>
    have hb := Cuts.layerByte_val n (by simp_all; omega)
    unfold Cuts.canonicalRun
    step with canonicalStep_refines seed (Cuts.layerByte n) c s (hc c (by simp))
      as ⟨out, ho⟩
    step with ih (n + 1) out (fun c h => hc c (by simp [h])) (by simp_all; omega)
      as ⟨last, he⟩
    simp only [hb] at ho
    simp only [List.map_cons, List.foldl_cons, ← ho]
    convert he using 1; congr 1; simp [List.length_cons, Nat.add_assoc, Nat.add_comm]

/-- A successful advance computes the corresponding segment of the FIPS hypertree fold. -/
theorem advance_refines [h : HashModel]
    (seed : Node) (p : basalt_slh.Progress) (bytes : Slice U8)
    (chunks : List (Slice U8)) (hc : ∀ c ∈ chunks, c.length = 704)
    (hbytes : bytes.val = Cuts.chunkBytes chunks) (hne : chunks ≠ [])
    (hbound : p.layers.val + chunks.length ≤ 7) :
    basalt_slh.advance seed p bytes ⦃ r => ∃ q, r = some q ∧
      state q.layers.val (q.node, q.tree, q.leaf) =
        (chunks.map (fun c => Slh.bytes c.val)).foldl
          (Stages.layerStep h.sha256 (Slh.bytes seed.val))
          (state p.layers.val (p.node, p.tree, p.leaf)) ⦄ := by
  apply WP.spec_mono (Cuts.advance_chunks seed p bytes chunks hc hbytes hne hbound)
  rintro r ⟨q, hr, hrun, hcount⟩
  have he := canonicalRun_refines seed p.layers.val chunks
    (p.node, p.tree, p.leaf) hc hbound
  rw [hrun] at he
  simp only [WP.spec_ok] at he
  exact ⟨q, hr, hcount ▸ he⟩


/-- The actual seed-copy helper returns the first sixteen public-key bytes. -/
theorem seed_bytes [HashModel] (pk : Array U8 32#usize) :
    basalt_slh.seed pk ⦃ r => r.val = pk.val.take 16 ⦄ := by
  unfold basalt_slh.seed
  step*
  simp_all [Array.to_slice_mut, Array.to_slice, Array.repeat, List.setSlice!]

private theorem cut_slice (xs : Spec.Bytes) (start count len : Nat)
    (h : start + count ≤ len) :
    Spec.slice xs start count = Spec.slice (xs.take len) start count := by
  simp [Spec.slice, List.drop_take, List.take_take,
    Nat.min_eq_left (by omega : count ≤ len-start)]

/-- The head's actual digest, initialized scratch, and FORS call. -/
theorem begin_refines [h : HashModel]
    (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256) (hh : head.length = 2928) :
    basalt_slh.begin pk ctx msg head ⦃ r => ∃ p, r = some p ∧ p.layers = 0#u8 ∧
      p.tree.val = Spec.toInt (Spec.slice (Verification.headDigest h.sha256 pk ctx msg head) 21 7) % 2^54 ∧
      p.leaf.val = Spec.toInt (Spec.slice (Verification.headDigest h.sha256 pk ctx msg head) 28 2) % 512 ∧
      Slh.bytes p.node.val = Spec.forsPkFromSig h.sha256
        (Spec.slice (Slh.bytes head.val) 16 2912)
        ((Verification.headDigest h.sha256 pk ctx msg head).take 21)
        ((Slh.bytes pk.val).take 16)
        { tree := p.tree.val, kind := 3, keypair := p.leaf.val } ⦄ := by
  have hnode : basalt_slh.begin pk ctx msg head ⦃ r => ∃ p, r = some p ∧
      Slh.bytes p.node.val = Spec.forsPkFromSig h.sha256
        (Spec.slice (Slh.bytes head.val) 16 2912)
        ((Verification.headDigest h.sha256 pk ctx msg head).take 21)
        ((Slh.bytes pk.val).take 16)
        { tree := p.tree.val, kind := 3, keypair := p.leaf.val } ⦄ := by
    have hc' : ¬ ctx.len > 255#usize := by scalar_tac
    have hm' : ¬ msg.len > 256#usize := by scalar_tac
    have hh' : head.len = basalt_slh.HEAD_LEN := by unfold basalt_slh.HEAD_LEN; scalar_tac
    simp only [basalt_slh.begin, hc', hm', hh', ite_false,
      bne_self_eq_false, Bool.false_eq_true]
    step with Slh.Framing.message_digest_hMsg pk ctx msg head hc hm (by omega) as ⟨d, hd⟩
    step with Slh.Indices.digest_indices_exact d as ⟨tree, leaf, ht, hl, htree, hleaf⟩
    step as ⟨seed, hs⟩
    have hslen : seed.length = 16 := by scalar_tac
    step with Stages.seeded_initialization seed hslen as ⟨block, hb⟩
    step with fors seed block head d tree leaf hslen hb hh as ⟨node, rest, hn⟩
    refine ⟨_, rfl, ?_⟩
    have hdt : (Slh.bytes d.val).take 21 =
        (Verification.headDigest h.sha256 pk ctx msg head).take 21 := by
      calc
        _ = ((Slh.bytes d.val).take 30).take 21 := by simp [List.take_take]
        _ = _ := congrArg (List.take 21) hd
    rw [hdt] at hn
    simpa [hs, Slh.bytes, List.slice, Array.to_slice] using hn
  apply WP.spec_mono (WP.spec_and (Verification.begin_indices pk ctx msg head hc hm hh) hnode)
  rintro r ⟨⟨p, hp, hz, ht, hl⟩, q, hq, hn⟩
  have he : p = q := Option.some.inj (hp.symm.trans hq)
  subst q
  exact ⟨p, hp, hz, ht, hl, hn⟩

/-- A bounded slice of the original Rust signature, with no extra caller input. -/
def signatureSlice (sig : Array U8 7856#usize) (start count : Nat) : Slice U8 :=
  Slice.from ((sig.val.drop start).take count) (by
    have hl : sig.val.length = 7856 := by scalar_tac
    have hb : 7856 ≤ Usize.max := by scalar_tac
    simp only [List.length_take, List.length_drop]
    omega)

@[simp] theorem signatureSlice_val (sig : Array U8 7856#usize) (start count : Nat) :
    (signatureSlice sig start count).val = (sig.val.drop start).take count := by
  simp [signatureSlice]

def signatureLayers (sig : Array U8 7856#usize) : List (Slice U8) :=
  (List.range 7).map fun i => signatureSlice sig (2928 + i*704) 704

@[simp] theorem signatureLayers_length (sig : Array U8 7856#usize) :
    (signatureLayers sig).length = 7 := by simp [signatureLayers]

theorem signatureLayers_width (sig : Array U8 7856#usize) :
    ∀ c ∈ signatureLayers sig, c.length = 704 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  have hi' : i < 7 := List.mem_range.mp hi
  have hl : sig.val.length = 7856 := by scalar_tac
  simp only [Slice.length, signatureSlice_val, List.length_take, List.length_drop]
  omega

theorem signatureLayers_bytes (sig : Array U8 7856#usize) :
    (signatureLayers sig).map (fun c => Slh.bytes c.val) =
      Stages.layerSlices ((Slh.bytes sig.val).drop 2928) := by
  simp only [signatureLayers, List.map_map, Stages.layerSlices]
  apply List.map_congr_left
  intro i hi
  simp [signatureSlice, Spec.slice, Slh.bytes, List.drop_drop, Nat.add_comm]

/-- Seven 704-byte layers exhaust the original 7856-byte signature after its head. -/
theorem signatureLayers_flatten (sig : Array U8 7856#usize) :
    Cuts.chunkBytes (signatureLayers sig) = sig.val.drop 2928 := by
  apply List.ext_getElem
  · rw [Cuts.chunkBytes_length _ (signatureLayers_width sig), signatureLayers_length]
    have hl : sig.val.length = 7856 := by scalar_tac
    simp [hl]
  · intro j hj hk
    have hlen : (Cuts.chunkBytes (signatureLayers sig)).length = 4928 := by
      rw [Cuts.chunkBytes_length _ (signatureLayers_width sig), signatureLayers_length]
    have hj' : j < 4928 := by omega
    have hc := Cuts.chunkBytes_at (signatureLayers sig) (signatureLayers_width sig)
      (j / 704) (by simp; omega)
    have he := congrArg (fun xs => xs[j % 704]?) hc
    simp only [signatureLayers, List.getElem_map, List.getElem_range,
      signatureSlice_val] at he
    simp only [List.getElem?_take, List.getElem?_drop] at he
    have hr : j % 704 < 704 := Nat.mod_lt _ (by decide)
    simp only [hr, ↓reduceIte] at he
    have hjdecomp : j / 704 * 704 + j % 704 = j := by omega
    have he' : (Cuts.chunkBytes (signatureLayers sig))[j]? = (sig.val.drop 2928)[j]? := by
      simpa [signatureLayers, hjdecomp, Nat.add_assoc] using he
    simpa only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk,
      Option.some.injEq] using he'


/-- The FIPS expression uses the very same head, indices, and FORS node. -/
theorem spec_from_begin [h : HashModel]
    (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (sig : Array U8 7856#usize) (p : basalt_slh.Progress)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ 256)
    (hhead : head.val = sig.val.take 2928)
    (ht : p.tree.val = Spec.toInt (Spec.slice (Verification.headDigest h.sha256 pk ctx msg head) 21 7) % 2^54)
    (hl : p.leaf.val = Spec.toInt (Spec.slice (Verification.headDigest h.sha256 pk ctx msg head) 28 2) % 512)
    (hn : Slh.bytes p.node.val = Spec.forsPkFromSig h.sha256
        (Spec.slice (Slh.bytes head.val) 16 2912)
        ((Verification.headDigest h.sha256 pk ctx msg head).take 21)
        ((Slh.bytes pk.val).take 16)
        { tree := p.tree.val, kind := 3, keypair := p.leaf.val }) :
    Spec.slhVerify h.sha256 (Slh.bytes pk.val) (Slh.bytes ctx.val)
      (Slh.bytes msg.val) (Slh.bytes sig.val) =
    Spec.htVerify h.sha256 (Slh.bytes p.node.val) ((Slh.bytes sig.val).drop 2928)
      ((Slh.bytes pk.val).take 16) p.tree.val p.leaf.val ((Slh.bytes pk.val).drop 16) := by
  have hpk : (Slh.bytes pk.val).length = 32 := by simp only [Slh.bytes, List.length_map]; scalar_tac
  have hsig : (Slh.bytes sig.val).length = 7856 := by simp only [Slh.bytes, List.length_map]; scalar_tac
  have hctx : (Slh.bytes ctx.val).length ≤ 255 := by simpa [Slh.bytes] using hc
  have hmsg : (Slh.bytes msg.val).length ≤ 256 := by simpa [Slh.bytes] using hm
  have hd : Verification.headDigest h.sha256 pk ctx msg head =
      Spec.hMsg h.sha256 ((Slh.bytes sig.val).take 16) ((Slh.bytes pk.val).take 16)
        ((Slh.bytes pk.val).drop 16)
        ([0, UInt8.ofNat ctx.length] ++ Slh.bytes ctx.val ++ Slh.bytes msg.val) := by
    simp [Verification.headDigest, hhead, Slh.bytes, List.take_take]
  have hs : Spec.slice (Slh.bytes head.val) 16 2912 =
      Spec.slice (Slh.bytes sig.val) 16 2912 := by
    rw [hhead]
    simpa [Slh.bytes] using (cut_slice (Slh.bytes sig.val) 16 2912 2928 (by omega)).symm
  rw [hn, hs, ht, hl, hd]
  have hcl : (Slh.bytes ctx.val).length = ctx.length := by simp [Slh.bytes, Slice.length]
  have hml : (Slh.bytes msg.val).length = msg.length := by simp [Slh.bytes, Slice.length]
  simp only [Spec.slhVerify, hcl, hml, show ¬ ctx.length > 255 by omega,
    show ¬ msg.length > 256 by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Spec.slhVerifyInternal,
    hsig, hpk, bne_self_eq_false]

/-- Whole verification computes the SHA2-128s verification function on every public input. -/
theorem verify_eq_spec [h : HashModel]
    (pk : Array U8 32#usize) (ctx msg : Slice U8) (sig : Array U8 7856#usize) :
    basalt_slh.verify pk ctx msg sig = .ok
      (Spec.slhVerify h.sha256 (Slh.bytes pk.val) (Slh.bytes ctx.val)
        (Slh.bytes msg.val) (Slh.bytes sig.val)) := by
  by_cases hc : ctx.length ≤ 255
  · by_cases hm : msg.length ≤ 256
    · apply Verification.eq_ok_of_spec
      unfold basalt_slh.verify basalt_slh.HEAD_LEN
      step as ⟨head, hh⟩
      have hh' : head.val = sig.val.take 2928 := by
        simpa [List.slice, Array.to_slice] using hh
      have hhLen : head.length = 2928 := by scalar_tac
      step with begin_refines pk ctx msg head hc hm hhLen as ⟨first, p, hp, hz, ht, hl, hn⟩
      simp only [hp]
      step with seed_bytes as ⟨seed, hs⟩
      step as ⟨tail, htail⟩
      have htail' : tail.val = sig.val.drop 2928 := by simpa [Array.to_slice] using htail
      step with advance_refines seed p tail (signatureLayers sig)
        (signatureLayers_width sig) (htail'.trans (signatureLayers_flatten sig).symm)
        (by intro he; have := signatureLayers_length sig; simp [he] at this)
        (by simp [hz]) as ⟨last, q, hq, hfold⟩
      simp only [hq]
      rw [Verification.complete_result]
      simp only [WP.spec_ok]
      have hfold' := hfold
      rw [signatureLayers_bytes] at hfold'
      have hseed : Slh.bytes seed.val = (Slh.bytes pk.val).take 16 := by simp [hs, Slh.bytes]
      rw [hseed] at hfold'
      have hzero : p.layers.val = 0 := by rw [hz]; rfl
      have hqcount := congrArg Stages.LayerState.layer hfold'
      simp only [state, Stages.layer_fold_count, Stages.layerSlices, List.length_map,
        List.length_range, hzero] at hqcount
      have hqseven : q.layers = 7#u8 := by scalar_tac
      have hnode := congrArg Stages.LayerState.node hfold'
      rw [spec_from_begin pk ctx msg head sig p hc hm hh' ht hl hn,
        Stages.htVerify_fold]
      simp only [state, hzero] at hnode
      rw [← hnode]
      have heq : (pk.val.drop 16 = q.node.val) ↔
          ((Slh.bytes q.node.val) = (Slh.bytes pk.val).drop 16) := by
        constructor
        · intro he; simp [← he, Slh.bytes]
        · intro he
          apply Slh.Binding.bytes_injective
          simpa [Slh.bytes] using he.symm
      simp only [hqseven, true_and, heq]
      apply Bool.eq_iff_iff.mpr
      simp
    · rw [Verification.invalid_length pk ctx msg sig (Or.inr (by omega))]
      congr 1
      simp [Spec.slhVerify, Slh.bytes, Slice.length, show 256 < msg.val.length from (by change 256 < msg.length; omega)]
  · rw [Verification.invalid_length pk ctx msg sig (Or.inl (by omega))]
    congr 1
    simp [Spec.slhVerify, Slh.bytes, Slice.length, show 255 < ctx.val.length from (by change 255 < ctx.length; omega)]

/-- Actual grouped public calls have the same FIPS result for every consecutive cut. -/
theorem verifyPackets_eq_spec [h : HashModel]
    (pk : Array U8 32#usize) (ctx msg head tail : Slice U8)
    (sig : Array U8 7856#usize) (packets : List Cuts.Packet)
    (hhead : head.val = sig.val.take 2928) (htail : tail.val = sig.val.drop 2928)
    (hv : ∀ packet ∈ packets, Cuts.Packet.Valid packet)
    (hbytes : tail.val = Cuts.chunkBytes (Cuts.packetChunks packets))
    (hseven : (Cuts.packetChunks packets).length = 7) :
    Cuts.verifyPackets pk ctx msg head packets = .ok
      (Spec.slhVerify h.sha256 (Slh.bytes pk.val) (Slh.bytes ctx.val)
        (Slh.bytes msg.val) (Slh.bytes sig.val)) := by
  rw [← Cuts.verify_reassembled pk ctx msg head tail sig packets hhead htail hv hbytes hseven]
  exact verify_eq_spec pk ctx msg sig

end Slh.Whole
