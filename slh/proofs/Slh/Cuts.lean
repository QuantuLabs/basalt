import Slh.Scratch
import Slh.Public

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Cuts

abbrev NodeState := Array U8 16#usize × U64 × U32

/-- Each reference transition runs the extracted XMSS on freshly initialized scratch,
then runs the extracted index update. -/
def canonicalStep [HashModel] (seed : Array U8 16#usize) (layer : U8)
    (sig : Slice U8) (s : NodeState) : Result NodeState := do
  let block ← basalt_slh.seeded seed.to_slice
  let (node, _) ← basalt_slh.xmss_pk block sig s.1 layer s.2.1 s.2.2
  let (tree, leaf) ← basalt_slh.next_layer s.2.1
  .ok (node, tree, leaf)

@[step] theorem canonicalStep_total [HashModel] (seed : Array U8 16#usize)
    (layer : U8) (sig : Slice U8) (s : NodeState) (hs : sig.length = 704) :
    canonicalStep seed layer sig s ⦃ _ => True ⦄ := by
  unfold canonicalStep
  step with Slh.Stages.seeded_prefix
  step with Slh.Trees.xmss_pk_total
  step with Slh.Stages.next_layer_spec

theorem spec_exists {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
  cases m using Result.cases <;> simp_all

/-- Prefix-related scratch returns the same node as initialized scratch. -/
theorem xmss_reference [HashModel]
    (seed : Array U8 16#usize) (block fresh : Array U8 646#usize)
    (sig : Slice U8) (node : Array U8 16#usize) (layer : U8) (tree : U64) (leaf : U32)
    (hs : sig.length = 704) (hb : Slh.Stages.ScratchPrefix seed block)
    (hf : Slh.Stages.ScratchPrefix seed fresh)
    (ref : Array U8 16#usize × Array U8 646#usize)
    (he : basalt_slh.xmss_pk fresh sig node layer tree leaf = .ok ref) :
    basalt_slh.xmss_pk block sig node layer tree leaf ⦃ out =>
      out.1 = ref.1 ∧ Slh.Stages.ScratchPrefix seed out.2 ⦄ := by
  obtain ⟨n, out, ha, hc, hprefix, _⟩ := Slh.Scratch.xmss_pk_scratch_independent
    block fresh sig node layer tree leaf (by simpa [Slice.length] using hs.ge) (hb.trans hf.symm)
  have href : ref = (n, out) := Result.ok_injective (he.symm.trans hc)
  rw [href]
  simpa only [ha, WP.spec_ok, Slh.Stages.ScratchPrefix] using
    And.intro (rfl : n = n) (hprefix.trans hb)

/-- The state invariant is transported through each actual extracted body call.
Its only operational closure is on one canonical XMSS/index transition. -/
theorem advance_body_invariant [HashModel]
    (seed : Array U8 16#usize) (old : U8) (bytes : Slice U8) (count j : Usize)
    (block : Array U8 646#usize) (node : Array U8 16#usize) (tree : U64) (leaf : U32)
    (P : Nat → NodeState → Prop)
    (hlen : count.val * 704 ≤ bytes.length) (hcount : old.val + count.val ≤ 7)
    (hj : j.val ≤ count.val) (hb : Slh.Stages.ScratchPrefix seed block)
    (hp : P j.val (node, tree, leaf))
    (close : ∀ (k : Usize) (s : NodeState) (sig : Slice U8) (layer : U8),
      k.val < count.val → P k.val s →
      sig.val = (bytes.val.drop (k.val * 704)).take 704 →
      layer.val = old.val + k.val →
      canonicalStep seed layer sig s ⦃ out => P (k.val + 1) out ⦄) :
    basalt_slh.advance_loop.body old bytes count block node tree leaf j ⦃ r =>
      match r with
      | .done out => j.val = count.val ∧ P count.val out
      | .cont out => out.2.2.2.2.val = j.val + 1 ∧
          out.2.2.2.2.val ≤ count.val ∧
          Slh.Stages.ScratchPrefix seed out.1 ∧
          P out.2.2.2.2.val (out.2.1, out.2.2.1, out.2.2.2.1) ⦄ := by
  unfold basalt_slh.advance_loop.body basalt_slh.LAYER_LEN
  split
  · step as ⟨start, hstart⟩
    step as ⟨stop, hstop⟩
    step as ⟨sig, hsig⟩
    step as ⟨offset, hoffset⟩
    step as ⟨layer, hlayer⟩
    have hsiglen : sig.length = 704 := by scalar_tac
    have hlayer' : layer.val = old.val + j.val := by scalar_tac
    have hsig' : sig.val = (bytes.val.drop (j.val * 704)).take 704 := by
      simpa only [List.slice, hstart, hstop, Nat.add_sub_cancel_left] using hsig
    have hc := close j (node, tree, leaf) sig layer (by scalar_tac) hp hsig' hlayer'
    obtain ⟨fresh, hfreshEq, hfresh⟩ := spec_exists (Slh.Stages.seeded_prefix seed)
    obtain ⟨⟨refNode, refBlock⟩, href, _⟩ := spec_exists
      (Slh.Trees.xmss_pk_total fresh sig node layer tree leaf
        (by simpa [Slice.length] using hsiglen.ge))
    obtain ⟨⟨nt, nl⟩, hnext, _⟩ := spec_exists (Slh.Stages.next_layer_spec tree)
    simp only [canonicalStep, hfreshEq, href, hnext, bind_ok, bind_tc_ok] at hc
    obtain ⟨⟨actualNode, actualBlock⟩, hactualEq, hactual⟩ := spec_exists
      (xmss_reference seed block fresh sig node layer tree leaf hsiglen hb hfresh (refNode, refBlock) href)
    rw [hactualEq, hnext]
    simp only [bind_ok, bind_tc_ok]
    step as ⟨j', hj'⟩
    refine ⟨hj', by scalar_tac, hactual.2, ?_⟩
    have hnode : actualNode = refNode := hactual.1
    rw [hnode]
    simpa [hj'] using hc
  · simp only [WP.spec_ok]
    have he : j.val = count.val := by scalar_tac
    exact ⟨he, he ▸ hp⟩

/-- Bytes supplied to advance are the ordered flattening of whole layer slices. -/
def chunkBytes (chunks : List (Slice U8)) : List U8 :=
  (chunks.map Slice.val).flatten

theorem chunkBytes_length (chunks : List (Slice U8))
    (hc : ∀ c ∈ chunks, c.length = 704) :
    (chunkBytes chunks).length = chunks.length * 704 := by
  induction chunks with
  | nil => simp [chunkBytes]
  | cons c cs ih =>
    have hlen : c.val.length = 704 := hc c (by simp)
    have ht := ih (fun x hx => hc x (by simp [hx]))
    change (c.val ++ chunkBytes cs).length = (c :: cs).length * 704
    rw [List.length_append, hlen, ht, List.length_cons]
    omega

/-- The sub-slice read by iteration k is exactly chunk k. -/
theorem chunkBytes_at (chunks : List (Slice U8))
    (hc : ∀ c ∈ chunks, c.length = 704) (k : Nat) (hk : k < chunks.length) :
    ((chunkBytes chunks).drop (k * 704)).take 704 = (chunks[k]).val := by
  induction chunks generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    have hlen : c.val.length = 704 := hc c (by simp)
    have ht : ∀ x ∈ cs, x.length = 704 := fun x hx => hc x (by simp [hx])
    cases k with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      simp [chunkBytes, List.take_append, hlen, List.take_of_length_le]
    | succ k =>
      have hkle : c.val.length ≤ (k + 1) * 704 := by omega
      simp only [chunkBytes, List.map_cons, List.flatten_cons, Nat.succ_mul]
      rw [List.drop_append]
      rw [List.drop_eq_nil_of_le (by omega : c.val.length ≤ k * 704 + 704), List.nil_append]
      simpa [chunkBytes, hlen, List.getElem_cons_succ] using ih ht k (by simpa using hk)

/-- A byte layer index; the operational bridge uses it only below seven. -/
def layerByte (n : Nat) : U8 := U8.ofNat (n % 256) (by scalar_tac)

theorem layerByte_val (n : Nat) (hn : n ≤ 7) : (layerByte n).val = n := by
  simp [layerByte]
  omega

/-- Canonical execution uses actual extracted per-layer calls, retaining no scratch. -/
def canonicalRun [HashModel] (seed : Array U8 16#usize) :
    Nat → List (Slice U8) → NodeState → Result NodeState
  | _, [], s => .ok s
  | n, c :: cs, s => do
      let next ← canonicalStep seed (layerByte n) c s
      canonicalRun seed (n + 1) cs next

/-- Operational sequencing of the canonical extracted calls. -/
theorem canonicalRun_append [HashModel] (seed : Array U8 16#usize)
    (n : Nat) (a b : List (Slice U8)) (s : NodeState) :
    canonicalRun seed n (a ++ b) s = (do
      let mid ← canonicalRun seed n a s
      canonicalRun seed (n + a.length) b mid) := by
  induction a generalizing n s with
  | nil => simp [canonicalRun]
  | cons c cs ih =>
    simp only [List.cons_append, canonicalRun, ih, bind_assoc_eq, List.length_cons]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Operational induction for the extracted loop, measured by remaining layers. -/
theorem advance_loop_invariant [HashModel]
    (seed : Array U8 16#usize) (old : U8) (bytes : Slice U8) (count j : Usize)
    (block : Array U8 646#usize) (node : Array U8 16#usize) (tree : U64) (leaf : U32)
    (P : Nat → NodeState → Prop)
    (hlen : count.val * 704 ≤ bytes.length) (hcount : old.val + count.val ≤ 7)
    (hj : j.val ≤ count.val) (hb : Slh.Stages.ScratchPrefix seed block)
    (hp : P j.val (node, tree, leaf))
    (close : ∀ (k : Usize) (s : NodeState) (sig : Slice U8) (layer : U8),
      k.val < count.val → P k.val s →
      sig.val = (bytes.val.drop (k.val * 704)).take 704 →
      layer.val = old.val + k.val →
      canonicalStep seed layer sig s ⦃ out => P (k.val + 1) out ⦄) :
    basalt_slh.advance_loop old bytes count block node tree leaf j
      ⦃ out => P count.val out ⦄ := by
  unfold basalt_slh.advance_loop
  apply loop.spec_decr_nat (fun p => count.val - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ count.val ∧ Slh.Stages.ScratchPrefix seed p.1 ∧
      P p.2.2.2.2.val (p.2.1, p.2.2.1, p.2.2.2.1))
    (fun out => P count.val out) _ _ ?_ ⟨hj, hb, hp⟩
  rintro ⟨b, n, t, l, k⟩ ⟨hk, hprefix, hstate⟩
  apply WP.spec_mono (advance_body_invariant seed old bytes count k b n t l P
    hlen hcount hk hprefix hstate close)
  intro r hr
  cases r with
  | done out => exact hr.2
  | cont out =>
    simp only at hr ⊢
    exact ⟨⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩, by omega⟩

/-- Actual advance-loop output agrees with canonical execution of every supplied chunk.
The invariant at iteration k is execution of List.take k; the next read uses List.drop. -/
theorem advance_loop_chunks [HashModel]
    (seed : Array U8 16#usize) (old : U8) (bytes : Slice U8) (count : Usize)
    (chunks : List (Slice U8)) (initial : NodeState)
    (block : Array U8 646#usize)
    (hc : ∀ c ∈ chunks, c.length = 704)
    (hbytes : bytes.val = chunkBytes chunks) (hn : count.val = chunks.length)
    (hbound : old.val + count.val ≤ 7) (hb : Slh.Stages.ScratchPrefix seed block) :
    basalt_slh.advance_loop old bytes count block initial.1 initial.2.1 initial.2.2 0#usize
      ⦃ out => canonicalRun seed old.val chunks initial = .ok out ⦄ := by
  have hlen : count.val * 704 ≤ bytes.length := by
    simp [Slice.length, hbytes, hn, chunkBytes_length chunks hc]
  apply WP.spec_mono (advance_loop_invariant seed old bytes count 0#usize block
    initial.1 initial.2.1 initial.2.2
    (fun k s => canonicalRun seed old.val (chunks.take k) initial = .ok s)
    hlen hbound (by simp) hb (by simp [canonicalRun]) ?_)
  · intro out hout
    simpa [hn] using hout
  · intro k state sig layer hk hp hsig hlayer
    have hki : k.val < chunks.length := by omega
    have hce : sig = chunks[k.val] := by
      apply (Slice.eq_iff _ _).mpr
      rw [hsig, hbytes, chunkBytes_at chunks hc k.val hki]
    have hle : layer = layerByte (old.val + k.val) := by
      have hv := layerByte_val (old.val + k.val) (by omega)
      scalar_tac
    have hs : sig.length = 704 := by rw [hce]; exact hc _ (List.getElem_mem _)
    obtain ⟨out, hout, _⟩ := spec_exists (canonicalStep_total seed layer sig state hs)
    rw [hout]
    simp only [WP.spec_ok]
    rw [List.take_succ_eq_append_getElem hki, canonicalRun_append, hp]
    simp only [bind_ok, canonicalRun, List.length_take, Nat.min_eq_left (Nat.le_of_lt hki)]
    rw [← hle, ← hce, hout]
    simp

/-- Actual advance returns all four Progress fields from canonical chunk execution. -/
theorem advance_chunks [HashModel]
    (seed : Array U8 16#usize) (p : basalt_slh.Progress) (bytes : Slice U8)
    (chunks : List (Slice U8))
    (hc : ∀ c ∈ chunks, c.length = 704)
    (hbytes : bytes.val = chunkBytes chunks) (hne : chunks ≠ [])
    (hbound : p.layers.val + chunks.length ≤ 7) :
    basalt_slh.advance seed p bytes ⦃ r => ∃ q, r = some q ∧
      canonicalRun seed p.layers.val chunks (p.node, p.tree, p.leaf) =
        .ok (q.node, q.tree, q.leaf) ∧
      q.layers.val = p.layers.val + chunks.length ⦄ := by
  have hlength : bytes.length = chunks.length * 704 := by
    simp [Slice.length, hbytes, chunkBytes_length chunks hc]
  have hpositive : 0 < chunks.length := List.length_pos_iff.mpr hne
  unfold basalt_slh.advance basalt_slh.LAYER_LEN basalt_slh.LAYERS
  step as ⟨count, hcount⟩
  have hn : count.val = chunks.length := by scalar_tac
  have hstage : ¬ p.layers ≥ 7#u8 := by scalar_tac
  have hcountzero : count ≠ 0#usize := by scalar_tac
  simp only [hstage, hcountzero, ↓reduceIte]
  step as ⟨rem, hrem⟩
  have hremzero : rem = 0#usize := by scalar_tac
  simp only [hremzero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨remaining, hremaining⟩
  step as ⟨remainingSize, hremainingSize⟩
  have hfit : ¬ count > remainingSize := by scalar_tac
  simp only [hfit, ↓reduceIte]
  simp only [lift, bind_ok]
  step with Slh.Stages.seeded_prefix as ⟨block, hblock⟩
  step with advance_loop_chunks seed p.layers bytes count chunks
    (p.node, p.tree, p.leaf) block hc hbytes hn (by omega) hblock
    as ⟨node, tree, leaf, hrun⟩
  step as ⟨added, hadded⟩
  exact ⟨_, rfl, hrun, by scalar_tac⟩

/-- Each packet pairs the actual advance input with its consecutive layer slices. -/
abbrev Packet := Slice U8 × List (Slice U8)

def Packet.Valid (packet : Packet) : Prop :=
  packet.2 ≠ [] ∧ packet.1.val = chunkBytes packet.2 ∧
    ∀ c ∈ packet.2, c.length = 704

def packetChunks (packets : List Packet) : List (Slice U8) :=
  (packets.map Prod.snd).flatten

/-- The actual public advance function is called once per packet. -/
def advancePackets [HashModel] (seed : Array U8 16#usize) :
    basalt_slh.Progress → List Packet → Result (Option basalt_slh.Progress)
  | p, [] => .ok (some p)
  | p, packet :: packets => do
      let next ← basalt_slh.advance seed p packet.1
      match next with
      | none => .ok none
      | some q => advancePackets seed q packets

/-- Any consecutive nonempty grouping has the same canonical actual-call execution. -/
theorem advance_packets [HashModel]
    (seed : Array U8 16#usize) (packets : List Packet) (p : basalt_slh.Progress)
    (hv : ∀ packet ∈ packets, Packet.Valid packet)
    (hbound : p.layers.val + (packetChunks packets).length ≤ 7) :
    advancePackets seed p packets ⦃ r => ∃ q, r = some q ∧
      canonicalRun seed p.layers.val (packetChunks packets) (p.node, p.tree, p.leaf) =
        .ok (q.node, q.tree, q.leaf) ∧
      q.layers.val = p.layers.val + (packetChunks packets).length ⦄ := by
  induction packets generalizing p with
  | nil => simp [advancePackets, packetChunks, canonicalRun]
  | cons packet packets ih =>
    obtain ⟨hne, hbytes, hc⟩ := hv packet (by simp)
    have htail : ∀ g ∈ packets, Packet.Valid g := fun g hg => hv g (by simp [hg])
    have hparts : packetChunks (packet :: packets) = packet.2 ++ packetChunks packets := by
      simp [packetChunks]
    rw [hparts] at hbound ⊢
    unfold advancePackets
    obtain ⟨someQ, hcall, q, heq, hrun, hcount⟩ := spec_exists
      (advance_chunks seed p packet.1 packet.2 hc hbytes hne (by simp_all; omega))
    subst someQ
    simp only [hcall, bind_ok, bind_tc_ok]
    obtain ⟨out, hout, r, hr, hrest, hlayers⟩ := spec_exists
      (ih q htail (by simp_all; omega))
    rw [hout]
    simp only [WP.spec_ok]
    refine ⟨r, hr, ?_, ?_⟩
    · rw [canonicalRun_append, hrun]
      simpa only [bind_ok, bind_tc_ok, ← hcount] using hrest
    · simp only [List.length_append]
      omega

theorem progress_ext (p q : basalt_slh.Progress)
    (hn : p.node = q.node) (ht : p.tree = q.tree) (hf : p.leaf = q.leaf)
    (hl : p.layers.val = q.layers.val) : p = q := by
  have he : p.layers = q.layers := by scalar_tac
  cases p
  cases q
  simp_all

theorem packetChunks_whole (packets : List Packet)
    (hv : ∀ packet ∈ packets, Packet.Valid packet) :
    ∀ c ∈ packetChunks packets, c.length = 704 := by
  induction packets with
  | nil => simp [packetChunks]
  | cons packet packets ih =>
    have hp := (hv packet (by simp)).2.2
    have ht := ih (fun p h => hv p (by simp [h]))
    intro c hc
    have hm : c ∈ packet.2 ∨ c ∈ packetChunks packets := by
      simpa [packetChunks] using hc
    exact hm.elim (hp c) (ht c)

/-- Equality of actual bind results and every Progress field for arbitrary groups. -/
theorem advance_composition [HashModel]
    (seed : Array U8 16#usize) (packets : List Packet) (p : basalt_slh.Progress)
    (bytes : Slice U8) (hv : ∀ packet ∈ packets, Packet.Valid packet)
    (hne : packets ≠ []) (hbytes : bytes.val = chunkBytes (packetChunks packets))
    (hbound : p.layers.val + (packetChunks packets).length ≤ 7) :
    advancePackets seed p packets = basalt_slh.advance seed p bytes := by
  have hchunks : packetChunks packets ≠ [] := by
    cases packets with
    | nil => exact False.elim (hne rfl)
    | cons packet packets =>
      have hn := (hv packet (by simp)).1
      have hlen : 0 < packet.2.length := List.length_pos_iff.mpr hn
      intro he
      have he' : packet.2 ++ packetChunks packets = [] := by simpa [packetChunks] using he
      have hz := congrArg List.length he'
      simp only [List.length_append, List.length_nil] at hz
      omega
  obtain ⟨left, hleft, q, hq, hrun, hcount⟩ := spec_exists
    (advance_packets seed packets p hv hbound)
  obtain ⟨right, hright, r, hr, hrun', hcount'⟩ := spec_exists
    (advance_chunks seed p bytes (packetChunks packets)
      (packetChunks_whole packets hv) hbytes hchunks hbound)
  have he : (q.node, q.tree, q.leaf) = (r.node, r.tree, r.leaf) := by
    rw [hrun] at hrun'
    simpa using hrun'
  have hqr : q = r := progress_ext q r (congrArg Prod.fst he)
    (congrArg (fun s : NodeState => s.2.1) he)
    (congrArg (fun s : NodeState => s.2.2) he) (by omega)
  rw [hleft, hright, hq, hr, hqr]

/-- Finishing grouped verification uses the exact same extracted complete call. -/
def finish [HashModel] (pk : Array U8 32#usize)
    (run : Result (Option basalt_slh.Progress)) : Result Bool := do
  let p ← run
  match p with
  | none => .ok false
  | some p => basalt_slh.complete pk p

theorem complete_composition [HashModel]
    (seed : Array U8 16#usize) (packets : List Packet) (p : basalt_slh.Progress)
    (pk : Array U8 32#usize) (bytes : Slice U8)
    (hv : ∀ packet ∈ packets, Packet.Valid packet) (hne : packets ≠ [])
    (hbytes : bytes.val = chunkBytes (packetChunks packets))
    (hbound : p.layers.val + (packetChunks packets).length ≤ 7) :
    finish pk (advancePackets seed p packets) = finish pk (basalt_slh.advance seed p bytes) := by
  rw [advance_composition seed packets p bytes hv hne hbytes hbound]

/-- The same public head, seed and finish calls with consecutive groups of signature layers. -/
def verifyPackets [HashModel] (pk : Array U8 32#usize) (ctx msg head : Slice U8)
    (packets : List Packet) : Result Bool := do
  let first ← basalt_slh.begin pk ctx msg head
  match first with
  | none => .ok false
  | some p =>
    let seed ← basalt_slh.seed pk
    finish pk (advancePackets seed p packets)

/-- Whole and staged verification agree for every partition of the seven signature layers. -/
theorem verify_reassembled [HashModel] (pk : Array U8 32#usize) (ctx msg head bytes : Slice U8)
    (sig : Array U8 7856#usize) (packets : List Packet)
    (hhead : head.val = sig.val.take 2928) (htail : bytes.val = sig.val.drop 2928)
    (hv : ∀ packet ∈ packets, Packet.Valid packet)
    (hbytes : bytes.val = chunkBytes (packetChunks packets))
    (hseven : (packetChunks packets).length = 7) :
    basalt_slh.verify pk ctx msg sig = verifyPackets pk ctx msg head packets := by
  have hne : packets ≠ [] := by
    intro he
    simp [he, packetChunks] at hseven
  have hh : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) sig
      { «end» := 2928#usize } ⦃ s => s.val = sig.val.take 2928 ⦄ := by
    step*
    simpa [List.slice, Array.to_slice] using s_post
  obtain ⟨actualHead, hactualHead, hvalHead⟩ := spec_exists hh
  have he : actualHead = head := (Slice.eq_iff _ _).mpr (hvalHead.trans hhead.symm)
  subst actualHead
  have ht : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) sig
      { start := 2928#usize } ⦃ s => s.val = sig.val.drop 2928 ⦄ := by
    step*
  obtain ⟨actualBytes, hactualBytes, hvalBytes⟩ := spec_exists ht
  have he' : actualBytes = bytes := (Slice.eq_iff _ _).mpr (hvalBytes.trans htail.symm)
  subst actualBytes
  obtain ⟨first, hbegin, hp⟩ := spec_exists (Slh.Public.begin_total pk ctx msg head)
  unfold basalt_slh.verify basalt_slh.HEAD_LEN verifyPackets
  rw [hactualHead]
  simp only [bind_ok, hbegin]
  cases first with
  | none => rfl
  | some p =>
    obtain ⟨seed, hseed, _⟩ := spec_exists (Slh.Public.seed_total pk)
    rw [hseed]
    simp only [bind_ok, hactualBytes]
    have hzero : p.layers.val = 0 := by simp only at hp; rw [hp]; rfl
    rw [advance_composition seed packets p bytes hv hne hbytes (by omega)]
    rfl

end Slh.Cuts
