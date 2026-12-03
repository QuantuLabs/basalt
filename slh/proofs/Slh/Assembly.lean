import Slh.Cuts
import Slh.History

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh
open Slh.Cuts
namespace Slh.Assembly

/-- An accepted advance contains a positive number of exactly 704-byte layers. -/
theorem accepted_group [HashModel] (seed : Array U8 16#usize) (p q : Progress) (s : Slice U8)
    (accepted : advance seed p s = .ok (some q)) :
    0 < s.length / 704 ∧ s.length = s.length / 704 * 704 ∧
      q.layers.val = p.layers.val + s.length / 704 := by
  have hc := Slh.Stages.advance_count seed p s
  rw [accepted] at hc
  simp only [spec_ok] at hc
  have ha : s.length % 704 = 0 := by
    by_contra hn
    have hg := Slh.Stages.advance_alignment_guard seed p s hn
    simp [accepted] at hg
  omega

/-- Split at consecutive 704-byte boundaries, preserving all bytes in order. -/
theorem split_layers (n : Nat) (bs : List U8) (len : bs.length = n * 704) :
    ∃ cs : List (Slice U8), chunkBytes cs = bs ∧ cs.length = n ∧ ∀ c ∈ cs, c.length = 704 := by
  induction n generalizing bs with
  | zero =>
    have hz : bs = [] := by apply List.length_eq_zero_iff.mp; omega
    exact ⟨[], by simp [chunkBytes, hz], rfl, by simp⟩
  | succ n ih =>
    have he : (bs.drop 704).length = n * 704 := by simp; omega
    obtain ⟨cs, hv, hl, hcs⟩ := ih (bs.drop 704) he
    have hhead : (bs.take 704).length = 704 := by simp; omega
    let c : Slice U8 := .from (bs.take 704) (by scalar_tac)
    have hc : c.val = bs.take 704 := by simp [c]
    refine ⟨c :: cs, ?_, by simp [hl], ?_⟩
    · change c.val ++ chunkBytes cs = bs
      rw [hc, hv, List.take_append_drop]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa only [Slice.length, hc] using hhead
      · exact hcs a ha

theorem advancePackets_append [HashModel] (sd : Array U8 16#usize) (p : Progress)
    (left bs : List Packet) :
    advancePackets sd p (left ++ bs) = (do
      let m ← advancePackets sd p left
      match m with
      | none => .ok none
      | some q => advancePackets sd q bs) := by
  induction left generalizing p with
  | nil => simp [advancePackets]
  | cons a left ih =>
    obtain ⟨o, ho, _⟩ := Slh.Binding.eq_ok_of_spec (Slh.Stages.advance_count sd p a.1)
    cases o <;> simp only [List.cons_append, advancePackets, ho, bind_ok, ih]

theorem packets_bytes (ps : List Packet) (hv : ∀ a ∈ ps, Packet.Valid a) :
    chunkBytes (packetChunks ps) = chunkBytes (ps.map Prod.fst) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have ha := (hv a (by simp)).2.1
    have hr := ih (fun b hb => hv b (by simp [hb]))
    change chunkBytes (a.2 ++ packetChunks ps) = a.1.val ++ chunkBytes (ps.map Prod.fst)
    have hap (a b : List (Slice U8)) :
        chunkBytes (a ++ b) = chunkBytes a ++ chunkBytes b := by simp [chunkBytes]
    rw [hap, ← ha, hr]

/-- Preserve the actual list of chunks and all its bytes when reconstructing packets. -/
theorem packets_of_trace [HashModel] {sd : Array U8 16#usize} {first last : Progress}
    {groups : List (Slice U8)} (h : Receipt.History.Advances sd first groups last) :
    ∃ ps : List Packet, ps.map Prod.fst = groups ∧ (∀ a ∈ ps, Packet.Valid a) ∧
      last.layers.val = first.layers.val + (packetChunks ps).length ∧
      advancePackets sd first ps = .ok (some last) := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, by simp [packetChunks], rfl⟩
  | @snoc p q groups chunk previous success ih =>
    obtain ⟨prior, hgroups, hvalid, hcount, hrun⟩ := ih
    obtain ⟨hpos, hlen, hq⟩ := accepted_group sd p q chunk success
    obtain ⟨cs, hbytes, hn, hcs⟩ := split_layers (chunk.length / 704) chunk.val hlen
    let a : Packet := (chunk, cs)
    have hne : cs ≠ [] := by
      intro nil
      have hz : cs.length = 0 := by rw [nil]; rfl
      exact (Nat.ne_of_gt hpos) (hn.symm.trans hz)
    have ha : Packet.Valid a := ⟨hne, hbytes.symm, hcs⟩
    refine ⟨prior ++ [a], ?_, ?_, ?_, ?_⟩
    · simp [hgroups, a]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hvalid b hb
      · simpa only [List.mem_singleton.mp hb] using ha
    · have he : packetChunks (prior ++ [a]) = packetChunks prior ++ cs := by simp [packetChunks, a]
      rw [he, List.length_append]
      omega
    · rw [advancePackets_append, hrun]
      simp only [bind_ok, advancePackets, a, success]

/-- An accepted staged history reassembles the exact signature accepted by the Rust verifier. -/
theorem reassembled_accepts [HashModel] {key : Array U8 32#usize} {sd : Array U8 16#usize}
    {ctx msg head : Slice U8} {first last : Progress} {groups : List (Slice U8)}
    (hb : basalt_slh.begin key ctx msg head = .ok (some first))
    (hs : seed key = .ok sd) (hist : Receipt.History.Advances sd first groups last)
    (last_stage : last.layers = 7#u8) (root : complete key last = .ok true) :
    ∃ sig : Array U8 7856#usize, sig.val = head.val ++ chunkBytes groups ∧
      verify key ctx msg sig = .ok true := by
  have hh : head.length = 2928 := by
    by_contra hn
    rw [Stages.begin_head_guard key ctx msg head hn] at hb
    simp at hb
  have hfirst := Public.begin_total key ctx msg head
  rw [hb] at hfirst
  simp only [spec_ok] at hfirst
  obtain ⟨ps, hgroups, hvalid, hcount, hrun⟩ := packets_of_trace hist
  have hseven : (packetChunks ps).length = 7 := by
    rw [hfirst, last_stage] at hcount
    simpa using hcount.symm
  have hbytes : chunkBytes groups = chunkBytes (packetChunks ps) := by
    rw [packets_bytes ps hvalid, hgroups]
  have hlen : (chunkBytes groups).length = 4928 := by
    rw [hbytes, chunkBytes_length _ (packetChunks_whole ps hvalid), hseven]
  let tail : Slice U8 := .from (chunkBytes groups) (by scalar_tac)
  let sig : Array U8 7856#usize := .from (head.val ++ chunkBytes groups) (by
    simp only [List.length_append, hlen]; change head.length + 4928 = 7856; omega)
  have hsig : sig.val = head.val ++ chunkBytes groups := by simp [sig]
  have ht : tail.val = chunkBytes groups := by simp [tail]
  have hhl : head.val.length = 2928 := hh
  have hsighead : head.val = sig.val.take 2928 := by rw [hsig, ← hhl, List.take_append_length]
  have hsigtail : tail.val = sig.val.drop 2928 := by rw [ht, hsig, ← hhl, List.drop_append_length]
  refine ⟨sig, hsig, ?_⟩
  rw [verify_reassembled key ctx msg head tail sig ps hsighead hsigtail hvalid (ht.trans hbytes) hseven]
  simp [verifyPackets, hb, hs, finish, hrun, root]

/-- A reachable, matching verified receipt identifies its original input and a whole accepted signature. -/
theorem reachable_verifies [HashModel] {state : Slice U8} {key binding : Array U8 32#usize}
    (reachable : Receipt.Reachable state) (accept : receipt.proves state key binding = .ok true) :
    ∃ (ctx msg head : Slice U8) (groups : List (Slice U8)) (sig : Array U8 7856#usize)
      (initial started : Slice U8),
      receipt.binding ctx msg = .ok (some binding) ∧
      receipt.start initial key ctx msg head = .ok (.Ok (), started) ∧
      Receipt.History.Steps started groups state ∧
      sig.val = head.val ++ chunkBytes groups ∧ verify key ctx msg sig = .ok true := by
  obtain ⟨initial, ctx, msg, head, sd, first, last, groups, hl, hb, hi, hs, hist, stateEq, stage, ok⟩ :=
    Receipt.History.reachable_accepting_history reachable accept
  obtain ⟨sig, assembled, verified⟩ := reassembled_accepts hi hs hist stage ok
  exact ⟨ctx, msg, head, groups, sig, initial, _, hb,
    Receipt.History.start_result initial key binding ctx msg head first hl hb hi,
    stateEq.symm ▸ Receipt.History.history_steps hs hist (fun _ => ok), assembled, verified⟩

theorem trace_of_packets [HashModel] {sd : Array U8 16#usize} {first last : Progress}
    (ps : List Packet) (h : advancePackets sd first ps = .ok (some last)) :
    Receipt.History.Advances sd first (ps.map Prod.fst) last := by
  induction ps generalizing first with
  | nil =>
    have he : first = last := Option.some.inj (Result.ok_injective h)
    subst last
    exact .nil first
  | cons a ps ih =>
    obtain ⟨o, ho, _⟩ := Binding.eq_ok_of_spec (Stages.advance_count sd first a.1)
    cases o with
    | none => simp [advancePackets, ho] at h
    | some q =>
      have hr : advancePackets sd q ps = .ok (some last) := by
        simpa only [advancePackets, ho, bind_ok] using h
      have hi : Receipt.History.Advances sd first [a.1] q := .snoc (.nil first) ho
      exact Receipt.History.advances_append hi (ih hr)

/-- Every packet partition of a Rust-accepted signature writes a stage-eight matching receipt. -/
theorem verify_reaches_receipt [HashModel] (initial : Slice U8) (key : Array U8 32#usize)
    (ctx msg head bytes : Slice U8) (sig : Array U8 7856#usize) (ps : List Packet)
    (hi : initial.length = 93) (hhead : head.val = sig.val.take 2928)
    (htail : bytes.val = sig.val.drop 2928) (hv : ∀ a ∈ ps, Packet.Valid a)
    (hbytes : bytes.val = chunkBytes (packetChunks ps)) (hseven : (packetChunks ps).length = 7)
    (accepted : verify key ctx msg sig = .ok true) :
    ∃ (b : Array U8 32#usize) (startState final : Slice U8),
      receipt.binding ctx msg = .ok (some b) ∧
      receipt.start initial key ctx msg head = .ok (.Ok (), startState) ∧
      Receipt.History.Steps startState (ps.map Prod.fst) final ∧
      final.val[0]! = 8#u8 ∧ Receipt.Reachable final ∧ receipt.proves final key b = .ok true := by
  have bounds : ctx.length ≤ 255 ∧ msg.length ≤ 256 := by
    by_contra hn
    have rejected := Verification.invalid_length key ctx msg sig (by omega)
    simp [accepted] at rejected
  obtain ⟨b, hb, _⟩ := Binding.valid_result ctx msg bounds.1 bounds.2
  have grouped := (verify_reassembled key ctx msg head bytes sig ps hhead htail hv hbytes hseven).symm.trans accepted
  obtain ⟨o, ho, hp⟩ := Binding.eq_ok_of_spec (Public.begin_total key ctx msg head)
  cases o with
  | none => simp [verifyPackets, ho] at grouped
  | some p =>
    have hp0 : p.layers.val = 0 := by simp only at hp; rw [hp]; rfl
    obtain ⟨sd, hs, _⟩ := Binding.eq_ok_of_spec (Public.seed_total key)
    obtain ⟨v, hrun, q, hq, _, hc⟩ := Binding.eq_ok_of_spec
      (advance_packets sd ps p hv (by omega))
    subst v
    have hlast : q.layers = 7#u8 := by apply UScalar.eq_imp; scalar_tac
    have hd : complete key q = .ok true := by simpa [verifyPackets, ho, hs, finish, hrun] using grouped
    have he := Verification.complete_spec key q
    simp only [hd, spec_ok] at he
    have hroot := he.mp trivial
    obtain ⟨hstart, hsteps, hreach, hproves⟩ := Receipt.History.acceptance_of_advances
      initial key b ctx msg head sd p q (ps.map Prod.fst) hi hb ho hs (trace_of_packets ps hrun) hlast hroot.2
    have ht := Receipt.proves_spec (Receipt.Codec.encoded key b q) key b
    simp only [hproves, spec_ok] at ht
    exact ⟨b, _, _, hb, hstart, hsteps, (ht.mp trivial).2.1, hreach, hproves⟩

end Slh.Assembly
