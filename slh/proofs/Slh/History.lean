import Slh.Codec
import Slh.Trace

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh
namespace Slh.Receipt.History
variable [HashModel]

theorem advances_append {sd : Array U8 16#usize} {p q r : Progress}
    {a b : List (Slice U8)} (left : Advances sd p a q) (right : Advances sd q b r) :
    Advances sd p (a ++ b) r := by
  induction right with
  | nil => simpa using left
  | snoc previous success ih => simpa only [List.append_assoc] using ih.snoc success

/-- A terminal history began earlier and has an actual last successful call. -/
theorem terminal_last {sd : Array U8 16#usize} {first final : Progress}
    {groups : List (Slice U8)} (trace : Advances sd first groups final)
    (hz : first.layers = 0#u8) (ht : final.layers = 7#u8)
    (hc : complete key final = .ok true) :
    ∃ earlier p chunk, groups = earlier ++ [chunk] ∧
      Advances sd first earlier p ∧ advance sd p chunk = .ok (some final) ∧
      p.layers.val < 7 ∧ complete key final = .ok true := by
  cases trace with
  | nil => simp_all
  | snoc previous success =>
    have hb := advance_bounds success
    refine ⟨_, _, _, rfl, previous, success, ?_, hc⟩
    omega

variable (enc : Array U8 32#usize → Array U8 32#usize → Progress → Slice U8)

def HasHistory (state : Slice U8) : Prop :=
  ∃ initial key binding ctx msg head sd first final groups,
    receipt.start initial key ctx msg head = .ok (.Ok (), enc key binding first) ∧
    receipt.binding ctx msg = .ok (some binding) ∧
    basalt_slh.begin key ctx msg head = .ok (some first) ∧
    seed key = .ok sd ∧ first.layers = 0#u8 ∧ final.layers.val ≤ 7 ∧
    Advances sd first groups final ∧ state = enc key binding final ∧
    (final.layers = 7#u8 → complete key final = .ok true)

/-- Only the codec boundary is parameterized; every history edge is extracted Rust. -/
theorem reachable_history
    (start_sound : ∀ initial key ctx msg head out,
      receipt.start initial key ctx msg head = .ok (.Ok (), out) →
      ∃ binding p, receipt.binding ctx msg = .ok (some binding) ∧
        basalt_slh.begin key ctx msg head = .ok (some p) ∧ out = enc key binding p)
    (step_sound : ∀ key binding sd p chunk out,
      seed key = .ok sd → p.layers.val ≤ 7 →
      receipt.step (enc key binding p) chunk = .ok (.Ok (), out) →
      ∃ q, advance sd p chunk = .ok (some q) ∧ out = enc key binding q ∧
        (q.layers = 7#u8 → complete key q = .ok true))
    {state : Slice U8} (reachable : Reachable state) : HasHistory enc state := by
  induction reachable with
  | start initial key ctx msg head out success =>
    obtain ⟨binding, p, hb, hp, hout⟩ := start_sound initial key ctx msg head out success
    obtain ⟨sd, hs, _⟩ := Slh.Binding.eq_ok_of_spec (Public.seed_total key)
    have hz := Public.begin_total key ctx msg head
    rw [hp] at hz
    have hz : p.layers = 0#u8 := by simpa only [WP.spec_ok] using hz
    refine ⟨initial, key, binding, ctx, msg, head, sd, p, p, [], ?_, hb, hp, hs,
      hz, ?_, .nil p, hout, ?_⟩
    · simpa only [← hout] using success
    · simp [hz]
    · simp [hz]
  | step state chunk out reachable success ih =>
    obtain ⟨initial, key, binding, ctx, msg, head, sd, first, p, groups,
      hstart, hb, hbegin, hs, hz, hp, trace, hstate, _⟩ := ih
    rw [hstate] at success
    obtain ⟨q, hq, hout, terminal⟩ := step_sound key binding sd p chunk out hs hp success
    exact ⟨initial, key, binding, ctx, msg, head, sd, first, q, groups ++ [chunk],
      hstart, hb, hbegin, hs, hz, (advance_bounds hq).2.1,
      trace.snoc hq, hout, terminal⟩

/-- Strict advancement makes every proper earlier nonterminal. -/
theorem reconstruct_steps
    (step_complete : ∀ key binding sd p q chunk,
      seed key = .ok sd → p.layers.val < 7 →
      advance sd p chunk = .ok (some q) →
      (q.layers = 7#u8 → complete key q = .ok true) →
      receipt.step (enc key binding p) chunk = .ok (.Ok (), enc key binding q))
    {key binding : Array U8 32#usize} {sd : Array U8 16#usize}
    (hs : seed key = .ok sd) {first final : Progress} {groups : List (Slice U8)}
    (trace : Advances sd first groups final)
    (terminal : final.layers = 7#u8 → complete key final = .ok true) :
    Steps (enc key binding first) groups (enc key binding final) := by
  induction trace with
  | nil => exact .nil _
  | @snoc p q groups chunk previous success ih =>
    have hb := advance_bounds success
    have hp : p.layers.val < 7 := by omega
    have pt : p.layers = 7#u8 → complete key p = .ok true := by
      intro he
      have : p.layers.val = 7 := by simp [he]
      omega
    exact (ih pt).snoc (step_complete key binding sd p q chunk hs hp success terminal)

theorem steps_reachable {initial out : Slice U8} {groups : List (Slice U8)}
    (reachable : Reachable initial) (steps : Steps initial groups out) : Reachable out := by
  induction steps with
  | nil => exact reachable
  | snoc previous success ih => exact .step _ _ _ ih success

end Slh.Receipt.History

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result WP basalt_slh

namespace Slh.Receipt.History
open Codec
variable [HashModel]

/-- A successful begin writes the whole canonical receipt, regardless of old bytes. -/
theorem start_result (initial : Slice U8) (key binding : Array U8 32#usize)
    (ctx msg head : Slice U8) (p : Progress) (hl : initial.length = 93)
    (hb : receipt.binding ctx msg = .ok (some binding))
    (hp : basalt_slh.begin key ctx msg head = .ok (some p)) :
    receipt.start initial key ctx msg head = .ok (.Ok (), encoded key binding p) := by
  have hz := Public.begin_total key ctx msg head
  rw [hp] at hz
  have hz : p.layers = 0#u8 := by simpa only [WP.spec_ok] using hz
  have hlen : initial.len = receipt.RECEIPT_LEN := by
    unfold receipt.RECEIPT_LEN
    scalar_tac
  simp [receipt.start, hlen, hb, hp, write_result initial key binding p hl (by simp [hz]),
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

theorem start_sound (initial : Slice U8) (key : Array U8 32#usize)
    (ctx msg head out : Slice U8)
    (success : receipt.start initial key ctx msg head = .ok (.Ok (), out)) :
    ∃ binding p, receipt.binding ctx msg = .ok (some binding) ∧
      basalt_slh.begin key ctx msg head = .ok (some p) ∧ out = encoded key binding p := by
  have hl : initial.length = 93 := by
    by_contra hn
    rw [start_wrong_length initial key ctx msg head hn] at success
    simp at success
  obtain ⟨b, hb⟩ := Slh.Binding.total_result ctx msg
  obtain ⟨o, ho, _⟩ := Slh.Binding.eq_ok_of_spec (Public.begin_total key ctx msg head)
  have hlen : initial.len = receipt.RECEIPT_LEN := by
    unfold receipt.RECEIPT_LEN
    scalar_tac
  cases b with
  | none => simp [receipt.start, hlen, hb, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at success
  | some binding =>
    cases o with
    | none => simp [receipt.start, hlen, hb, ho, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at success
    | some p =>
      have hr := start_result initial key binding ctx msg head p hl hb ho
      rw [hr] at success
      have he : encoded key binding p = out := by simpa using success
      exact ⟨binding, p, hb, ho, he.symm⟩

theorem step_terminal (key binding : Array U8 32#usize) (p : Progress)
    (chunk : Slice U8) (hp : p.layers = 7#u8) :
    receipt.step (encoded key binding p) chunk =
      .ok (.Err receipt.Fault.State, encoded key binding p) := by
  have hlen : (encoded key binding p).len = receipt.RECEIPT_LEN := by
    apply UScalar.eq_imp
    simp [receipt.RECEIPT_LEN]
  have hs : (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) = 8#u8 := by
    simp [hp]
    rfl
  have hv : receipt.VERIFIED = .ok 8#u8 := by
    unfold receipt.VERIFIED LAYERS
    rfl
  simp [receipt.step, hlen, stage_read, hs, hv, lift]

theorem step_sound (key binding : Array U8 32#usize) (sd : Array U8 16#usize)
    (p : Progress) (chunk out : Slice U8) (hs : seed key = .ok sd)
    (hp : p.layers.val ≤ 7)
    (success : receipt.step (encoded key binding p) chunk = .ok (.Ok (), out)) :
    ∃ q, advance sd p chunk = .ok (some q) ∧ out = encoded key binding q ∧
      (q.layers = 7#u8 → complete key q = .ok true) := by
  have hlt : p.layers.val < 7 := by
    by_contra hn
    have he : p.layers = 7#u8 := by scalar_tac
    rw [step_terminal key binding p chunk he] at success
    simp at success
  obtain ⟨o, ho, _⟩ := Slh.Binding.eq_ok_of_spec (Stages.advance_count sd p chunk)
  rw [step_result key binding p chunk hlt] at success
  cases o with
  | none => simp [hs, ho] at success
  | some q =>
    have hc := Verification.complete_result key q
    by_cases ht : q.layers = 7#u8
    · by_cases hr : key.val.drop 16 = q.node.val
      · have he : out = encoded key binding q := by
          simpa [hs, ho, ht, LAYERS, hc, hr] using success.symm
        exact ⟨q, ho, he, fun _ => hc.trans (by simp [ht, hr])⟩
      · simp [hs, ho, ht, LAYERS, hc, hr] at success
    · have he : out = encoded key binding q := by
        simpa [hs, ho, ht, LAYERS] using success.symm
      exact ⟨q, ho, he, fun h => False.elim (ht h)⟩

theorem step_complete (key binding : Array U8 32#usize) (sd : Array U8 16#usize)
    (p q : Progress) (chunk : Slice U8) (hs : seed key = .ok sd)
    (hp : p.layers.val < 7) (success : advance sd p chunk = .ok (some q))
    (terminal : q.layers = 7#u8 → complete key q = .ok true) :
    receipt.step (encoded key binding p) chunk = .ok (.Ok (), encoded key binding q) := by
  rw [step_result key binding p chunk hp]
  by_cases ht : q.layers = 7#u8
  · simp [hs, success, ht, LAYERS, terminal ht]
  · simp [hs, success, ht, LAYERS]

omit [HashModel] in
/-- Canonical acceptance identifies the exact enrolled key and framed binding. -/
theorem proves_encoded (key binding key' binding' : Array U8 32#usize) (p : Progress)
    (hp : p.layers.val ≤ 7) :
    receipt.proves (encoded key binding p) key' binding' =
      .ok (decide (p.layers = 7#u8 ∧ key = key' ∧ binding = binding')) := by
  have hs : (encode key binding p)[0]! =
      (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) := rfl
  have hv := stage_val p (by omega)
  have he : (⟨BitVec.ofNat 8 (p.layers.val + 1)⟩ : U8) = 8#u8 ↔ p.layers = 7#u8 := by
    constructor <;> intro h
    · have hh := congrArg UScalar.val h
      scalar_tac
    · simp [h]
      rfl
  rw [proves_result]
  simp only [encoded_length, encoded_val, hs, he, (encode_slices key binding p).1,
    (encode_slices key binding p).2.1, true_and, Array.eq_iff]

end Slh.Receipt.History

namespace Slh.Receipt.History
open Codec
variable [HashModel]

theorem reachable_has_history {state : Slice U8} (h : Reachable state) :
    HasHistory encoded state :=
  reachable_history encoded start_sound step_sound h

theorem history_steps {key binding : Array U8 32#usize} {sd : Array U8 16#usize}
    (hs : seed key = .ok sd) {first final : Progress} {groups : List (Slice U8)}
    (trace : Advances sd first groups final)
    (terminal : final.layers = 7#u8 → complete key final = .ok true) :
    Steps (encoded key binding first) groups (encoded key binding final) :=
  reconstruct_steps encoded step_complete hs trace terminal

/-- The witness keeps the head, binding equation, actual begin, and original call chunks. -/
def AcceptingHistory (state : Slice U8) (key binding : Array U8 32#usize) : Prop :=
  ∃ (initial ctx msg head : Slice U8) (sd : Array U8 16#usize)
      (first final : Progress) (groups : List (Slice U8)),
    initial.length = 93 ∧
    receipt.binding ctx msg = .ok (some binding) ∧
    basalt_slh.begin key ctx msg head = .ok (some first) ∧
    seed key = .ok sd ∧ Advances sd first groups final ∧
    state = encoded key binding final ∧ final.layers = 7#u8 ∧
    complete key final = .ok true

theorem reachable_accepting_history {state : Slice U8} {key binding : Array U8 32#usize}
    (reachable : Reachable state) (accept : receipt.proves state key binding = .ok true) :
    AcceptingHistory state key binding := by
  obtain ⟨initial, k, b, ctx, msg, head, sd, first, final, groups,
    hs, hb, hbegin, hseed, _, hf, trace, hstate, terminal⟩ := reachable_has_history reachable
  rw [hstate, proves_encoded k b key binding final hf] at accept
  have ha : final.layers = 7#u8 ∧ k = key ∧ b = binding := by simpa using accept
  rcases ha with ⟨ht, rfl, rfl⟩
  have hl : initial.length = 93 := by
    by_contra hn
    rw [start_wrong_length initial k ctx msg head hn] at hs
    simp at hs
  exact ⟨initial, ctx, msg, head, sd, first, final, groups, hl, hb, hbegin,
    hseed, trace, hstate, ht, terminal ht⟩

/-- Reconstruct the actual byte calls from consecutive successful advances and final root. -/
theorem accepting_history_calls {state : Slice U8} {key binding : Array U8 32#usize}
    (history : AcceptingHistory state key binding) :
    ∃ initial ctx msg head first groups,
      receipt.binding ctx msg = .ok (some binding) ∧
      basalt_slh.begin key ctx msg head = .ok (some first) ∧
      receipt.start initial key ctx msg head = .ok (.Ok (), encoded key binding first) ∧
      Steps (encoded key binding first) groups state := by
  obtain ⟨initial, ctx, msg, head, sd, first, final, groups,
    hl, hb, hbegin, hseed, trace, hstate, ht, terminal⟩ := history
  exact ⟨initial, ctx, msg, head, first, groups, hb, hbegin,
    start_result initial key binding ctx msg head first hl hb hbegin,
    hstate.symm ▸ history_steps hseed trace (fun _ => terminal)⟩

theorem accepting_history_reachable {state : Slice U8} {key binding : Array U8 32#usize}
    (history : AcceptingHistory state key binding) : Reachable state := by
  obtain ⟨initial, ctx, msg, head, first, groups, _, _, hs, steps⟩ := accepting_history_calls history
  exact steps_reachable (.start initial key ctx msg head _ hs) steps

theorem accepting_history_proves {state : Slice U8} {key binding : Array U8 32#usize}
    (history : AcceptingHistory state key binding) : receipt.proves state key binding = .ok true := by
  obtain ⟨initial, ctx, msg, head, sd, first, final, groups,
    hl, hb, hbegin, hseed, trace, hstate, ht, terminal⟩ := history
  rw [hstate, proves_encoded key binding key binding final (by simp [ht])]
  simp [ht]

/-- Staged receipt acceptance equivalence; no FIPS or partition assertion is implicit. -/
theorem acceptance_iff (state : Slice U8) (key binding : Array U8 32#usize) :
    (Reachable state ∧ receipt.proves state key binding = .ok true) ↔
      AcceptingHistory state key binding :=
  ⟨fun h => reachable_accepting_history h.1 h.2,
    fun h => ⟨accepting_history_reachable h, accepting_history_proves h⟩⟩

theorem acceptance_of_advances (initial : Slice U8) (key binding : Array U8 32#usize)
    (ctx msg head : Slice U8) (sd : Array U8 16#usize) (first final : Progress)
    (groups : List (Slice U8)) (hl : initial.length = 93)
    (hb : receipt.binding ctx msg = .ok (some binding))
    (hbegin : basalt_slh.begin key ctx msg head = .ok (some first))
    (hseed : seed key = .ok sd) (trace : Advances sd first groups final)
    (ht : final.layers = 7#u8) (root : key.val.drop 16 = final.node.val) :
    receipt.start initial key ctx msg head = .ok (.Ok (), encoded key binding first) ∧
      Steps (encoded key binding first) groups (encoded key binding final) ∧
      Reachable (encoded key binding final) ∧
      receipt.proves (encoded key binding final) key binding = .ok true := by
  have hc : complete key final = .ok true := by
    rw [Verification.complete_result]
    simp [ht, root]
  have history : AcceptingHistory (encoded key binding final) key binding :=
    ⟨initial, ctx, msg, head, sd, first, final, groups, hl, hb, hbegin,
      hseed, trace, rfl, ht, hc⟩
  exact ⟨start_result initial key binding ctx msg head first hl hb hbegin,
    history_steps hseed trace (fun _ => hc), accepting_history_reachable history,
    accepting_history_proves history⟩

end Slh.Receipt.History
