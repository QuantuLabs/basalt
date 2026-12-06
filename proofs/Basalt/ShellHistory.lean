/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellIntegrity
import Basalt.ShellPlan
import Basalt.ShellEffects

/-! # Annotated payment-plan account histories

Tracks intended payment suffixes through observed successful instructions and refusals, allowing
later authorization to replace or drop intent tracking. When an observed authorization installs
the fold of the supplied intended payments, its annotated continuation history conforms or
supplies unequal payment encodings with equal hashes.
-/

open Aeneas Aeneas.Std basalt_core
open Basalt.Shell Basalt.ShellPlan

namespace Basalt.ShellHistory

variable {n : Nat} {w : World n} {c : Callee n} {l : Ledger n} {slot : U64}

/-- Builds the signing scope from a decoded enrollment, the program and the selected vault address.
-/
def scopeAt (w : World n) (i : Fin n) (r : Record) : Scope :=
  ⟨r.domain, w.program, w.addr i, r.key⟩

/-- Requires a tracked intent's payment fold to equal the stored head and its expiry to match when
that head is nonzero, with untracked states unconstrained. -/
def Fields (s : Scope) (hash : Hash) (head : Head) (expiry : U64)
    (intent : Option Tracked) : Prop :=
  match intent with
  | none => True
  | some t => head = root s hash t.expiry t.payments ∧ (head ≠ zeroHead → expiry = t.expiry)

/-- The selected account is decoded from the current finite ledger. -/
def State (w : World n) (s : Scope) (i : Fin n) (l : Ledger n)
    (intent : Option Tracked) : Prop :=
  ∃ r : Record, (l i).owner = w.program ∧ decode (l i).data = .ok (some r) ∧
    scopeAt w i r = s ∧ Fields s w.crypto.sha256 r.head r.expiry intent

theorem loaded_state {s i intent} (h : State w s i l intent) (a : Loaded w l i) :
    a.scope = s ∧ Fields s w.crypto.sha256 a.vault.head a.vault.expiry intent := by
  obtain ⟨r, _, dec, scope, fields⟩ := h
  have eq : a.record = r := by
    have e := a.decoded.symm.trans dec
    simpa only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] using e
  simpa only [Loaded.scope, Loaded.vault, eq, scopeAt] using And.intro scope fields

theorem updated {s i intent outIntent} {after : Ledger n} (a : Loaded w l i)
    (h : State w s i l intent) (v : Vault)
    (owned : (after i).owner = w.program)
    (dec : decode (after i).data = .ok (some {a.record with
      nonce := v.nonce, extended := v.extended, head := v.head, expiry := v.expiry}))
    (fields : Fields s w.crypto.sha256 v.head v.expiry outIntent) :
    State w s i after outIntent := by
  refine ⟨_, owned, dec, ?_, fields⟩
  exact (loaded_state h a).1

/-- Only an authorize at the selected account may carry an intended list. -/
def Annotation (i : Fin n) (x : Success w c l slot) (ps : Option (List Pay)) : Prop :=
  match x with
  | .authorize (v := v) a => if v.idx = i then
      match ps with
      | none => True
      | some payments => a.head = root a.loaded.scope w.crypto.sha256 a.expiry payments
    else ps = none
  | _ => ps = none

/-- Updates the tracked payment suffix according to the observed successful action. -/
def nextIntent (i : Fin n) (x : Success w c l slot) (ps : Option (List Pay))
    (t : Option Tracked) : Option Tracked :=
  match x with
  | .authorize (v := v) a => if v.idx = i then ps.map (fun p => ⟨a.expiry, p⟩) else t
  | .withdraw (v := v) _ _ | .execute (v := v) _ =>
      if v.idx = i then some ⟨0#u64, []⟩ else t
  | .claim (v := v) _ _ => if v.idx = i then t.map (fun q => ⟨q.expiry, q.payments.tail⟩) else t
  | _ => t

/-- Classifies a successful account action as an event for the selected vault. -/
def event (i : Fin n) (x : Success w c l slot) : Event :=
  match x with
  | .claim (v := v) (r := r) _ a => if v.idx = i then
      .paid (w.addr r.idx) (paymentAt w l v r a.amount a.nonce) a.next a.message
    else .preserving
  | _ => .preserving

/-- Requires any tracked claim to match the first intended payment and remaining commitment and to
use the tracked expiry at the selected vault. -/
def Matches (s : Scope) (i : Fin n) (t : Option Tracked) (x : Success w c l slot) : Prop :=
  match t with
  | none => True
  | some q => ShellPlan.Matches s w.crypto.sha256 q (event i x) ∧
      match x with
      | .claim (v := v) _ a => v.idx = i → a.loaded.vault.expiry = q.expiry
      | _ => True

/-- Records a disagreement between the relevant preimages with the same hash. -/
def Collision (s : Scope) (i : Fin n) (t : Option Tracked) (x : Success w c l slot) : Prop :=
  ∃ q, t = some q ∧ ShellPlan.Collision s w.crypto.sha256 q (event i x)

/-- Other selected actions preserve the actual decoder and its scope. -/
theorem outside {s i intent} (h : State w s i l intent)
    (x : Success w c l slot) (other : x.active ≠ some i) : State w s i x.ledger intent := by
  obtain ⟨r, owned, dec, scope, fields⟩ := h
  have f := x.outside_vault i owned ⟨r, dec⟩ other
  exact ⟨r, f.1.trans owned, by rw [f.2.1]; exact dec, scope, fields⟩


/-- Given a tracked pre-state and a valid plan annotation, success yields the next tracked state and
a matching event, or a collision. -/
theorem success_conformance {s i t} (x : Success w c l slot) (ps : Option (List Pay))
    (note : Annotation i x ps) (initial : State w s i l t) :
    (State w s i x.ledger (nextIntent i x ps t) ∧ Matches s i t x) ∨ Collision s i t x := by
  cases x with
  | @init p v sys d a =>
    exact .inl ⟨outside initial (.init d a) (by simp [Success.active]), by
      cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
  | @receipt sponsor r d a =>
    exact .inl ⟨outside initial (.receipt d a) (by simp [Success.active]), by
      cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
  | @authorize v receipt sponsor a =>
    by_cases active : v.idx = i
    · subst i
      have scope := (loaded_state initial a.loaded).1
      refine .inl ⟨?_, by cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
      apply updated a.loaded initial a.next
      · simpa [Success.ledger, Authorized.ledger] using a.loaded.owned
      · exact a.decoded
      · rw [nextIntent, ite_eq_left rfl]
        cases ps with
        | none => trivial
        | some payments =>
          have head : a.head = root s w.crypto.sha256 a.expiry payments := by
            simpa [Annotation, scope] using note
          change a.next.head = root s w.crypto.sha256 a.expiry payments ∧ _
          refine ⟨a.core.head.trans head, ?_⟩
          intro nz
          have hn : a.head ≠ zeroHead := fun h => nz (a.core.head.trans h)
          simpa [hn] using a.core.expiry
    · refine .inl ⟨?_, by cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
      simpa only [nextIntent, ite_eq_right active] using
        outside initial (.authorize a) (by simpa [Success.active] using active)
  | @withdraw v r receipt sponsor d a =>
    by_cases active : v.idx = i
    · subst i
      refine .inl ⟨?_, by cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
      apply updated a.loaded initial a.paid.vault
      · simpa only [Success.ledger, Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ d] using a.loaded.owned
      · exact a.decoded d
      · simp [nextIntent, Fields, a.core.head, root]
    · refine .inl ⟨?_, by cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
      simpa only [nextIntent, ite_eq_right active] using
        outside initial (.withdraw d a) (by simpa [Success.active] using active)
  | @execute v receipt target sponsor extras fields a =>
    by_cases active : v.idx = i
    · subst i
      refine .inl ⟨?_, by cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
      apply updated a.loaded initial a.next
      · exact (a.basalt_preserved v.idx a.loaded.owned).1
      · exact a.decoder
      · simp [nextIntent, Fields, a.core_facts.head, root]
    · refine .inl ⟨?_, by cases t <;> simp [Matches, event, ShellPlan.Matches]⟩
      simpa only [nextIntent, ite_eq_right active] using
        outside initial (.execute a) (by simpa [Success.active] using active)
  | @claim v r d a =>
    by_cases active : v.idx = i
    · subst i
      have scope := (loaded_state initial a.loaded).1
      cases t with
      | none =>
        refine .inl ⟨?_, trivial⟩
        apply updated a.loaded initial a.paid.vault
        · simpa only [Success.ledger, Claimed.ledger, paymentLedger_vault _ _ _ _ _ d] using a.loaded.owned
        · exact a.decoded d
        · simp [nextIntent, Fields]
      | some q =>
        have consistent : Consistent s w.crypto.sha256 a.loaded.vault q :=
          (loaded_state initial a.loaded).2
        have msg : pay_message s (w.addr r.idx)
            (paymentAt w l v r a.amount a.nonce).amount
            (paymentAt w l v r a.amount a.nonce).nonce a.loaded.vault.expiry a.next = .ok a.message := by
          simpa only [scope, paymentAt] using a.message_eq
        have step := Step.paid (t := q) msg a.decision_eq
        rcases step_conformance step consistent with good | collision
        · refine .inl ⟨?_, ?_⟩
          · apply updated a.loaded initial a.paid.vault
            · simpa only [Success.ledger, Claimed.ledger, paymentLedger_vault _ _ _ _ _ d] using a.loaded.owned
            · exact a.decoded d
            · simpa [nextIntent, Fields, Consistent] using good.1
          · exact ⟨by simpa [event] using good.2, fun _ => consistent.2 a.core.active⟩
        · exact .inr ⟨q, rfl, by simpa [event] using collision⟩
    · refine .inl ⟨?_, ?_⟩
      · simpa only [nextIntent, ite_eq_right active] using
          outside initial (.claim d a) (by simpa [Success.active] using active)
      · cases t <;> simp [Matches, event, active, ShellPlan.Matches]

/-- A history records System allocations and wallet run results. Allocation preserves the tracked
annotation. A refusal retains the full entry ledger. -/
inductive History (w : World n) (c : Callee n) (s : Scope) (i : Fin n) :
    Ledger n → Option Tracked → Ledger n → Option Tracked → Type where
  | nil {l t} : History w c s i l t l t
  | system {l t out final} {target : Fin n} (a : SystemAllocation w l target)
      (rest : History w c s i a.ledger t out final) : History w c s i l t out final
  | success {o : Oracle w c} {l t slot refs data x ps out final}
      (observed : run w c o l slot refs data = .ok x)
      (annotation : Annotation i x ps)
      (rest : History w c s i x.ledger (nextIntent i x ps t) out final) :
      History w c s i l t out final
  | refusal {o : Oracle w c} {l t slot refs data e out final}
      (observed : run w c o l slot refs data = .error e)
      (rest : History w c s i l t out final) : History w c s i l t out final

/-- Verdicts are indexed by the same complete raw history. -/
def Conforms {s i l t out final} : History w c s i l t out final → Prop
  | .nil => True
  | .system _ rest => Conforms rest
  | .success (x := x) (t := t) _ _ rest => Matches s i t x ∧ Conforms rest
  | .refusal _ rest => Conforms rest

/-- Some tracked step in this account history supplies collision evidence. -/
def HasCollision {s i l t out final} : History w c s i l t out final → Prop
  | .nil => False
  | .system _ rest => HasCollision rest
  | .success (x := x) (t := t) _ _ rest => Collision s i t x ∨ HasCollision rest
  | .refusal _ rest => HasCollision rest

theorem history_conformance {s i l t out final}
    (history : History w c s i l t out final) (initial : State w s i l t) :
    (State w s i out final ∧ Conforms history) ∨ HasCollision history := by
  induction history with
  | nil => exact .inl ⟨initial, trivial⟩
  | system a rest ih =>
    obtain ⟨r, owned, decoded, scope, fields⟩ := initial
    apply ih
    unfold State
    rw [a.owned_unchanged i owned]
    exact ⟨r, owned, decoded, scope, fields⟩
  | success observed annotation rest ih =>
    rcases success_conformance _ _ annotation initial with good | collision
    · rcases ih good.1 with complete | found
      · exact .inl ⟨complete.1, good.2, complete.2⟩
      · exact .inr (.inr found)
    · exact .inr (.inl collision)
  | refusal observed rest ih => exact ih initial

/-- The initial invariant follows from the actual successful authorize and its decoder. -/
theorem authorized_state {v receipt sponsor : Ref n} (a : Authorized w l slot v receipt sponsor)
    (payments : List Pay)
    (head : a.head = root a.loaded.scope w.crypto.sha256 a.expiry payments) :
    State w a.loaded.scope v.idx a.ledger (some ⟨a.expiry, payments⟩) := by
  refine ⟨_, ?_, a.decoded, rfl, ?_⟩
  · simpa [Authorized.ledger] using a.loaded.owned
  · change a.next.head = root a.loaded.scope w.crypto.sha256 a.expiry payments ∧ _
    refine ⟨a.core.head.trans head, ?_⟩
    intro nz
    have hn : a.head ≠ zeroHead := fun h => nz (a.core.head.trans h)
    simpa [hn] using a.core.expiry


/-- The matching branch includes the stored expiry and every requested payment field. -/
theorem Matches.claim_fields {s : Scope} {v r : Ref n} {q : Tracked}
    (d : v.idx ≠ r.idx) (a : Claimed w l slot v r)
    (matched : Matches (c := c) s v.idx (some q) (.claim d a)) :
    ∃ intended rest, q.payments = intended :: rest ∧
      w.addr r.idx = intended.recipient ∧ a.amount = intended.amount ∧
      a.nonce = intended.nonce ∧ a.loaded.record.expiry = q.expiry ∧
      a.next = root s w.crypto.sha256 q.expiry rest := by
  have fields : ShellPlan.Matches s w.crypto.sha256 q
      (.paid (w.addr r.idx) (paymentAt w l v r a.amount a.nonce) a.next a.message) := by
    simpa [event] using matched.1
  obtain ⟨intended, rest, list, recipient, amount, nonce, next⟩ := fields
  exact ⟨intended, rest, list, recipient, amount, nonce, matched.2 rfl, next⟩

/-- A successful tracked claim matches the intended recipient, amount, nonce, stored expiry and
successor, or the two distinct payment encodings have the same digest. -/
theorem claim_fields_or_collision {s : Scope} {v r : Ref n} {q : Tracked}
    (a : Claimed w l slot v r) (initial : State w s v.idx l (some q)) :
    (∃ intended rest, q.payments = intended :: rest ∧
      w.addr r.idx = intended.recipient ∧ a.amount = intended.amount ∧
      a.nonce = intended.nonce ∧ a.loaded.record.expiry = q.expiry ∧
      a.next = root s w.crypto.sha256 q.expiry rest) ∨
    ShellPlan.Collision s w.crypto.sha256 q
      (.paid (w.addr r.idx) (paymentAt w l v r a.amount a.nonce) a.next a.message) := by
  obtain ⟨scope, consistent⟩ := loaded_state initial a.loaded
  have message := a.message_eq
  rw [scope] at message
  have step := Step.paid (t := q) (p := paymentAt w l v r a.amount a.nonce) message a.decision_eq
  rcases step_conformance step consistent with good | collision
  · obtain ⟨pay, rest, list, recipient, amount, nonce, next⟩ := good.2
    exact .inl ⟨pay, rest, list, recipient, amount, nonce, consistent.2 a.core.active, next⟩
  · exact .inr collision

/-- A collision verdict names an actual raw successful claim and both canonical messages. -/
def CollisionEvidence (w : World n) (c : Callee n) (s : Scope)
    (i : Fin n) : Prop :=
  ∃ (o : Oracle w c) (entry : Ledger n) (slot : U64) (refs : List (Ref n)) (data : Bytes)
    (v r : Ref n) (distinct : v.idx ≠ r.idx) (a : Claimed w entry slot v r)
    (intended : Pay) (expiry : U64) (next : Head) (bytes : Aeneas.Std.Array U8 228#usize),
    run w c o entry slot refs data = .ok (.claim distinct a) ∧ v.idx = i ∧
    pay_message a.loaded.scope (w.addr r.idx) a.amount a.nonce a.loaded.vault.expiry a.next = .ok a.message ∧
    pay_message s intended.recipient intended.amount intended.nonce expiry next = .ok bytes ∧
    a.message.val ≠ bytes.val ∧ w.crypto.sha256 a.message.val = w.crypto.sha256 bytes.val

/-- Given an annotated History and a HasCollision proof for it, there exist an oracle, entry ledger,
slot, references and raw instruction for a successful claim at the selected vault, plus actual and
intended successful payment encodings that differ but hash equally. -/
theorem collision_evidence {s i l t out final}
    (history : History w c s i l t out final) (found : HasCollision history) :
    CollisionEvidence w c s i := by
  induction history with
  | nil => exact False.elim found
  | system a rest ih => exact ih found
  | @success o l t slot refs data x ps out final observed annotation rest ih =>
    rcases found with here | later
    · obtain ⟨q, _, collision⟩ := here
      cases x with
      | @claim v r distinct a =>
        by_cases active : v.idx = i
        · obtain ⟨intended, suffix, bytes, _, encoded, different, equal⟩ :=
            (by simpa only [event, ite_eq_left active, ShellPlan.Collision] using collision :
              ∃ intended suffix bytes, q.payments = intended :: suffix ∧
                pay_message s intended.recipient intended.amount intended.nonce q.expiry
                  (root s w.crypto.sha256 q.expiry suffix) = .ok bytes ∧
                a.message.val ≠ bytes.val ∧ w.crypto.sha256 a.message.val = w.crypto.sha256 bytes.val)
          exact ⟨o, l, slot, refs, data, v, r, distinct, a, intended, q.expiry, _, bytes,
            observed, active, a.message_eq, encoded, different, equal⟩
        · simp [event, active, ShellPlan.Collision] at collision
      | init | withdraw | authorize | execute | receipt =>
          simp [event, ShellPlan.Collision] at collision
    · exact ih later
  | refusal observed rest ih => exact ih found

/-- The successful observation commits precisely its retained exit ledger. -/
theorem observed_commit {o : Oracle w c} {refs data} {x : Success w c l slot}
    (observed : run w c o l slot refs data = .ok x) :
    commit l (dispatch w c o l slot refs data) = x.ledger := by
  simp [dispatch, observed, commit, Bind.bind, Except.bind, pure, Except.pure]

/-- A refused observation commits precisely its entry ledger. -/
theorem refused_commit {o : Oracle w c} {refs data e}
    (observed : run w c o l slot refs data = .error e) :
    commit l (dispatch w c o l slot refs data) = l := by
  simp [dispatch, observed, commit, Bind.bind, Except.bind]

/-- Given an observed authorization installing the supplied intended payment fold and an annotated
continuation history, that history preserves tracked state and conforms to the payments or supplies
unequal payment encodings with equal hashes. -/
theorem plan_history_conforms_or_collision {o : Oracle w c} {v receipt sponsor : Ref n} {refs : List (Ref n)} {data : Bytes}
    (a : Authorized w l slot v receipt sponsor)
    (_observed : run w c o l slot refs data = .ok (.authorize a))
    (payments : List Pay)
    (head : a.head = root a.loaded.scope w.crypto.sha256 a.expiry payments)
    {out final} (history : History w c a.loaded.scope v.idx a.ledger
      (some ⟨a.expiry, payments⟩) out final) :
    (State w a.loaded.scope v.idx out final ∧ Conforms history) ∨
      (HasCollision history ∧ CollisionEvidence w c a.loaded.scope v.idx) := by
  rcases history_conformance history (authorized_state a payments head) with good | found
  · exact .inl good
  · exact .inr ⟨found, collision_evidence history found⟩

end Basalt.ShellHistory
