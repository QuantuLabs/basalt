/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Commitment

/-! # Intended payment-chain semantics

Defines payment encoding folds, tracked plan suffixes and abstract authorization, claim,
clearing and preserving events. Traces starting from an installed intended commitment conform to
the intended payments or exhibit a concrete hash collision.
-/

open Aeneas Aeneas.Std Result basalt_core

namespace Basalt.ShellPlan

/-- A 32-byte link in the intended payment chain. -/
abbrev Head := Array U8 32#usize
/-- The byte-list to 32-byte function used for commitment links. -/
abbrev Hash := List U8 → Head

/-- Intended fields; expiry belongs to the installed plan. -/
structure Pay where
  recipient : Head
  amount : U64
  nonce : U64

/-- Returns the canonical payment message produced by the extracted encoder. -/
@[irreducible] noncomputable def payBytes (s : Scope) (p : Pay) (e : U64) (next : Head) : Array U8 228#usize :=
  Classical.choose (pay_message_total s p.recipient p.amount p.nonce e next)

theorem payBytes_result (s : Scope) (p : Pay) (e : U64) (next : Head) :
    pay_message s p.recipient p.amount p.nonce e next = .ok (payBytes s p e next) :=
  by
    unfold payBytes
    exact Classical.choose_spec (pay_message_total s p.recipient p.amount p.nonce e next)

/-- Right fold of hashes of actual extracted encodings, ending in zero. -/
noncomputable def root (s : Scope) (hash : Hash) (e : U64) (ps : List Pay) : Head :=
  ps.foldr (fun p next => hash (payBytes s p e next).val) zeroHead

/-- The installed expiry and remaining intended payments. -/
structure Tracked where
  expiry : U64
  payments : List Pay

/-- Relates the stored head to the fold of the intended list and, for an active head, to its expiry.
-/
def Consistent (s : Scope) (hash : Hash) (v : Vault) (t : Tracked) : Prop :=
  v.head = root s hash t.expiry t.payments ∧ (v.head ≠ zeroHead → v.expiry = t.expiry)

/-- Observations expose canonical claim bytes and installed intended lists. -/
inductive Event where
  | install (expiry : U64) (payments : List Pay)
  | cancel
  | withdraw
  | execute
  | paid (recipient : Head) (payment : Payment) (next : Head) (bytes : Array U8 228#usize)
  | refused
  | preserving

/-- A plan step records a successful install, cancel, withdrawal, execution, or canonical claim, a
core refusal leaving both states unchanged, or an observation preserving head and expiry. -/
inductive Step (s : Scope) (hash : Hash) : Vault → Tracked → Event → Vault → Tracked → Prop where
  | install {v t n e ps slot rent out}
      (success : authorize v n e (root s hash e ps) slot rent true = .ok (.Ok out)) :
      Step s hash v t (.install e ps) out ⟨e, ps⟩
  | cancel {v t n e slot rent out}
      (success : authorize v n e zeroHead slot rent true = .ok (.Ok out)) :
      Step s hash v t .cancel out ⟨0#u64, []⟩
  | withdraw {v t p e slot out}
      (success : basalt_core.withdraw v p e slot true = .ok (.Ok out)) :
      Step s hash v t .withdraw out.vault ⟨0#u64, []⟩
  | execute {v t n e slot out}
      (success : basalt_core.execute v n e slot true = .ok (.Ok out)) :
      Step s hash v t .execute out ⟨0#u64, []⟩
  | paid {v t recipient p next slot bytes out}
      (message : pay_message s recipient p.amount p.nonce v.expiry next = .ok bytes)
      (success : claim v p next slot (hash bytes.val) = .ok (.Ok out)) :
      Step s hash v t (.paid recipient p next bytes) out.vault
        ⟨t.expiry, t.payments.tail⟩
  | refused {v t}
      (observation : (∃ p e slot signed err,
          basalt_core.withdraw v p e slot signed = .ok (.Err err)) ∨
        (∃ n e head slot rent signed err,
          authorize v n e head slot rent signed = .ok (.Err err)) ∨
        (∃ p next slot link err, claim v p next slot link = .ok (.Err err)) ∨
        (∃ n e slot signed err, basalt_core.execute v n e slot signed = .ok (.Err err))) :
      Step s hash v t .refused v t
  | preserving {v t out} (head : out.head = v.head) (expiry : out.expiry = v.expiry) :
      Step s hash v t .preserving out t

/-- Requires an observed payment to equal the first intended recipient, amount and nonce and to
carry the remaining payment fold as its next head, with other events unconstrained. -/
def Matches (s : Scope) (hash : Hash) (t : Tracked) : Event → Prop
  | .paid recipient p next _ => ∃ intended rest,
      t.payments = intended :: rest ∧ recipient = intended.recipient ∧
      p.amount = intended.amount ∧ p.nonce = intended.nonce ∧
      next = root s hash t.expiry rest
  | _ => True

/-- A collision event is a paid observation whose supplied payment bytes differ from the next
tracked payment's canonical bytes but have the same hash. -/
def Collision (s : Scope) (hash : Hash) (t : Tracked) : Event → Prop
  | .paid _ _ _ actual => ∃ intended rest bytes,
      t.payments = intended :: rest ∧
      pay_message s intended.recipient intended.amount intended.nonce t.expiry
        (root s hash t.expiry rest) = .ok bytes ∧
      actual.val ≠ bytes.val ∧ hash actual.val = hash bytes.val
  | _ => False

theorem installed {s : Scope} {hash : Hash} {v out : Vault} {n e slot rent : U64} {ps : List Pay}
    (success : authorize v n e (root s hash e ps) slot rent true = .ok (.Ok out)) :
    Consistent s hash out ⟨e, ps⟩ := by
  have f := wallet_authorize_success _ _ _ _ _ _ _ _ success
  refine ⟨f.head, ?_⟩
  intro active
  have nz : root s hash e ps ≠ zeroHead := by simpa [f.head] using active
  simpa [nz] using f.expiry

theorem step_conformance {s : Scope} {hash : Hash} {v out : Vault} {t u : Tracked} {event : Event}
    (step : Step s hash v t event out u) (initial : Consistent s hash v t) :
    (Consistent s hash out u ∧ Matches s hash t event) ∨ Collision s hash t event := by
  cases step with
  | install success => exact .inl ⟨installed success, trivial⟩
  | cancel success =>
    have f := wallet_authorize_success _ _ _ _ _ _ _ _ success
    exact .inl ⟨⟨f.head, fun nz => False.elim (nz f.head)⟩, trivial⟩
  | withdraw success =>
    have f := wallet_withdraw_success _ _ _ _ _ _ success
    exact .inl ⟨⟨f.head, fun nz => False.elim (nz f.head)⟩, trivial⟩
  | execute success =>
    have f := wallet_execute_success _ _ _ _ _ _ success
    exact .inl ⟨⟨f.head, fun nz => False.elim (nz f.head)⟩, trivial⟩
  | refused _ => exact .inl ⟨initial, trivial⟩
  | preserving head expiry =>
    exact .inl ⟨⟨head.trans initial.1, fun nz => expiry.trans (initial.2 (by simpa [head] using nz))⟩, trivial⟩
  | @paid recipient p next slot actual out message success =>
    have f := wallet_claim_success _ _ _ _ _ _ success
    have expiry := initial.2 f.active
    cases hp : t.payments with
    | nil => exact False.elim (f.active (by simpa [hp, root] using initial.1))
    | cons intended rest =>
      have stored : v.head = hash (payBytes s intended t.expiry (root s hash t.expiry rest)).val := by
        simpa [hp, root, List.foldr] using initial.1
      have intendedMessage := payBytes_result s intended t.expiry (root s hash t.expiry rest)
      rcases claim_matches_or_collision hash message intendedMessage stored success with same | collision
      · refine .inl ⟨⟨?_, ?_⟩, intended, rest, hp, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.2⟩
        · simpa only [List.tail_cons] using f.head.trans same.2.2.2.2.2
        · intro active
          have nz : next ≠ zeroHead := by simpa [f.head] using active
          simpa [nz] using f.expiry.trans (by simp [nz, expiry])
      · exact .inr ⟨intended, rest, _, hp, intendedMessage, collision⟩

/-- Each list entry records the tracked suffix before its actual operation. -/
inductive Runs (s : Scope) (hash : Hash) :
    Vault → Tracked → List (Tracked × Event) → Vault → Tracked → Prop where
  | nil {v t} : Runs s hash v t [] v t
  | cons {v t event mid u events out final}
      (step : Step s hash v t event mid u)
      (rest : Runs s hash mid u events out final) :
      Runs s hash v t ((t, event) :: events) out final

/-- Every claim consumes the next intended payment, or a particular
successful claim exhibits distinct canonical preimages with equal hashes. -/
theorem trace_conformance {s : Scope} {hash : Hash} {v out : Vault} {t final : Tracked}
    {events : List (Tracked × Event)} (run : Runs s hash v t events out final)
    (initial : Consistent s hash v t) :
    (Consistent s hash out final ∧ ∀ entry ∈ events, Matches s hash entry.1 entry.2) ∨
      ∃ entry ∈ events, Collision s hash entry.1 entry.2 := by
  induction run with
  | nil => exact .inl ⟨initial, by simp⟩
  | @cons v t event mid u events out final step rest ih =>
    rcases step_conformance step initial with good | collision
    · rcases ih good.1 with complete | found
      · exact .inl ⟨complete.1, by
          intro entry member
          rcases List.mem_cons.mp member with rfl | member
          · exact good.2
          · exact complete.2 entry member⟩
      · obtain ⟨entry, member, proof⟩ := found
        exact .inr ⟨entry, List.mem_cons_of_mem _ member, proof⟩
    · exact .inr ⟨(t, event), List.mem_cons_self, collision⟩

/-- A tracked run rooted in successful plan authorization ends consistently with every event
matching its tracked plan, or contains a paid event with distinct canonical payment preimages
sharing a hash. -/
theorem trace_matches_or_collision {s : Scope} {hash : Hash} {before start out : Vault}
    {n e slot rent : U64} {ps : List Pay} {events : List (Tracked × Event)} {final : Tracked}
    (authorized : authorize before n e (root s hash e ps) slot rent true = .ok (.Ok start))
    (run : Runs s hash start ⟨e, ps⟩ events out final) :
    (Consistent s hash out final ∧ ∀ entry ∈ events, Matches s hash entry.1 entry.2) ∨
      ∃ entry ∈ events, Collision s hash entry.1 entry.2 :=
  trace_conformance run (installed authorized)

end Basalt.ShellPlan
