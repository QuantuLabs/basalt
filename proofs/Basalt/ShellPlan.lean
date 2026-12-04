import Basalt.Commitment

open Aeneas Aeneas.Std Result basalt_core

set_option maxHeartbeats 2000000

namespace Basalt.ShellPlan

abbrev Head := Array U8 32#usize
abbrev Hash := List U8 → Head

/-- Intended fields; expiry belongs to the installed plan. -/
structure Pay where
  recipient : Head
  amount : U64
  nonce : U64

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

structure Tracked where
  expiry : U64
  payments : List Pay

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

/-- Shell mapping supplies core results and receipt decision `true`. Refusal is a
core Err observation; rollback and the receipt check remain shell obligations.
Preserving observations may change other fields but preserve head and expiry. -/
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

def Matches (s : Scope) (hash : Hash) (t : Tracked) : Event → Prop
  | .paid recipient p next _ => ∃ intended rest,
      t.payments = intended :: rest ∧ recipient = intended.recipient ∧
      p.amount = intended.amount ∧ p.nonce = intended.nonce ∧
      next = root s hash t.expiry rest
  | _ => True

/-- Both preimages are canonical extracted results; actual bytes are carried by
this claim observation. Their equal hash is derived from core success. -/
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

/-- Public entry point roots the tracked chain in a successful extracted authorize.
Receipt conformance, scope identity, rollback, account decoding and CPI are external. -/
theorem trace_matches_or_collision {s : Scope} {hash : Hash} {before start out : Vault}
    {n e slot rent : U64} {ps : List Pay} {events : List (Tracked × Event)} {final : Tracked}
    (authorized : authorize before n e (root s hash e ps) slot rent true = .ok (.Ok start))
    (run : Runs s hash start ⟨e, ps⟩ events out final) :
    (Consistent s hash out final ∧ ∀ entry ∈ events, Matches s hash entry.1 entry.2) ∨
      ∃ entry ∈ events, Collision s hash entry.1 entry.2 :=
  trace_conformance run (installed authorized)


def fixtureHash : Hash := fun _ => walletFixture.head

def firstPay : Pay := ⟨encodingZero, 3#u64, 5#u64⟩
def secondPay : Pay := ⟨encodingZero, 1#u64, 6#u64⟩
def fixturePlan : Tracked := ⟨90#u64, [firstPay, secondPay]⟩
def afterFirst : Paid := ⟨⟨17#u64, 6#u64, true, walletFixture.head, 90#u64⟩, 43#u64⟩
def secondPayment : Payment := ⟨1#u64, 6#u64, 0#u64, 0#u64⟩
def afterSecond : Paid := ⟨⟨16#u64, 7#u64, true, zeroHead, 0#u64⟩, 1#u64⟩
def beforeInstall : Vault := {walletFixture with nonce := 4#u64, head := zeroHead, expiry := 0#u64}

private theorem fixtureRooted :
    authorize beforeInstall 4#u64 90#u64
      (root encodingScope fixtureHash 90#u64 [firstPay, secondPay]) 90#u64 20#u64 true =
      .ok (.Ok walletFixture) := by
  have ar : U64.checked_add 4#u64 1#u64 = some 5#u64 := by decide
  have nz : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  simp [authorize, live, next_nonce, beforeInstall, root, fixtureHash, walletFixture,
    wallet_array_ne, lift, ar, nz, core.result.Result.Insts.CoreOpsTry.branch]


private theorem fixtureFirst :
    claim walletFixture walletPayment walletFixture.head 90#u64 walletFixture.head =
      .ok (.Ok afterFirst) := by
  have ar : U64.checked_add 5#u64 1#u64 = some 6#u64 := by decide
  have debit : U64.checked_sub 20#u64 3#u64 = some 17#u64 := by decide
  have credit : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
  have nz : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  simp [claim, live, settle, next_nonce, walletFixture, walletPayment, afterFirst,
    wallet_array_eq, wallet_array_ne, lift, ar, debit, credit, nz,
    core.result.Result.Insts.CoreOpsTry.branch]


private theorem fixtureSecond :
    claim afterFirst.vault secondPayment zeroHead 90#u64 walletFixture.head =
      .ok (.Ok afterSecond) := by
  have ar : U64.checked_add 6#u64 1#u64 = some 7#u64 := by decide
  have debit : U64.checked_sub 17#u64 1#u64 = some 16#u64 := by decide
  have credit : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have nz : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  simp [claim, live, settle, next_nonce, walletFixture, secondPayment, afterFirst, afterSecond,
    wallet_array_eq, wallet_array_ne, lift, ar, debit, credit, nz,
    core.result.Result.Insts.CoreOpsTry.branch]


noncomputable def firstEvent : Event := .paid encodingZero walletPayment walletFixture.head
  (payBytes encodingScope firstPay 90#u64 walletFixture.head)
noncomputable def secondEvent : Event := .paid encodingZero secondPayment zeroHead
  (payBytes encodingScope secondPay 90#u64 zeroHead)

/-- Two successive extracted claims from authorization, ending at zero. -/
theorem successive_claims_witness :
    authorize beforeInstall 4#u64 90#u64
      (root encodingScope fixtureHash 90#u64 fixturePlan.payments) 90#u64 20#u64 true =
      .ok (.Ok walletFixture) ∧
    claim walletFixture walletPayment walletFixture.head 90#u64 walletFixture.head =
      .ok (.Ok afterFirst) ∧
    claim afterFirst.vault secondPayment zeroHead 90#u64 walletFixture.head =
      .ok (.Ok afterSecond) ∧
    Matches encodingScope fixtureHash fixturePlan firstEvent ∧
    Matches encodingScope fixtureHash ⟨90#u64, [secondPay]⟩ secondEvent ∧
    afterSecond.vault.head = zeroHead ∧ afterSecond.vault.expiry = 0#u64 := by
  refine ⟨fixtureRooted, fixtureFirst, fixtureSecond, ?_, ?_, rfl, rfl⟩
  · exact ⟨firstPay, [secondPay], rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨secondPay, [], rfl, rfl, rfl, rfl, rfl⟩


/-- Replacement is receipt-authorized and overwrites both commitment and expiry. -/
theorem replacement_witness : ∃ out,
    Step encodingScope (fun _ => Array.repeat 32#usize 2#u8) walletFixture fixturePlan
      (.install 100#u64 [firstPay]) out ⟨100#u64, [firstPay]⟩ ∧
    out.head ≠ walletFixture.head ∧ out.expiry = 100#u64 := by
  obtain ⟨out, success, changed, expiry⟩ := wallet_replace_witness
  exact ⟨out, Step.install success, changed, expiry⟩


/-- Cancellation and both signed clearing operations are real extracted successes. -/
theorem clearing_witness :
    (∃ out, Step encodingScope fixtureHash walletFixture fixturePlan .cancel out ⟨0#u64, []⟩ ∧
      out.head = zeroHead ∧ out.expiry = 0#u64) ∧
    (∃ out, Step encodingScope fixtureHash walletFixture fixturePlan .withdraw out ⟨0#u64, []⟩ ∧
      out.head = zeroHead ∧ out.expiry = 0#u64) ∧
    (∃ out, Step encodingScope fixtureHash walletFixture fixturePlan .execute out ⟨0#u64, []⟩ ∧
      out.head = zeroHead ∧ out.expiry = 0#u64) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨out, success, head, expiry, _⟩ := wallet_cancel_witness
    exact ⟨out, Step.cancel success, head, expiry⟩
  · obtain ⟨out, success, _⟩ := wallet_withdraw_witness
    have f := wallet_withdraw_success _ _ _ _ _ _ success
    exact ⟨out.vault, Step.withdraw success, f.head, f.expiry⟩
  · obtain ⟨out, success, head, expiry⟩ := wallet_execute_witness
    exact ⟨out, Step.execute success, head, expiry⟩


/-- Refusal and a non-plan balance change leave the tracked list untouched. -/
theorem preserving_witness :
    Step encodingScope fixtureHash walletFixture fixturePlan .refused walletFixture fixturePlan ∧
    Step encodingScope fixtureHash walletFixture fixturePlan .preserving
      {walletFixture with lamports := 21#u64} fixturePlan := by
  refine ⟨Step.refused (.inl ⟨walletPayment, 90#u64, 90#u64, false,
    Refusal.Signature, wallet_refusal_witness.1⟩), Step.preserving rfl rfl⟩


def differentPay : Pay := ⟨encodingZero, 4#u64, 5#u64⟩

/-- The canonical-byte witness includes a successful claim and unequal
preimages sharing the supplied constant hash. -/
theorem collision_witness :
    let scope : Scope := ⟨Array.repeat 32#usize 1#u8, Array.repeat 32#usize 2#u8,
      Array.repeat 32#usize 3#u8, Array.repeat 32#usize 4#u8⟩
    let recipient := Array.repeat 32#usize 5#u8
    let hash : Hash := fun _ => walletFixture.head
    ∃ actual other out,
      pay_message scope recipient walletPayment.amount walletPayment.nonce walletFixture.expiry
        zeroHead = .ok actual ∧
      pay_message scope recipient 4#u64 walletPayment.nonce walletFixture.expiry zeroHead = .ok other ∧
      claim walletFixture walletPayment zeroHead 90#u64 (hash actual.val) = .ok (.Ok out) ∧
      walletFixture.head = hash actual.val ∧ walletFixture.head = hash other.val ∧
      actual.val ≠ other.val ∧ hash actual.val = hash other.val :=
  claim_commitment_witness



end Basalt.ShellPlan
