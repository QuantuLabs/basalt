import Std

/-! Model of `program/src/lib.rs` at a8979b07. Inputs are decoded u64s and distinct,
validated accounts in one fixed (domain, program, vault, enrolled key, PQS) scope.
The starting vault comes from `initialize` and may hold a plan installed by `authorize`.
`vault_identity`'s current-nonce test is modeled below. Account parsing, PDA derivation,
SHA-256, verifier CPI, sysvar reads and SBF execution are outside the proof. -/
namespace Wallet

abbrev U64 := Fin (2 ^ 64)
abbrev Word := BitVec 256

inductive Plan where
  | base
  | extended (head : Word) (expiry : U64)
  deriving DecidableEq, Repr

def Plan.bytes : Plan → Nat | .base => 81 | .extended .. => 121
def Plan.head : Plan → Word | .base => 0 | .extended h _ => h
def Plan.expiry : Plan → U64 | .base => 0 | .extended _ t => t

/-- `store_plan` keeps the allocation, including after the last claim. -/
def Plan.store : Plan → Word → U64 → Plan
  | .base, _, _ => .base
  | .extended .., h, t => .extended h (if h = 0 then 0 else t)

structure State where
  vault : U64
  balances : Word → U64  -- other accounts, disjoint from the modeled vault
  nonce : U64
  plan : Plan

structure Payment where
  recipient : Word
  amount : U64
  nonce : U64
  deriving DecidableEq, Repr

inductive Request where
  | direct (expiry : U64)
  | claim (nextHead : Word)
  deriving DecidableEq, Repr

structure Env where
  /-- `check_verifier` and `verify` succeed for this staged proof, enrolled key and
  `withdraw` digest of the supplied payment and expiry, in the fixed vault scope. -/
  directOK : Payment → U64 → Bool
  /-- `claim`'s `PQS-Wallet/pay/1` hash of scope, recipient, amount, nonce, stored
  expiry and supplied successor. Equality below needs no injectivity assumption. -/
  commit : Payment → U64 → Word → Word
  rent : Nat → U64  -- Rent::try_minimum_balance(data_len) in this invocation

def Request.expiry (plan : Plan) : Request → U64
  | .direct t => t
  | .claim _ => plan.expiry

def authority (e : Env) (s : State) (p : Payment) : Request → Bool
  | .direct t => e.directOK p t
  | .claim h => decide (s.plan.head ≠ 0 ∧ s.plan.expiry ≠ 0 ∧
      s.plan.head = e.commit p s.plan.expiry h)

def Request.store (plan : Plan) : Request → Plan
  | .direct _ => plan.store 0 0
  | .claim h => plan.store h plan.expiry

inductive Result where
  | refused
  | success (state : State)

def Result.after (before : State) : Result → State
  | .refused => before
  | .success s => s

private def setBalance (balances : Word → U64) (a : Word) (n : U64) : Word → U64 :=
  fun b => if b = a then n else balances b

/-- `withdraw` and `claim`: guards precede the atomic writes of `advance_nonce`,
`payment_balances` and `store_plan`. Arithmetic uses Nat before constructing a u64. -/
def debit (e : Env) (slot : U64) (s : State) (p : Payment) (r : Request) : Result :=
  if h : p.nonce = s.nonce ∧ slot ≤ r.expiry s.plan ∧ authority e s p r = true ∧
      0 < p.amount.val ∧ p.amount.val ≤ s.vault.val ∧
      (e.rent s.plan.bytes).val ≤ s.vault.val - p.amount.val ∧
      s.nonce.val + 1 < 2 ^ 64 ∧ (s.balances p.recipient).val + p.amount.val < 2 ^ 64 then
    .success {
      vault := ⟨s.vault.val - p.amount.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) s.vault.isLt⟩
      balances := setBalance s.balances p.recipient
        ⟨(s.balances p.recipient).val + p.amount.val, by omega⟩
      nonce := ⟨s.nonce.val + 1, by omega⟩
      plan := r.store s.plan }
  else .refused

variable {e : Env} {slot : U64} {s t : State} {p : Payment} {r : Request}

theorem expired_refused (late : r.expiry s.plan < slot) : debit e slot s p r = .refused := by
  have dead : ¬ slot ≤ r.expiry s.plan := Nat.not_le_of_gt late
  simp [debit, dead]

theorem wrong_nonce_refused (wrong : p.nonce ≠ s.nonce) : debit e slot s p r = .refused := by
  simp [debit, wrong]

theorem zero_head_refuses_claim (empty : s.plan.head = 0) (next : Word) :
    debit e slot s p (.claim next) = .refused := by
  simp [debit, authority, empty]

theorem arithmetic_refused (bad : s.vault.val < p.amount.val ∨ 2 ^ 64 ≤ s.nonce.val + 1 ∨
    2 ^ 64 ≤ (s.balances p.recipient).val + p.amount.val) : debit e slot s p r = .refused := by
  unfold debit
  split
  · rename_i valid
    obtain ⟨_, _, _, _, balance, _, nonce, credit⟩ := valid
    rcases bad with under | full | over
    · exact (Nat.not_lt_of_ge balance under).elim
    · exact (Nat.not_le_of_gt nonce full).elim
    · exact (Nat.not_le_of_gt credit over).elim
  · rfl

theorem refused_unchanged (h : debit e slot s p r = .refused) :
    (debit e slot s p r).after s = s := by rw [h]; rfl

private theorem stored_bytes (r : Request) (pl : Plan) : (r.store pl).bytes = pl.bytes := by
  cases r <;> cases pl <;> rfl

/-- Observable effects of either successful debit on the vault and other accounts. -/
structure DebitFacts (e : Env) (slot : U64) (s : State) (p : Payment) (r : Request)
    (t : State) : Prop where
  current : p.nonce = s.nonce
  live : slot ≤ r.expiry s.plan
  authorized : authority e s p r = true
  positive : 0 < p.amount.val
  advanced : t.nonce.val = s.nonce.val + 1
  spent : t.vault.val + p.amount.val = s.vault.val
  credited : (t.balances p.recipient).val = (s.balances p.recipient).val + p.amount.val
  others : ∀ a, a ≠ p.recipient → t.balances a = s.balances a
  rent_safe : (e.rent t.plan.bytes).val ≤ t.vault.val
  stored : t.plan = r.store s.plan

theorem debit_success (ok : debit e slot s p r = .success t) : DebitFacts e slot s p r t := by
  unfold debit at ok
  split at ok
  · rename_i valid
    cases ok
    obtain ⟨current, live, auth, pos, funds, rent, _, _⟩ := valid
    refine ⟨current, live, auth, pos, rfl, Nat.sub_add_cancel funds, ?_, ?_, ?_, rfl⟩
    · simp [setBalance]
    · intro a other; simp [setBalance, other]
    · simpa only [stored_bytes] using rent
  · contradiction

theorem conserves_lamports (ok : debit e slot s p r = .success t) :
    t.vault.val + (t.balances p.recipient).val = s.vault.val + (s.balances p.recipient).val := by
  have f := debit_success ok
  rw [f.credited, ← f.spent]
  omega

/-- Reusing the same payment against the immediate post-state fails even with fresh
verifier/clock inputs. This is scoped to the same vault state lineage. -/
theorem immediate_replay_refused (ok : debit e slot s p r = .success t) (e' : Env) (now : U64) :
    debit e' now t p r = .refused := by
  have f := debit_success ok
  apply wrong_nonce_refused
  rw [f.current]
  intro eq
  have same := congrArg Fin.val eq
  have step := f.advanced
  omega

theorem direct_success {expiry : U64} (ok : debit e slot s p (.direct expiry) = .success t) :
    e.directOK p expiry = true ∧ t.plan.head = 0 ∧ t.plan.expiry = 0 := by
  have f := debit_success ok
  refine ⟨f.authorized, ?_⟩
  rw [f.stored]
  cases s.plan <;> exact ⟨rfl, rfl⟩

theorem claim_success {next : Word} (ok : debit e slot s p (.claim next) = .success t) :
    s.plan.head ≠ 0 ∧ s.plan.expiry ≠ 0 ∧ s.plan.head = e.commit p s.plan.expiry next ∧
    t.plan.head = next ∧ t.plan.expiry = (if next = 0 then 0 else s.plan.expiry) := by
  have f := debit_success ok
  obtain ⟨active, live, digest⟩ := of_decide_eq_true f.authorized
  refine ⟨active, live, digest, ?_⟩
  rw [f.stored]
  cases pl : s.plan with
  | base => simp [pl, Plan.head] at active
  | extended _ _ => exact ⟨rfl, rfl⟩

/-- A successful claim against an intended action either is that action or exhibits
a collision at this expiry. Equality covers recipient, amount, nonce and successor. -/
theorem claim_matches_or_collision {next intendedNext : Word} {intended : Payment}
    (stored : s.plan.head = e.commit intended s.plan.expiry intendedNext)
    (ok : debit e slot s p (.claim next) = .success t) :
    (p, next) = (intended, intendedNext) ∨
      ((p, next) ≠ (intended, intendedNext) ∧
       e.commit p s.plan.expiry next = e.commit intended s.plan.expiry intendedNext) := by
  by_cases same : (p, next) = (intended, intendedNext)
  · exact .inl same
  · exact .inr ⟨same, (claim_success ok).2.2.1.symm.trans stored⟩

/-- Ordinary System Program transfer into an initialized vault. Sender signature and
account validation are inputs to this projection. Depositing needs no wallet proof. -/
def deposit (s : State) (sender : Word) (amount : U64) : Result :=
  if h : amount.val ≤ (s.balances sender).val ∧ s.vault.val + amount.val < 2 ^ 64 then
    .success { s with
      vault := ⟨s.vault.val + amount.val, h.2⟩
      balances := setBalance s.balances sender ⟨(s.balances sender).val - amount.val,
        Nat.lt_of_le_of_lt (Nat.sub_le ..) (s.balances sender).isLt⟩ }
  else .refused

theorem deposit_success {sender : Word} {amount : U64} (ok : deposit s sender amount = .success t) :
    t.vault.val = s.vault.val + amount.val ∧
    (t.balances sender).val + amount.val = (s.balances sender).val ∧
    t.nonce = s.nonce ∧ t.plan = s.plan ∧ ∀ a, a ≠ sender → t.balances a = s.balances a := by
  unfold deposit at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨rfl, ?_, rfl, rfl, ?_⟩
    · simpa [setBalance] using Nat.sub_add_cancel h.1
    · intro a other; simp [setBalance, other]
  · contradiction

/- Fictitious inputs for reduction. The extended vault begins at its rent floor.
The verifier and commitment distinguish this payment, expiry and successor. -/
private def payment : Payment := ⟨7, 3, 5⟩
private def fixture : Env where
  directOK p expiry := decide (p = payment ∧ expiry = 90)
  commit p expiry next := if p = payment ∧ expiry = 90 ∧ next = 22 then 11 else 0
  rent bytes := if bytes = 121 then 12 else 8
private def initial : State := ⟨12, fun _ => 40, 5, .extended 11 90⟩

/-- Deposit from account 9, then pay account 7 at inclusive expiry. The vault reaches its
rent floor. A direct debit from the same funded state clears the plan. -/
theorem fixture_success : ∃ funded claimed withdrawn,
    deposit initial 9 3 = .success funded ∧
    debit fixture 90 funded payment (.claim 22) = .success claimed ∧
    claimed.vault = 12 ∧ claimed.balances 7 = 43 ∧ claimed.balances 9 = 37 ∧
    claimed.nonce = 6 ∧ claimed.plan = .extended 22 90 ∧
    debit fixture 90 funded payment (.direct 90) = .success withdrawn ∧
    withdrawn.plan = .extended 0 0 := by
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same verified payment leaves 9 lamports, enough for 81 bytes and below rent for 121. -/
theorem fixture_rent_boundary :
    debit fixture 90 initial payment (.direct 90) = .refused ∧
    ∃ t, debit fixture 90 {initial with plan := .base} payment (.direct 90) = .success t ∧
      t.vault = 9 := by
  exact ⟨rfl, _, rfl, rfl⟩

#print axioms debit_success
#print axioms conserves_lamports
#print axioms immediate_replay_refused
#print axioms direct_success
#print axioms claim_success
#print axioms claim_matches_or_collision
#print axioms expired_refused
#print axioms wrong_nonce_refused
#print axioms zero_head_refuses_claim
#print axioms arithmetic_refused
#print axioms refused_unchanged
#print axioms deposit_success
#print axioms fixture_success
#print axioms fixture_rent_boundary

end Wallet
