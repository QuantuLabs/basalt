/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.WalletPlans
import Basalt.Encoding

/-! # Finite-ledger wallet transition semantics

Defines requests, successful attempts, refusal-preserving steps and traces over a vault with
finitely many recipient balances. Proves authorization, nonce growth, conservation, rent
preservation, positivity and separated replay refusal from extracted decision contracts.
-/

open Aeneas Aeneas.Std Result
namespace Basalt.Sequence
open basalt_core
/-- A 32-byte account address for the sequence ledger. -/
abbrev Address := Array U8 32#usize
/-- A sequence context provides wallet scope, distinct recipient addresses separate from the vault,
allocation-dependent rent, and parameterized hash and verification functions. -/
structure Context (n : Nat) where
  scope : Scope
  address : Fin n → Address
  distinct : Function.Injective address
  separate : ∀ i, address i ≠ scope.vault
  rent : Bool → U64
  hash : List U8 → Address
  verify : Address → List U8 → Address → List U8 → Bool
/-- The vault and finite recipient balance map on which a sequence acts. -/
structure State (n : Nat) where
  vault : Vault
  balances : Fin n → U64
/-- The four wallet actions admitted by the sequence semantics. -/
inductive Request (n : Nat) where
  | withdraw (sponsor : Address) (recipient : Fin n) (amount nonce expiry : U64) (signature : List U8)
  | authorize (sponsor : Address) (nonce expiry : U64) (head : Address) (signature : List U8)
  | claim (recipient : Fin n) (amount nonce : U64) (next : Address)
  | execute (sponsor : Address) (nonce expiry : U64) (target : Address) (count : U8)
      (suffix signature : List U8)
/-- Ledger balance and rent are obtained from state, never from untrusted payment fields. -/
def payment (c : Context n) (s : State n) (i : Fin n) (amount nonce : U64) : Payment :=
  ⟨amount, nonce, s.balances i, c.rent s.vault.extended⟩
/-- Installs the returned vault and the chosen recipient's new balance. -/
def paidState (s : State n) (i : Fin n) (p : Paid) : State n :=
  ⟨p.vault, fun j => if j = i then p.recipient_lamports else s.balances j⟩
/-- Replaces the vault while leaving all recipient balances fixed. -/
def vaultState (s : State n) (v : Vault) : State n := ⟨v, s.balances⟩
/-- A request attempt builds and authenticates the canonical message, including the supplied
execution suffix, then returns the projected wallet and recipient update or a refusal before
external CPI effects. -/
def attempt (c : Context n) (s : State n) (slot : U64) : Request n → Result (Option (State n))
  | .withdraw sponsor i amount nonce expiry signature => do
    let msg ← withdraw_message c.scope sponsor (c.address i) amount nonce expiry
    let result ← withdraw s.vault (payment c s i amount nonce) expiry slot
        (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) signature)
    match result with
    | .Ok p => Result.ok (some (paidState s i p))
    | .Err _ => Result.ok none
  | .authorize sponsor nonce expiry head signature => do
    let msg ← plan_message c.scope sponsor nonce expiry head
    let result ← authorize s.vault nonce expiry head slot (c.rent true)
        (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) signature)
    match result with
    | .Ok v => Result.ok (some (vaultState s v))
    | .Err _ => Result.ok none
  | .claim i amount nonce next => do
    let msg ← pay_message c.scope (c.address i) amount nonce s.vault.expiry next
    let result ← claim s.vault (payment c s i amount nonce) next slot (c.hash msg.val)
    match result with
    | .Ok p => Result.ok (some (paidState s i p))
    | .Err _ => Result.ok none
  | .execute sponsor nonce expiry target count suffix signature => do
    let msg ← execute_header c.scope sponsor nonce expiry target count
    let result ← execute s.vault nonce expiry slot
        (c.verify c.scope.key WALLET_CONTEXT.val (c.hash (msg.val ++ suffix)) signature)
    match result with
    | .Ok v => Result.ok (some (vaultState s v))
    | .Err _ => Result.ok none
/-- Rust refusal preserves the entire projected state; extraction effects remain explicit. -/
def step (c : Context n) (s : State n) (input : U64 × Request n) : Result (State n) := do
  let result ← attempt c s input.1 input.2
  Result.ok (result.getD s)
/-- Executable arbitrary-length trace, including core refusals. -/
def trace (c : Context n) (s : State n) : List (U64 × Request n) → Result (State n)
  | [] => Result.ok s
  | input :: rest => do
    let next ← step c s input
    trace c next rest
/-- Successful evaluation relation for arbitrary finite Rust-core instruction traces. -/
inductive Runs (c : Context n) : State n → List (U64 × Request n) → State n → Prop
  | nil (s) : Runs c s [] s
  | cons {s next final input rest} : step c s input = .ok next →
      Runs c next rest final → Runs c s (input :: rest) final
/-- A refused request leaves the entire projected sequence state unchanged. -/
theorem refusal_unchanged (c : Context n) (s : State n) (input : U64 × Request n)
    (h : attempt c s input.1 input.2 = .ok none) : step c s input = .ok s := by
  simp [step, h]
/-- Induction over the four extracted wallet decisions extends a one-step invariant to every
finite trace. The caller supplies the initial invariant. -/
theorem trace_invariant (c : Context n) (P : State n → Prop)
    (closed : ∀ s input next, step c s input = .ok next → P s → P next)
    {s final : State n} {inputs : List (U64 × Request n)}
    (initial : P s) (run : Runs c s inputs final) : P final := by
  induction run with
  | nil => exact initial
  | cons h _ ih => exact ih (closed _ _ _ h initial)
/-- Every run in the sequence relation evaluates to the same final state through the trace function.
-/
theorem runs_trace {c : Context n} {s final : State n} {inputs : List (U64 × Request n)}
    (run : Runs c s inputs final) : trace c s inputs = .ok final := by
  induction run with
  | nil => rfl
  | cons h _ ih => simp [trace, h, ih]
/-- Applying a payment to one recipient leaves every other recipient balance unchanged. -/
theorem other_recipient (s : State n) (i j : Fin n) (p : Paid) (h : j ≠ i) :
    (paidState s i p).balances j = s.balances j := by simp [paidState, h]
/-- Sum over every registered recipient, not merely the last payment destination. -/
def recipientTotal (s : State n) : Nat :=
  ∑ i : Fin n, (s.balances i).val
/-- Sums the vault and all represented recipient balances. -/
def total (s : State n) : Nat := s.vault.lamports.val + recipientTotal s

/-- A payment preserving the vault-plus-selected-recipient sum preserves the total projected ledger
balance. -/
theorem paid_total (s : State n) (i : Fin n) (p : Paid)
    (conserved : p.vault.lamports.val + p.recipient_lamports.val =
      s.vault.lamports.val + (s.balances i).val) :
    total (paidState s i p) = total s := by
  have old := Finset.sum_erase_add Finset.univ (fun j : Fin n => (s.balances j).val)
    (Finset.mem_univ i)
  have new := Finset.sum_erase_add Finset.univ
    (fun j : Fin n => ((paidState s i p).balances j).val) (Finset.mem_univ i)
  have same : (∑ j ∈ Finset.univ.erase i, ((paidState s i p).balances j).val) =
      ∑ j ∈ Finset.univ.erase i, (s.balances j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_erase] at hj
    simp [paidState, hj.1]
  rw [same] at new
  have selected : ((paidState s i p).balances i).val = p.recipient_lamports.val := by simp [paidState]
  rw [selected] at new
  change p.vault.lamports.val + (∑ j : Fin n, ((paidState s i p).balances j).val) =
    s.vault.lamports.val + (∑ j : Fin n, (s.balances j).val)
  omega
/-- For Rust `authorize` and `execute`, a returned vault with unchanged funds preserves the ledger
sum. A later CPI is outside this projection. -/
theorem vault_total (s : State n) (v : Vault) (h : v.lamports = s.vault.lamports) :
    total (vaultState s v) = total s := by simp [total, recipientTotal, vaultState, h]
/-- Rust request nonce is supplied by the caller and checked by every successful core action. -/
def requestNonce : Request n → U64
  | .withdraw _ _ _ nonce _ _ => nonce
  | .authorize _ nonce _ _ _ => nonce
  | .claim _ _ nonce _ => nonce
  | .execute _ nonce _ _ _ _ _ => nonce
/-- A sequence state is rent-safe when its vault balance covers the rent for its current allocation.
-/
def RentSafe (c : Context n) (s : State n) : Prop :=
  (c.rent s.vault.extended).val ≤ s.vault.lamports.val
/-- Rust `withdraw`, `authorize`, `claim` and `execute` each return a success or refusal in the
ledger. Hash and verifier answers are parameters. -/
theorem attempt_total (c : Context n) (s : State n) (slot : U64) (q : Request n) :
    ∃ out, attempt c s slot q = .ok out := by
  cases q with
  | withdraw sponsor i a no e sig =>
    obtain ⟨msg, hm⟩ := withdraw_message_total c.scope sponsor (c.address i) a no e
    obtain ⟨r, hr⟩ := wallet_withdraw_total s.vault (payment c s i a no) e slot
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig)
    cases r <;> simp [attempt, hm, hr]
  | authorize sponsor no e head sig =>
    obtain ⟨msg, hm⟩ := plan_message_total c.scope sponsor no e head
    obtain ⟨r, hr⟩ := wallet_authorize_total s.vault no e head slot (c.rent true)
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig)
    cases r <;> simp [attempt, hm, hr]
  | claim i a no next =>
    obtain ⟨msg, hm⟩ := pay_message_total c.scope (c.address i) a no s.vault.expiry next
    obtain ⟨r, hr⟩ := wallet_claim_total s.vault (payment c s i a no) next slot (c.hash msg.val)
    cases r <;> simp [attempt, hm, hr]
  | execute sponsor no e target count suffix sig =>
    obtain ⟨msg, hm⟩ := execute_header_total c.scope sponsor no e target count
    obtain ⟨r, hr⟩ := wallet_execute_total s.vault no e slot
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash (msg.val ++ suffix)) sig)
    cases r <;> simp [attempt, hm, hr]
/-- Every finite list of timed wallet requests evaluates to a final projected ledger state. -/
theorem trace_total (c : Context n) (s : State n) (inputs : List (U64 × Request n)) :
    ∃ final, trace c s inputs = .ok final := by
  induction inputs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons input rest ih =>
    obtain ⟨out,h⟩ := attempt_total c s input.1 input.2
    obtain ⟨final,hf⟩ := ih (out.getD s)
    exact ⟨final,by simp [trace, step, h, hf]⟩
/-- Every finite list of timed wallet requests admits a run from any initial projected state. -/
theorem runs_exist (c : Context n) (s : State n) (inputs : List (U64 × Request n)) :
    ∃ final, Runs c s inputs final := by
  induction inputs generalizing s with
  | nil => exact ⟨s,.nil s⟩
  | cons input rest ih =>
    obtain ⟨out,h⟩ := attempt_total c s input.1 input.2
    obtain ⟨final,run⟩ := ih (out.getD s)
    exact ⟨final,.cons (by simp [step,h]) run⟩
/-- Withdrawal, authorization and execute verify the digest of the canonical request under the
enrolled key in the wallet context. Execute includes the supplied suffix. A claim matches the hash
of the canonical payment to a nonzero stored head. -/
def Authorized (c : Context n) (s : State n) (q : Request n) : Prop :=
  match q with
  | .withdraw sponsor i a no e sig => ∃ msg, withdraw_message c.scope sponsor (c.address i) a no e = .ok msg ∧
      c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig = true
  | .authorize sponsor no e head sig => ∃ msg, plan_message c.scope sponsor no e head = .ok msg ∧
      c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig = true
  | .claim i a no next => ∃ msg, pay_message c.scope (c.address i) a no s.vault.expiry next = .ok msg ∧
      s.vault.head ≠ zeroHead ∧ s.vault.head = c.hash msg.val
  | .execute sponsor no e target count suffix sig => ∃ msg, execute_header c.scope sponsor no e target count = .ok msg ∧
      c.verify c.scope.key WALLET_CONTEXT.val (c.hash (msg.val ++ suffix)) sig = true
/-- Rust success summary used to lift local arithmetic to the full arbitrary trace. -/
structure SuccessFacts (c : Context n) (s out : State n) (q : Request n) : Prop where
  current : requestNonce q = s.vault.nonce
  advanced : out.vault.nonce.val = s.vault.nonce.val + 1
  conserved : total out = total s
  rent : RentSafe c s → RentSafe c out
  authorized : Authorized c s q
  positive : 0 < s.vault.lamports.val → 0 < out.vault.lamports.val
/-- A successful attempt uses the current nonce, increments it once, is authorized, conserves
projected funds, and preserves any initial rent safety and positive vault balance. -/
theorem attempt_success (c : Context n) (s out : State n) (slot : U64) (q : Request n)
    (h : attempt c s slot q = .ok (some out)) : SuccessFacts c s out q := by
  cases q with
  | withdraw sponsor i a no e sig =>
    obtain ⟨msg, hm⟩ := withdraw_message_total c.scope sponsor (c.address i) a no e
    obtain ⟨r, hr⟩ := wallet_withdraw_total s.vault (payment c s i a no) e slot
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig)
    cases r <;> simp [attempt, hm, hr] at h
    rename_i p
    cases h
    have f := wallet_withdraw_success _ _ _ _ _ _ hr
    refine ⟨f.paid.current, f.paid.advanced, paid_total _ _ _ ?_, ?_, ?_, fun _ => f.paid.retained⟩
    · have h₁ := f.paid.spent; have h₂ := f.paid.credited
      simp only [payment] at h₁ h₂; omega
    · intro _; simpa [RentSafe, paidState, f.extended, payment] using f.paid.rent
    · exact ⟨msg,hm,f.authorized⟩
  | authorize sponsor no e head sig =>
    obtain ⟨msg, hm⟩ := plan_message_total c.scope sponsor no e head
    obtain ⟨r, hr⟩ := wallet_authorize_total s.vault no e head slot (c.rent true)
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig)
    cases r <;> simp [attempt, hm, hr] at h
    rename_i v
    cases h
    have f := wallet_authorize_success _ _ _ _ _ _ _ _ hr
    refine ⟨f.current, f.advanced, vault_total _ _ f.lamports, ?_, ?_, ?_⟩
    · intro safe
      simp only [RentSafe, vaultState, f.lamports, f.extended] at *
      by_cases he : s.vault.extended = true
      · simpa [he] using safe
      · have he' : s.vault.extended = false := Bool.eq_false_iff.mpr he
        by_cases hh : head = zeroHead
        · simpa [he',hh] using safe
        · simpa [he',hh] using f.expansion_rent he' hh
    · exact ⟨msg,hm,f.authorized⟩
    · simp [vaultState, f.lamports]
  | claim i a no next =>
    obtain ⟨msg, hm⟩ := pay_message_total c.scope (c.address i) a no s.vault.expiry next
    obtain ⟨r, hr⟩ := wallet_claim_total s.vault (payment c s i a no) next slot (c.hash msg.val)
    cases r <;> simp [attempt, hm, hr] at h
    rename_i p
    cases h
    have f := wallet_claim_success _ _ _ _ _ _ hr
    refine ⟨f.paid.current, f.paid.advanced, paid_total _ _ _ ?_, ?_, ?_, fun _ => f.paid.retained⟩
    · have h₁ := f.paid.spent; have h₂ := f.paid.credited
      simp only [payment] at h₁ h₂; omega
    · intro _; simpa [RentSafe, paidState, f.allocation, f.extended, payment] using f.paid.rent
    · exact ⟨msg,hm,f.active,f.committed⟩
  | execute sponsor no e target count suffix sig =>
    obtain ⟨msg, hm⟩ := execute_header_total c.scope sponsor no e target count
    obtain ⟨r, hr⟩ := wallet_execute_total s.vault no e slot
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash (msg.val ++ suffix)) sig)
    cases r <;> simp [attempt, hm, hr] at h
    rename_i v
    cases h
    have f := wallet_execute_success _ _ _ _ _ _ hr
    refine ⟨f.current, f.advanced, vault_total _ _ f.lamports, ?_, ?_, ?_⟩
    · simp [RentSafe, vaultState, f.lamports, f.extended]
    · exact ⟨msg,hm,f.authorized⟩
    · simp [vaultState, f.lamports]
/-- An extracted wallet decision either leaves the ledger unchanged or returns one nonce-advancing
authorized update. External deposits are outside the ledger. -/
theorem step_cases (c : Context n) (s out : State n) (input : U64 × Request n)
    (h : step c s input = .ok out) : out = s ∨ SuccessFacts c s out input.2 := by
  obtain ⟨r,hr⟩ := attempt_total c s input.1 input.2
  cases r with
  | none => left; simpa [step,hr] using h.symm
  | some next =>
    have he : next = out := by simpa [step,hr] using h
    subst out
    exact Or.inr (attempt_success c s next input.1 input.2 hr)
/-- Every finite wallet run preserves the total balance of the vault and all projected recipients.
-/
theorem runs_total (run : Runs c s inputs final) : total final = total s := by
  induction run with
  | nil => rfl
  | cons h _ ih =>
    rcases step_cases _ _ _ _ h with he | f
    · subst he; exact ih
    · exact ih.trans f.conserved
/-- Every finite wallet run starting rent-safe ends rent-safe. -/
theorem runs_rent (run : Runs c s inputs final) (safe : RentSafe c s) : RentSafe c final :=
  trace_invariant c (RentSafe c) (by
    intro before input after h hs
    rcases step_cases _ _ _ _ h with he | f
    · simpa [he] using hs
    · exact f.rent hs) safe run
/-- The vault nonce never decreases over a finite wallet run. -/
theorem runs_nonce (run : Runs c s inputs final) : s.vault.nonce.val ≤ final.vault.nonce.val := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons h _ ih =>
    rcases step_cases _ _ _ _ h with he | f
    · subst he; exact ih
    · have ha := f.advanced; omega
/-- For every Runs derivation, a strictly positive initial vault balance implies a strictly positive
final vault balance. -/
theorem runs_positive (run : Runs c s inputs final) :
    0 < s.vault.lamports.val → 0 < final.vault.lamports.val := by
  induction run with
  | nil => exact id
  | cons h _ ih =>
    rcases step_cases _ _ _ _ h with rfl | f
    · exact ih
    · exact fun hp => ih (f.positive hp)

/-- After an accepted request and any intervening wallet run, that request cannot succeed at any
retry slot, and an initially positive vault remains positive. -/
theorem separated_replay (first : attempt c s slot q = .ok (some after))
    (between : Runs c after inputs later) :
    (0 < s.vault.lamports.val → 0 < later.vault.lamports.val) ∧
      ¬ ∃ out, attempt c later laterSlot q = .ok (some out) := by
  have f := attempt_success c s after slot q first
  refine ⟨fun hp => runs_positive between (f.positive hp), ?_⟩
  intro ⟨out,h⟩
  have g := attempt_success c later out laterSlot q h
  have mono := runs_nonce between
  have hf := f.current; have hg := g.current; have ha := f.advanced
  rw [← hf] at ha
  rw [← hg] at mono
  omega
/-- A successful step that changes the projected state must have an authorized request. -/
theorem changed_authorized (h : step c s input = .ok out) (changed : out ≠ s) :
    Authorized c s input.2 := by
  rcases step_cases _ _ _ _ h with he | f
  · exact False.elim (changed he)
  · exact f.authorized

end Basalt.Sequence
