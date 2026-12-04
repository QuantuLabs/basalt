import Basalt.WalletPlans
import Basalt.Encoding
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace Basalt.Sequence
open basalt_core
abbrev Address := Array U8 32#usize
/-- Finite recipient ledger, with unique actual addresses. Vault is a separate account. -/
structure Context (n : Nat) where
  scope : Scope
  address : Fin n → Address
  distinct : Function.Injective address
  separate : ∀ i, address i ≠ scope.vault
  rent : Bool → U64
  hash : List U8 → Address
  verify : Address → List U8 → Address → List U8 → Bool
structure State (n : Nat) where
  vault : Vault
  balances : Fin n → U64
inductive Request (n : Nat) where
  | withdraw (recipient : Fin n) (amount nonce expiry : U64) (signature : List U8)
  | authorize (nonce expiry : U64) (head : Address) (signature : List U8)
  | claim (recipient : Fin n) (amount nonce : U64) (next : Address)
  | execute (nonce expiry : U64) (target : Address) (count : U8)
      (suffix signature : List U8)
/-- Ledger balance and rent are obtained from state, never from untrusted payment fields. -/
def payment (c : Context n) (s : State n) (i : Fin n) (amount nonce : U64) : Payment :=
  ⟨amount, nonce, s.balances i, c.rent s.vault.extended⟩
def paidState (s : State n) (i : Fin n) (p : Paid) : State n :=
  ⟨p.vault, fun j => if j = i then p.recipient_lamports else s.balances j⟩
def vaultState (s : State n) (v : Vault) : State n := ⟨v, s.balances⟩
/-- Rust withdraw/authorize/claim/execute and actual message builders, projected onto
    wallet+ledger only. Hash/verifier are explicit parameters, using the enrolled key.
    Execute authenticates extracted header followed by shell-resolved meta/data suffix;
    It models the pre-CPI core projection: external CPI transfers, unsolicited deposits, fees,
    buffers, initialization, account validation, hashing syscall and runtime rollback are outside.
    Actual execute may receive external lamports; closed-ledger equality does not claim their sum. -/
def attempt (c : Context n) (s : State n) (slot : U64) : Request n → Result (Option (State n))
  | .withdraw i amount nonce expiry signature => do
    let msg ← withdraw_message c.scope (c.address i) amount nonce expiry
    let result ← withdraw s.vault (payment c s i amount nonce) expiry slot
        (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) signature)
    match result with
    | .Ok p => Result.ok (some (paidState s i p))
    | .Err _ => Result.ok none
  | .authorize nonce expiry head signature => do
    let msg ← plan_message c.scope nonce expiry head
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
  | .execute nonce expiry target count suffix signature => do
    let msg ← execute_header c.scope nonce expiry target count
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
/-- A refusal from Rust `withdraw`, `authorize`, `claim` or `execute` leaves every projected
ledger field unchanged. Shell effects are outside the projection. -/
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
/-- The run relation evaluates the extracted `withdraw`, `authorize`, `claim` and `execute` calls.
External transactions are outside the trace. -/
theorem runs_trace {c : Context n} {s final : State n} {inputs : List (U64 × Request n)}
    (run : Runs c s inputs final) : trace c s inputs = .ok final := by
  induction run with
  | nil => rfl
  | cons h _ ih => simp [trace, h, ih]
/-- A Rust `Paid` result from `withdraw` or `claim` alters only the selected balance in the
ledger. Runtime account aliasing is excluded by the context. -/
theorem other_recipient (s : State n) (i j : Fin n) (p : Paid) (h : j ≠ i) :
    (paidState s i p).balances j = s.balances j := by simp [paidState, h]
/-- Rust `authorize` and `execute` return only a vault, retaining every recipient balance in this
projection. CPI is external. -/
theorem nonpayment_recipients (s : State n) (v : Vault) :
    (vaultState s v).balances = s.balances := rfl
/-- Sum over every registered recipient, not merely the last payment destination. -/
def recipientTotal (s : State n) : Nat :=
  ∑ i : Fin n, (s.balances i).val
def total (s : State n) : Nat := s.vault.lamports.val + recipientTotal s

/-- A conserved Rust `settle` result preserves the sum over all recipient balances and the vault.
The participating accounts must be distinct. -/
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
  | .withdraw _ _ nonce _ _ => nonce
  | .authorize nonce _ _ _ => nonce
  | .claim _ _ nonce _ => nonce
  | .execute nonce _ _ _ _ _ => nonce
/-- Rent applies to the actual allocated vault size. External deposits are outside this closed trace. -/
def RentSafe (c : Context n) (s : State n) : Prop :=
  (c.rent s.vault.extended).val ≤ s.vault.lamports.val
/-- Rust `withdraw`, `authorize`, `claim` and `execute` each return a success or refusal in the
ledger. Hash and verifier answers are parameters. -/
theorem attempt_total (c : Context n) (s : State n) (slot : U64) (q : Request n) :
    ∃ out, attempt c s slot q = .ok out := by
  cases q with
  | withdraw i a no e sig =>
    obtain ⟨msg, hm⟩ := withdraw_message_total c.scope (c.address i) a no e
    obtain ⟨r, hr⟩ := wallet_withdraw_total s.vault (payment c s i a no) e slot
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig)
    cases r <;> simp [attempt, hm, hr]
  | authorize no e head sig =>
    obtain ⟨msg, hm⟩ := plan_message_total c.scope no e head
    obtain ⟨r, hr⟩ := wallet_authorize_total s.vault no e head slot (c.rent true)
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig)
    cases r <;> simp [attempt, hm, hr]
  | claim i a no next =>
    obtain ⟨msg, hm⟩ := pay_message_total c.scope (c.address i) a no s.vault.expiry next
    obtain ⟨r, hr⟩ := wallet_claim_total s.vault (payment c s i a no) next slot (c.hash msg.val)
    cases r <;> simp [attempt, hm, hr]
  | execute no e target count suffix sig =>
    obtain ⟨msg, hm⟩ := execute_header_total c.scope no e target count
    obtain ⟨r, hr⟩ := wallet_execute_total s.vault no e slot
      (c.verify c.scope.key WALLET_CONTEXT.val (c.hash (msg.val ++ suffix)) sig)
    cases r <;> simp [attempt, hm, hr]
/-- Every finite sequence of extracted wallet decisions returns a final ledger, including
sequences with refusals. Runtime instruction dispatch is external. -/
theorem trace_total (c : Context n) (s : State n) (inputs : List (U64 × Request n)) :
    ∃ final, trace c s inputs = .ok final := by
  induction inputs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons input rest ih =>
    obtain ⟨out,h⟩ := attempt_total c s input.1 input.2
    obtain ⟨final,hf⟩ := ih (out.getD s)
    exact ⟨final,by simp [trace, step, h, hf]⟩
/-- Every finite list of Rust wallet requests has a run, including refused requests. The shell
supplies the list. -/
theorem runs_exist (c : Context n) (s : State n) (inputs : List (U64 × Request n)) :
    ∃ final, Runs c s inputs final := by
  induction inputs generalizing s with
  | nil => exact ⟨s,.nil s⟩
  | cons input rest ih =>
    obtain ⟨out,h⟩ := attempt_total c s input.1 input.2
    obtain ⟨final,run⟩ := ih (out.getD s)
    exact ⟨final,.cons (by simp [step,h]) run⟩
/-- Rust authorization binds the extracted message, wallet context, and enrolled key.
    Hash security and verifier correctness are parameters; execute suffix resolution is shell-owned. -/
def Authorized (c : Context n) (s : State n) (q : Request n) : Prop :=
  match q with
  | .withdraw i a no e sig => ∃ msg, withdraw_message c.scope (c.address i) a no e = .ok msg ∧
      c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig = true
  | .authorize no e head sig => ∃ msg, plan_message c.scope no e head = .ok msg ∧
      c.verify c.scope.key WALLET_CONTEXT.val (c.hash msg.val) sig = true
  | .claim i a no next => ∃ msg, pay_message c.scope (c.address i) a no s.vault.expiry next = .ok msg ∧
      s.vault.head ≠ zeroHead ∧ s.vault.head = c.hash msg.val
  | .execute no e target count suffix sig => ∃ msg, execute_header c.scope no e target count = .ok msg ∧
      c.verify c.scope.key WALLET_CONTEXT.val (c.hash (msg.val ++ suffix)) sig = true
/-- Rust success summary used to lift local arithmetic to the full arbitrary trace. -/
structure SuccessFacts (c : Context n) (s out : State n) (q : Request n) : Prop where
  current : requestNonce q = s.vault.nonce
  advanced : out.vault.nonce.val = s.vault.nonce.val + 1
  conserved : total out = total s
  rent : RentSafe c s → RentSafe c out
  authorized : Authorized c s q
  positive : 0 < s.vault.lamports.val → 0 < out.vault.lamports.val
/-- A successful Rust `withdraw`, `authorize`, `claim` or `execute` advances the nonce and
preserves total funds and rent safety. Rent is supplied externally. -/
theorem attempt_success (c : Context n) (s out : State n) (slot : U64) (q : Request n)
    (h : attempt c s slot q = .ok (some out)) : SuccessFacts c s out q := by
  cases q with
  | withdraw i a no e sig =>
    obtain ⟨msg, hm⟩ := withdraw_message_total c.scope (c.address i) a no e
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
  | authorize no e head sig =>
    obtain ⟨msg, hm⟩ := plan_message_total c.scope no e head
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
  | execute no e target count suffix sig =>
    obtain ⟨msg, hm⟩ := execute_header_total c.scope no e target count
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
/-- Rust `withdraw`, `authorize`, `claim` and `execute` preserve the sum over the vault and all
recipients along any finite trace. External transfers are outside this sum. -/
theorem runs_total (run : Runs c s inputs final) : total final = total s := by
  induction run with
  | nil => rfl
  | cons h _ ih =>
    rcases step_cases _ _ _ _ h with he | f
    · subst he; exact ih
    · exact ih.trans f.conserved
/-- A rent-safe vault stays rent-safe under the four Rust wallet decisions. The context supplies
rent for each allocation. -/
theorem runs_rent (run : Runs c s inputs final) (safe : RentSafe c s) : RentSafe c final :=
  trace_invariant c (RentSafe c) (by
    intro before input after h hs
    rcases step_cases _ _ _ _ h with he | f
    · simpa [he] using hs
    · exact f.rent hs) safe run
/-- The four Rust wallet decisions never decrease the nonce across a finite trace. The trace
concerns one vault lineage. -/
theorem runs_nonce (run : Runs c s inputs final) : s.vault.nonce.val ≤ final.vault.nonce.val := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons h _ ih =>
    rcases step_cases _ _ _ _ h with he | f
    · subst he; exact ih
    · have ha := f.advanced; omega
theorem runs_positive (run : Runs c s inputs final) :
    0 < s.vault.lamports.val → 0 < final.vault.lamports.val := by
  induction run with
  | nil => exact id
  | cons h _ ih =>
    rcases step_cases _ _ _ _ h with rfl | f
    · exact ih
    · exact fun hp => ih (f.positive hp)

/-- A request accepted by Rust `withdraw`, `authorize`, `claim` or `execute` is refused after any
intervening requests and at any retry slot. The trace follows one vault lineage. -/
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
/-- Each change comes from an authorized Rust `withdraw`, `authorize`, `claim` or `execute`. CPI
effects occur outside the trace. -/
theorem changed_authorized (h : step c s input = .ok out) (changed : out ≠ s) :
    Authorized c s input.2 := by
  rcases step_cases _ _ _ _ h with he | f
  · exact False.elim (changed he)
  · exact f.authorized
/-- Concrete one-recipient context. Constant cryptographic answers are a parameter fixture,
    not a claim about SHA-256 or SLH-DSA. Addresses remain distinct from the vault. -/
def witnessContext : Context 1 where
  scope := ⟨Array.repeat 32#usize 2#u8, Array.repeat 32#usize 3#u8,
    Array.repeat 32#usize 1#u8, Array.repeat 32#usize 4#u8⟩
  address := fun _ => Array.repeat 32#usize 0#u8
  distinct := fun _ _ _ => Subsingleton.elim _ _
  separate := by intro i; decide +kernel
  rent := fun _ => 10#u64
  hash := fun _ => Array.repeat 32#usize 0#u8
  verify := fun _ _ _ _ => true
def witnessInitial : State 1 :=
  ⟨⟨210#u64, 0#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 0#u64⟩
def witnessFirst : State 1 :=
  ⟨⟨110#u64, 1#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 100#u64⟩
def witnessFinal : State 1 :=
  ⟨⟨10#u64, 2#u64, false, Array.repeat 32#usize 0#u8, 0#u64⟩, fun _ => 200#u64⟩
def witnessRequest (nonce : U64) : Request 1 := .withdraw 0 100#u64 nonce 10#u64 []
/-- The head used by the Rust `claim` fixture is nonzero. Its test hash is supplied explicitly. -/
private theorem nonzero_head : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by
  decide +kernel
/-- The first Rust `withdraw` fixture can increment its nonce. This is a fixed arithmetic
input. -/
private theorem first_nonce_succ : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide +kernel
/-- The second Rust `withdraw` fixture advances its nonce from one to two. This calculation
covers one input. -/
private theorem second_nonce_succ : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide +kernel
/-- The first Rust `withdraw` fixture debits 100 from a vault holding 210. The balance is
supplied. -/
private theorem first_vault_debit : U64.checked_sub 210#u64 100#u64 = some 110#u64 := by decide +kernel
/-- The second Rust `withdraw` fixture debits 100 from the remaining 110. The balance is
supplied. -/
private theorem second_vault_debit : U64.checked_sub 110#u64 100#u64 = some 10#u64 := by decide +kernel
/-- The first Rust `withdraw` fixture credits 100 to an empty recipient. The balance is
supplied. -/
private theorem first_recipient_credit : U64.checked_add 0#u64 100#u64 = some 100#u64 := by decide +kernel
/-- The second Rust `withdraw` fixture can credit the recipient. This is a fixed arithmetic
input. -/
private theorem second_recipient_credit : U64.checked_add 100#u64 100#u64 = some 200#u64 := by decide +kernel
/-- A concrete Rust `withdraw` succeeds against a funded ledger. The verifier is a parameter. -/
theorem witness_first_success :
    attempt witnessContext witnessInitial 1#u64 (witnessRequest 0#u64) = .ok (some witnessFirst) := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope (witnessContext.address 0)
    100#u64 0#u64 10#u64
  simp only [attempt, witnessRequest, hm]
  simp [witnessContext, witnessInitial, witnessFirst, witnessFinal,
    payment, paidState, vaultState,
    withdraw, authorize, claim, settle, live, next_nonce, wallet_array_eq, wallet_array_ne,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    first_nonce_succ, second_nonce_succ, first_vault_debit, second_vault_debit, first_recipient_credit, second_recipient_credit, lift, zeroHead, nonzero_head]
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- Rust `withdraw` applies the successful balance update to the core ledger.
The fixture uses the supplied verifier. -/
theorem witness_transfer :
    step witnessContext witnessInitial (1#u64, witnessRequest 0#u64) = .ok witnessFirst := by
  simp [step, witness_first_success]

/-- A second Rust `withdraw` reaches the rent floor exactly. The fixture supplies the rent
schedule. -/
theorem witness_rent_boundary :
    step witnessContext witnessFirst (2#u64, witnessRequest 1#u64) = .ok witnessFinal := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope (witnessContext.address 0)
    100#u64 1#u64 10#u64
  simp only [step, attempt, witnessRequest, hm]
  simp [witnessContext, witnessInitial, witnessFirst, witnessFinal,
    payment, paidState, vaultState,
    withdraw, authorize, claim, settle, live, next_nonce, wallet_array_eq, wallet_array_ne,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    first_nonce_succ, second_nonce_succ, first_vault_debit, second_vault_debit, first_recipient_credit, second_recipient_credit, lift, zeroHead, nonzero_head]
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- Rust `withdraw` refuses the original signed request after a different successful withdrawal.
The verifier in this example is constant. -/
theorem witness_replay_refusal :
    attempt witnessContext witnessFinal 3#u64 (witnessRequest 0#u64) = .ok none := by
  obtain ⟨msg,hm⟩ := withdraw_message_total witnessContext.scope (witnessContext.address 0)
    100#u64 0#u64 10#u64
  simp only [attempt, witnessRequest, hm]
  simp [witnessContext, witnessInitial, witnessFirst, witnessFinal,
    payment, paidState, vaultState,
    withdraw, authorize, claim, settle, live, next_nonce, wallet_array_eq, wallet_array_ne,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    first_nonce_succ, second_nonce_succ, first_vault_debit, second_vault_debit, first_recipient_credit, second_recipient_credit, lift, zeroHead, nonzero_head]

/-- After the intervening transfer, a replayed Rust `withdraw` leaves every projected balance and
vault field unchanged. The fixture supplies the verification answer. -/
theorem witness_separated_replay :
    step witnessContext witnessFinal (3#u64, witnessRequest 0#u64) = .ok witnessFinal :=
  refusal_unchanged _ _ _ witness_replay_refusal

/-- A concrete trace of Rust `withdraw` includes two successes and a refusal at a later slot. The
clock comes from the caller. -/
theorem witness_trace : Runs witnessContext witnessInitial
    [(1#u64, witnessRequest 0#u64), (2#u64, witnessRequest 1#u64),
      (3#u64, witnessRequest 0#u64)] witnessFinal :=
  .cons witness_transfer (.cons witness_rent_boundary (.cons witness_separated_replay (.nil _)))
/-- Rust authorize concrete allocation expands a funded vault under the signed plan. -/
def witnessPlanContext : Context 1 :=
  { witnessContext with hash := fun _ => Array.repeat 32#usize 1#u8 }
def witnessPlan : State 1 :=
  ⟨⟨210#u64, 1#u64, true, Array.repeat 32#usize 1#u8, 10#u64⟩, fun _ => 0#u64⟩
def witnessClaimed : State 1 :=
  ⟨⟨110#u64, 2#u64, true, zeroHead, 0#u64⟩, fun _ => 100#u64⟩
/-- A concrete Rust `authorize` expands a rent-funded base vault. Runtime reallocation is
external. -/
theorem witness_authorize : step witnessPlanContext witnessInitial
    (1#u64, .authorize 0#u64 10#u64 (Array.repeat 32#usize 1#u8) []) = .ok witnessPlan := by
  obtain ⟨msg,hm⟩ := plan_message_total witnessPlanContext.scope 0#u64 10#u64
    (Array.repeat 32#usize 1#u8)
  simp only [step, attempt, hm]
  simp [witnessContext, witnessPlanContext, witnessInitial, witnessFirst, witnessFinal,
    witnessPlan, witnessClaimed, payment, paidState, vaultState,
    withdraw, authorize, claim, settle, live, next_nonce, wallet_array_eq, wallet_array_ne,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    first_nonce_succ, second_nonce_succ, first_vault_debit, second_vault_debit, first_recipient_credit, second_recipient_credit, lift, zeroHead, nonzero_head]

/-- A concrete Rust `claim` pays against a nonzero matching head. The example uses its own hash
function. -/
theorem witness_claim : step witnessPlanContext witnessPlan
    (2#u64, .claim 0 100#u64 1#u64 zeroHead) = .ok witnessClaimed := by
  obtain ⟨msg,hm⟩ := pay_message_total witnessPlanContext.scope (witnessPlanContext.address 0)
    100#u64 1#u64 witnessPlan.vault.expiry zeroHead
  simp only [step, attempt, hm]
  simp [witnessContext, witnessPlanContext, witnessInitial, witnessFirst, witnessFinal,
    witnessPlan, witnessClaimed, payment, paidState, vaultState,
    withdraw, authorize, claim, settle, live, next_nonce, wallet_array_eq, wallet_array_ne,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    first_nonce_succ, second_nonce_succ, first_vault_debit, second_vault_debit, first_recipient_credit, second_recipient_credit, lift, zeroHead, nonzero_head]
  funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
/-- Two Rust `withdraw` calls and a refused replay conserve the sum over the vault and recipient.
External transfers are outside the fixture. -/
theorem witness_conservation : total witnessFinal = total witnessInitial := by
  exact runs_total witness_trace
/-- A concrete Rust `withdraw` trace ends at the supplied rent floor. Rent collection is outside
the trace. -/
theorem witness_rent : RentSafe witnessContext witnessFinal := by
  apply runs_rent witness_trace
  change 10 ≤ 210
  omega
def witnessExecuted : State 1 :=
  ⟨⟨210#u64, 1#u64, false, zeroHead, 0#u64⟩, fun _ => 0#u64⟩
/-- Rust execute nonvacuity proves only its authenticated pre-CPI wallet transition. -/
theorem witness_execute : step witnessContext witnessInitial
    (1#u64, .execute 0#u64 10#u64 zeroHead 0#u8 [] []) = .ok witnessExecuted := by
  obtain ⟨msg,hm⟩ := execute_header_total witnessContext.scope 0#u64 10#u64 zeroHead 0#u8
  simp only [step,attempt,hm]
  simp [witnessContext,witnessInitial,witnessExecuted,vaultState,execute,live,next_nonce,
    first_nonce_succ, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, lift,zeroHead]
end Basalt.Sequence
