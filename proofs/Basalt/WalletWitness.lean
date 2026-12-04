import Basalt.WalletConsequences
open Aeneas Aeneas.Std Aeneas.Std.Result basalt_core
set_option linter.unusedSimpArgs false
namespace Basalt
/-- Rust wallet fixtures: pure decoded inputs; no claim about wrapper cryptography. -/
def walletFixture : Vault := ⟨20#u64, 5#u64, true, Array.repeat 32#usize 1#u8, 90#u64⟩
def walletPayment : Payment := ⟨3#u64, 5#u64, 40#u64, 17#u64⟩
/-- The Rust `next_nonce` fixture advances from five to six. This calculation covers one input. -/
private theorem fixture_nonce_succ : U64.checked_add 5#u64 1#u64 = some 6#u64 := by decide
/-- Rust `settle` debits three lamports from the funded fixture. The starting balance is
supplied. -/
private theorem fixture_debit : U64.checked_sub 20#u64 3#u64 = some 17#u64 := by decide
/-- Rust `settle` credits three lamports to the fixture recipient. The starting balance is
supplied. -/
private theorem fixture_credit : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
/-- The Rust `next_nonce` fixture at the largest u64 has no successor. This calculation covers
that boundary. -/
private theorem fixture_nonce_exhausted : U64.checked_add 18446744073709551615#u64 1#u64 = none := by decide
/-- The stored Rust `claim` fixture head differs from the empty head. No hash implementation is
used. -/
private theorem fixture_head_ne_zero : Array.repeat 32#usize 1#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
/-- Rust withdraw — inclusive expiry succeeds at the exact rent floor. The caller supplies the
verification answer. -/
theorem wallet_withdraw_witness : ∃ out,
    withdraw walletFixture walletPayment 90#u64 90#u64 true = .ok (.Ok out) ∧
    out.vault.lamports = 17#u64 ∧ out.recipient_lamports = 43#u64 ∧ out.vault.nonce = 6#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,true,zeroHead,0#u64⟩,43#u64⟩,?_,rfl,rfl,rfl⟩
  simp [withdraw, live, settle, next_nonce, walletFixture, walletPayment, lift,
    core.result.Result.Insts.CoreOpsTry.branch,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero]

/-- Rust execute — inclusive expiry succeeds and clears a previous plan. CPI execution is external. -/
theorem wallet_execute_witness : ∃ out,
    execute walletFixture 5#u64 90#u64 90#u64 true = .ok (.Ok out) ∧
    out.head = zeroHead ∧ out.expiry = 0#u64 := by
  refine ⟨⟨20#u64,6#u64,true,zeroHead,0#u64⟩,?_,rfl,rfl⟩
  simp [execute, live, next_nonce, walletFixture, lift,
    core.result.Result.Insts.CoreOpsTry.branch,
    fixture_nonce_succ, fixture_nonce_exhausted]

/-- Rust authorize — a zero head cancels the plan while retaining extended allocation. The caller
supplies the verification answer. -/
theorem wallet_cancel_witness : ∃ out,
    authorize walletFixture 5#u64 90#u64 zeroHead 90#u64 17#u64 true = .ok (.Ok out) ∧
    out.head = zeroHead ∧ out.expiry = 0#u64 ∧ out.extended = true := by
  refine ⟨⟨20#u64,6#u64,true,zeroHead,0#u64⟩,?_,rfl,rfl,rfl⟩
  simp [authorize, live, next_nonce, walletFixture, lift, wallet_array_ne,
    core.result.Result.Insts.CoreOpsTry.branch,
    fixture_nonce_succ, fixture_nonce_exhausted]

/-- Rust claim — matching last link pays at inclusive expiry and clears expiry. The caller supplies
the payment link. -/
theorem wallet_claim_witness : ∃ out,
    claim walletFixture walletPayment zeroHead 90#u64 walletFixture.head = .ok (.Ok out) ∧
    out.vault.lamports = 17#u64 ∧ out.vault.expiry = 0#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,true,zeroHead,0#u64⟩,43#u64⟩,?_,rfl,rfl⟩
  simp [claim, live, settle, next_nonce, walletFixture, walletPayment, lift,
    wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero]

/-- Rust live — zero expiry refuses even at slot zero; one slot late refuses. The shell supplies
the current state and slot. -/
theorem wallet_expiry_witness : live 0#u64 0#u64 = .ok (.Err Refusal.Expired) ∧
    live 91#u64 90#u64 = .ok (.Err Refusal.Expired) := by exact ⟨rfl,rfl⟩
/-- Rust settle — the rent boundary is strict below the floor. The caller supplies balances and
rent. -/
theorem wallet_rent_witness : settle walletFixture {walletPayment with rent_floor := 18#u64} =
    .ok (.Err Refusal.Funds) := by
  simp [settle, next_nonce, walletFixture, walletPayment, lift,
    core.result.Result.Insts.CoreOpsTry.branch,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero]

/-- Rust next_nonce — exhausted u64 refuses without wrapping. The shell supplies the current state
and slot. -/
theorem wallet_nonce_boundary_witness : next_nonce {walletFixture with nonce := 18446744073709551615#u64}
    18446744073709551615#u64 = .ok (.Err Refusal.NonceExhausted) := by
  simp [next_nonce, walletFixture, lift, fixture_nonce_succ, fixture_nonce_exhausted]


/-- Rust authorize — base cancellation stays base without charging expansion rent. The caller
supplies the verification answer. -/
theorem wallet_base_cancel_witness : ∃ out,
    authorize {walletFixture with extended := false, head := zeroHead, expiry := 0#u64}
      5#u64 90#u64 zeroHead 90#u64 30#u64 true = .ok (.Ok out) ∧
    out.extended = false ∧ out.head = zeroHead ∧ out.expiry = 0#u64 := by
  refine ⟨⟨20#u64,6#u64,false,zeroHead,0#u64⟩,?_,rfl,rfl,rfl⟩
  simp [authorize, claim, withdraw, execute, live, settle, next_nonce, walletFixture, walletPayment,
    lift, wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero, fixture_nonce_exhausted]
/-- Rust `authorize` installs a new head when the base vault meets expansion rent exactly.
Allocation is applied by the shell. -/
theorem wallet_install_witness : ∃ out,
    authorize {walletFixture with extended := false, head := zeroHead, expiry := 0#u64}
      5#u64 90#u64 walletFixture.head 90#u64 20#u64 true = .ok (.Ok out) ∧
    out.extended = true ∧ out.head = walletFixture.head ∧ out.expiry = 90#u64 := by
  refine ⟨⟨20#u64,6#u64,true,walletFixture.head,90#u64⟩,?_,rfl,rfl,rfl⟩
  simp [authorize, claim, withdraw, execute, live, settle, next_nonce, walletFixture, walletPayment,
    lift, wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero, fixture_nonce_exhausted]
/-- Rust `authorize` replaces both head and expiry on an extended vault, with an expansion rent
larger than its balance. Rent is an input. -/
theorem wallet_replace_witness : ∃ out,
    authorize walletFixture 5#u64 100#u64 (Array.repeat 32#usize 2#u8) 90#u64 30#u64 true =
      .ok (.Ok out) ∧ out.head ≠ walletFixture.head ∧ out.expiry = 100#u64 := by
  have active : Array.repeat 32#usize 2#u8 ≠ Array.repeat 32#usize 0#u8 := by decide
  refine ⟨⟨20#u64,6#u64,true,Array.repeat 32#usize 2#u8,100#u64⟩,?_,by decide,rfl⟩
  simp [authorize, claim, withdraw, execute, live, settle, next_nonce, walletFixture, walletPayment,
    lift, wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fixture_nonce_succ, fixture_debit, fixture_credit, active, fixture_nonce_exhausted]
/-- Rust claim — a nonzero successor retains the live plan and exact payment. The caller supplies
the payment link. -/
theorem wallet_claim_keep_witness : ∃ out,
    claim walletFixture walletPayment walletFixture.head 90#u64 walletFixture.head = .ok (.Ok out) ∧
    out.vault.head = walletFixture.head ∧ out.vault.expiry = 90#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,true,walletFixture.head,90#u64⟩,43#u64⟩,?_,rfl,rfl⟩
  simp [authorize, claim, withdraw, execute, live, settle, next_nonce, walletFixture, walletPayment,
    lift, wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero, fixture_nonce_exhausted]
/-- Rust withdraw — a smaller base rent floor accepts the same debit rejected at the extended
floor. The caller supplies balances and rent. -/
theorem wallet_base_rent_witness : ∃ out,
    withdraw {walletFixture with extended := false, head := zeroHead, expiry := 0#u64}
      {walletPayment with rent_floor := 16#u64} 90#u64 90#u64 true = .ok (.Ok out) ∧
    out.vault.extended = false ∧ out.vault.lamports = 17#u64 := by
  refine ⟨⟨⟨17#u64,6#u64,false,zeroHead,0#u64⟩,43#u64⟩,?_,rfl,rfl⟩
  simp [authorize, claim, withdraw, execute, live, settle, next_nonce, walletFixture, walletPayment,
    lift, wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero, fixture_nonce_exhausted]
/-- Rust wallet operations: an unsigned valid request and a wrong nonce refuse. The caller supplies
the verification answer. -/
theorem wallet_refusal_witness :
    withdraw walletFixture walletPayment 90#u64 90#u64 false = .ok (.Err Refusal.Signature) ∧
    execute walletFixture 4#u64 90#u64 90#u64 true = .ok (.Err Refusal.Nonce) ∧
    authorize walletFixture 5#u64 90#u64 zeroHead 90#u64 20#u64 false = .ok (.Err Refusal.Signature) ∧
    claim {walletFixture with head := zeroHead} walletPayment zeroHead 90#u64 zeroHead =
      .ok (.Err Refusal.Plan) := by
  simp [authorize, claim, withdraw, execute, live, settle, next_nonce, walletFixture, walletPayment,
    lift, wallet_array_eq, wallet_array_ne, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fixture_nonce_succ, fixture_debit, fixture_credit, fixture_head_ne_zero, fixture_nonce_exhausted]
/-- The recipient addition in Rust `settle` exceeds u64 at this fixture balance. The starting
balance is supplied. -/
private theorem fixture_credit_overflows : U64.checked_add 18446744073709551615#u64 3#u64 = none := by decide
/-- Rust settle — recipient credit cannot wrap u64. The caller supplies balances and rent. -/
theorem wallet_credit_boundary_witness :
    settle walletFixture {walletPayment with recipient_lamports := 18446744073709551615#u64} =
      .ok (.Err Refusal.Overflow) := by
  simp [settle, next_nonce, walletFixture, walletPayment, lift, fixture_nonce_succ, fixture_debit,
    fixture_credit_overflows, core.result.Result.Insts.CoreOpsTry.branch]

/-- Rust `withdraw`, `authorize`, `claim` and `execute` all refuse nonce four on a vault at five.
The core receives the verification answer and payment link. The shell supplies the current
state and slot. -/
theorem wallet_wrong_nonce_witness :
    let p : Payment := { walletPayment with nonce := 4#u64 }
    (∃ e, withdraw walletFixture p 90#u64 90#u64 true = .ok (.Err e)) ∧
    (∃ e, authorize walletFixture 4#u64 90#u64 zeroHead 90#u64 20#u64 true = .ok (.Err e)) ∧
    (∃ e, claim walletFixture p zeroHead 90#u64 walletFixture.head = .ok (.Err e)) ∧
    (∃ e, execute walletFixture 4#u64 90#u64 90#u64 true = .ok (.Err e)) := by
  intro p
  exact ⟨wallet_withdraw_wrong_nonce _ _ _ _ _ (by decide),
    wallet_authorize_wrong_nonce _ _ _ _ _ _ _ (by decide),
    wallet_claim_wrong_nonce _ _ _ _ _ (by decide), wallet_execute_wrong_nonce _ _ _ _ _ (by decide)⟩

/-- Rust `withdraw`, `authorize`, `claim` and `execute` refuse one slot after
expiry. The runtime supplies the slot. -/
theorem wallet_all_expired_witness :
    (∃ e, withdraw walletFixture walletPayment 90#u64 91#u64 true = .ok (.Err e)) ∧
    (∃ e, authorize walletFixture 5#u64 90#u64 zeroHead 91#u64 20#u64 true = .ok (.Err e)) ∧
    (∃ e, claim walletFixture walletPayment zeroHead 91#u64 walletFixture.head = .ok (.Err e)) ∧
    (∃ e, execute walletFixture 5#u64 90#u64 91#u64 true = .ok (.Err e)) := by
  exact ⟨wallet_withdraw_expired _ _ _ _ _ (Or.inr (by decide)),
    wallet_authorize_expired _ _ _ _ _ _ _ (Or.inr (by decide)),
    wallet_claim_expired _ _ _ _ _ (Or.inr (by decide)), wallet_execute_expired _ _ _ _ _ (Or.inr (by decide))⟩
/-- Rust `authorize` refuses an underfunded base expansion and `claim` refuses the
same base vault. The fixture supplies the rent and verification answer. -/
theorem wallet_base_plan_guards_witness :
    let v : Vault := { walletFixture with extended := false, head := zeroHead, expiry := 0#u64 }
    authorize v 5#u64 90#u64 walletFixture.head 90#u64 21#u64 true = .ok (.Err Refusal.Funds) ∧
      claim v walletPayment zeroHead 90#u64 v.head = .ok (.Err Refusal.Plan) := by
  intro v
  constructor
  · have h := wallet_authorize_plan_result v 90#u64 90#u64 21#u64 6#u64 walletFixture.head
      (by decide) (by decide) fixture_nonce_succ
    simpa [v, walletFixture, zeroHead, fixture_head_ne_zero] using h
  · exact wallet_claim_base_refused _ _ _ _ _ rfl

end Basalt
