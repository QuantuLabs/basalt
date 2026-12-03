import Basalt.Wallet
open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP basalt_core
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace Basalt
/-- Rust authorize: exact nonce, money, allocation and plan transition on success. -/
structure WalletAuthorizeFacts (v : Vault) (n e : U64) (newHead : Array U8 32#usize)
    (s rent : U64) (signed : Bool) (out : Vault) : Prop where
  current : n = v.nonce
  advanced : out.nonce.val = v.nonce.val + 1
  authorized : signed = true
  live : e ≠ 0#u64 ∧ s ≤ e
  lamports : out.lamports = v.lamports
  extended : out.extended = (v.extended || decide (newHead ≠ zeroHead))
  head : out.head = newHead
  expiry : out.expiry = if newHead = zeroHead then 0#u64 else e
  expansion_rent : v.extended = false → newHead ≠ zeroHead → rent.val ≤ v.lamports.val
/-- Rust authorize — unconditional Rust-result totality. The caller supplies the verification
answer. -/
theorem wallet_authorize_total (v : Vault) (n e : U64) (newHead : Array U8 32#usize)
    (s rent : U64) (signed : Bool) : ∃ r, authorize v n e newHead s rent signed = .ok r := by
  obtain ⟨lr,hl⟩ := wallet_live_total s e
  obtain ⟨nr,hn⟩ := wallet_nonce_total v n
  simp only [authorize,hl,hn]
  cases lr <;> cases nr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, wallet_array_ne]
  all_goals by_cases hz : newHead = zeroHead <;> cases he : v.extended <;>
    simp_all [zeroHead]
  all_goals split <;> simp
/-- Rust authorize — all successful core effects including rent on base expansion. The caller
supplies the verification answer. -/
theorem wallet_authorize_success (v : Vault) (n e : U64) (newHead : Array U8 32#usize)
    (s rent : U64) (signed : Bool) (out : Vault)
    (h : authorize v n e newHead s rent signed = .ok (.Ok out)) :
    WalletAuthorizeFacts v n e newHead s rent signed out := by
  obtain ⟨lr,hl⟩ := wallet_live_total s e
  obtain ⟨nr,hn⟩ := wallet_nonce_total v n
  simp only [authorize,hl,hn] at h
  cases lr <;> cases nr <;> cases signed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, wallet_array_ne] at h
  have nf := wallet_nonce_success v n _ hn
  have lf := wallet_live_success s e hl
  split at h <;> cases he : v.extended <;> simp [he] at h
  all_goals try (split at h <;> simp_all)
  all_goals cases h; constructor <;> simp_all <;> omega
/-- Rust claim: exact successful core effects; link hashing remains a wrapper obligation. -/
structure WalletClaimFacts (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid) : Prop where
  paid : WalletPaidFacts v p out.vault.lamports out.recipient_lamports out.vault.nonce
  extended : v.extended = true
  active : v.head ≠ zeroHead
  live : v.expiry ≠ 0#u64 ∧ s ≤ v.expiry
  committed : v.head = link
  allocation : out.vault.extended = true
  head : out.vault.head = next
  expiry : out.vault.expiry = if next = zeroHead then 0#u64 else v.expiry
/-- Rust claim — unconditional Rust-result totality. The caller supplies the payment link. -/
theorem wallet_claim_total (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) : ∃ r, claim v p next s link = .ok r := by
  obtain ⟨lr,hl⟩ := wallet_live_total s v.expiry
  obtain ⟨pr,hp⟩ := wallet_settle_total v p
  simp only [claim, wallet_array_eq, wallet_array_ne, hl, hp]
  cases he : v.extended <;> simp [he]
  by_cases hz : v.head = Array.repeat 32#usize 0#u8 <;> simp only [hz, ↓reduceIte]
  · exact ⟨_,rfl⟩
  by_cases hm : v.head = link <;> simp only [hm, decide_true, decide_false, ↓reduceIte]
  all_goals cases lr <;> cases pr <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  all_goals rename_i u triple; rcases triple with ⟨k,c,n⟩; split <;> exact ⟨_,rfl⟩
/-- Rust claim — successful payment requires the current nonempty matching commitment. The caller
supplies the payment link. -/
theorem wallet_claim_success (v : Vault) (p : Payment) (next : Array U8 32#usize)
    (s : U64) (link : Array U8 32#usize) (out : Paid)
    (h : claim v p next s link = .ok (.Ok out)) : WalletClaimFacts v p next s link out := by
  obtain ⟨lr,hl⟩ := wallet_live_total s v.expiry
  obtain ⟨pr,hp⟩ := wallet_settle_total v p
  simp only [claim, wallet_array_eq, wallet_array_ne, hl, hp] at h
  cases he : v.extended <;> simp [he] at h
  split at h <;> simp_all
  cases lr with
  | Err err => simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    cases u
    cases pr with
    | Err err =>
      simp_all [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      split at h <;> simp_all
    | Ok triple =>
      rcases triple with ⟨k,c,n⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
      simp at h
      split at h <;> simp_all
      all_goals split at h <;> simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h <;> cases h
      all_goals exact ⟨wallet_settle_success v p k c n hp,he,by simp_all [zeroHead],
        wallet_live_success s v.expiry hl,by simp_all,rfl,by simp_all,by simp_all [zeroHead]⟩
/-- On a live verified request with an available next nonce, Rust `authorize`
returns the exact installed, replaced or cancelled state, or Funds on unfunded
base expansion. The caller supplies verification and the expansion rent. -/
theorem wallet_authorize_plan_result (v : Vault) (e s rent next : U64)
    (head : Array U8 32#usize) (nonzero : e ≠ 0#u64) (onTime : s ≤ e)
    (advance : U64.checked_add v.nonce 1#u64 = some next) :
    authorize v v.nonce e head s rent true =
      if head ≠ zeroHead ∧ v.extended = false ∧ v.lamports < rent then .ok (.Err Refusal.Funds)
      else .ok (.Ok { v with
        nonce := next
        head := head
        extended := v.extended || decide (head ≠ zeroHead)
        expiry := if head = zeroHead then 0#u64 else e }) := by
  have hl : live s e = .ok (.Ok ()) := by simp [live, nonzero, not_lt_of_ge onTime]
  have hn : next_nonce v v.nonce = .ok (.Ok next) := by simp [next_nonce, advance, lift]
  cases he : v.extended <;> by_cases hz : head = Array.repeat 32#usize 0#u8 <;>
    by_cases hr : v.lamports < rent <;>
    simp [authorize, hl, hn, core.result.Result.Insts.CoreOpsTry.branch, wallet_array_ne,
      zeroHead, he, hz, hr]

/-- Rust `claim` on any base vault returns Plan before it can pay. The account allocation
flag is an input to the core. -/
theorem wallet_claim_base_refused (v : Vault) (p : Payment) (next link : Array U8 32#usize)
    (s : U64) (base : v.extended = false) :
    claim v p next s link = .ok (.Err Refusal.Plan) := by simp [claim, base]

end Basalt
