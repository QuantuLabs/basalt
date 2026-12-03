import Basalt.ShellEffects
import Basalt.ShellWire
import Basalt.WalletWitness

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {c : Callee n} {l : Ledger n} {slot : U64}

def Success.participants (x : Success w c l slot) : Finset (Fin n) :=
  (x.inputs.map Ref.idx).toFinset

theorem ResolvedMeta.outer_mem {accounts : List (Ref n)} {count : Usize} {byte : U8}
    (r : ResolvedMeta accounts count byte) : r.outer ∈ accounts :=
  List.mem_of_getElem? r.selected

theorem MetaReads.outer_mem {accounts : List (Ref n)} {count : Usize} {bs : Bytes}
    (r : MetaReads accounts count bs) {e : CallEntry n} (h : e ∈ r.entries) :
    e.outer ∈ accounts := by
  induction r with
  | nil => simp [MetaReads.entries] at h
  | cons head tail ih =>
    simp only [MetaReads.entries, List.mem_cons] at h
    rcases h with rfl | h
    · exact head.outer_mem
    · exact ih h

/-- Every account outside the actual input set retains its entire cell. -/
theorem Success.frame (x : Success w c l slot) (i : Fin n)
    (outside : i ∉ x.participants) : x.ledger i = l i := by
  have away : ∀ r ∈ x.inputs, i ≠ r.idx := by
    intro r hr eq
    apply outside
    simp only [Success.participants, List.mem_toFinset, List.mem_map]
    exact ⟨r, hr, eq.symm⟩
  cases x with
  | init d x => exact x.frame i (away _ (by simp [Success.inputs])) (away _ (by simp [Success.inputs]))
  | withdraw d x =>
    exact paymentLedger_frame _ _ _ _ _ i
      (away _ (by simp [Success.inputs])) (away _ (by simp [Success.inputs]))
  | authorize x => exact put_other _ _ _ _ (away _ (by simp [Success.inputs]))
  | claim d x =>
    exact paymentLedger_frame _ _ _ _ _ i
      (away _ (by simp [Success.inputs])) (away _ (by simp [Success.inputs]))
  | execute x =>
    apply x.unchanged i (away _ (by simp [Success.inputs]))
    rintro ⟨e, he, same, _⟩
    exact away e.outer (x.callMetas.outer_mem he) same.symm
  | receipt d x => exact x.others i (away _ (by simp [Success.inputs])) (away _ (by simp [Success.inputs]))

/-- R1 sums each participating account exactly once. -/
theorem Success.R1 (x : Success w c l slot) :
    (∑ i ∈ x.participants, (x.ledger i).lamports.val) =
      ∑ i ∈ x.participants, (l i).lamports.val := by
  have before := Finset.sum_add_sum_compl x.participants (fun i => (l i).lamports.val)
  have after := Finset.sum_add_sum_compl x.participants (fun i => (x.ledger i).lamports.val)
  have rest : (∑ i ∈ x.participantsᶜ, (x.ledger i).lamports.val) =
      ∑ i ∈ x.participantsᶜ, (l i).lamports.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [x.frame i (Finset.mem_compl.mp hi)]
  have conserved := x.conserved
  unfold total at conserved
  omega

private theorem encoded_same_length (s out : Slice U8) (v : Vault)
    (enc : encode s v = .ok (true,out)) : out.length = s.length := by
  by_contra changed
  have h := store_resize_only_authorize s out v false enc changed
  cases h.1

/-- Identity includes the magic/domain/key prefix and the stored PDA bump. -/
def VaultIdentity (before after : Cell) : Prop :=
  after.owner = before.owner ∧
  (∀ j : Nat, j < 72 ∨ j = 80 → after.data.val[j]! = before.data.val[j]!)

private theorem payment_identity {v r : Ref n} {paid : Paid} {out : Slice U8}
    (d : v.idx ≠ r.idx) (rec : Record) (read : decode (l v.idx).data = .ok (some rec))
    (enc : encode (l v.idx).data paid.vault = .ok (true,out)) :
    VaultIdentity (l v.idx) (paymentLedger l v r paid out v.idx) := by
  rw [paymentLedger_vault _ _ _ _ _ d]
  exact ⟨rfl, fun j hj => store_identity _ _ rec paid.vault false read enc j hj⟩

/-- Existing Basalt-owned vaults retain owner and identity bytes through every success. -/
theorem Success.vault_identity (x : Success w c l slot) (i : Fin n)
    (owned : (l i).owner = w.program) (decodable : ∃ rec, decode (l i).data = .ok (some rec)) :
    VaultIdentity (l i) (x.ledger i) := by
  by_cases active : x.active = some i
  · cases x with
    | init | receipt => cases active
    | withdraw d x => cases active; exact payment_identity d _ x.loaded.decoded x.encode_eq
    | claim d x => cases active; exact payment_identity d _ x.loaded.decoded x.encode_eq
    | authorize x =>
      cases active
      refine ⟨by simp [Success.ledger, Authorized.ledger], ?_⟩
      intro j hj
      simpa only [Success.ledger, Authorized.ledger, put_here] using
        store_identity _ _ x.loaded.record x.next true x.loaded.decoded
          x.encode_eq j hj
    | execute x =>
      cases active
      refine ⟨(x.basalt_preserved _ x.loaded.owned).1.trans owned.symm, ?_⟩
      intro j hj
      change (x.ledger _).data.val[j]! = _
      rw [x.vault_data]
      exact store_identity _ _ x.loaded.record x.next false x.loaded.decoded x.store_eq j hj
  · have h := x.outside_vault i owned decodable active
    exact ⟨h.1, by intro j _; rw [h.2.1]⟩

/-- A changed allocation of an existing vault is precisely an authorize growth from 81 to 121. -/
theorem Success.vault_resize (x : Success w c l slot) (i : Fin n)
    (owned : (l i).owner = w.program) (decodable : ∃ rec, decode (l i).data = .ok (some rec))
    (changed : (x.ledger i).data.length ≠ (l i).data.length) :
    x.opcode = 2 ∧ x.active = some i ∧ (l i).data.length = 81 ∧ (x.ledger i).data.length = 121 := by
  have active : x.active = some i := by
    by_contra away
    exact changed (congrArg Slice.length (x.outside_vault i owned decodable away).2.1)
  cases x with
  | init | receipt => cases active
  | withdraw d x =>
    cases active
    exact False.elim (changed (by
      simpa only [Success.ledger, Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ d] using
        encoded_same_length _ _ _ x.encode_eq))
  | claim d x =>
    cases active
    exact False.elim (changed (by
      simpa only [Success.ledger, Claimed.ledger, paymentLedger_vault _ _ _ _ _ d] using
        encoded_same_length _ _ _ x.encode_eq))
  | execute x =>
    cases active
    exact False.elim (changed (by
      simpa only [Success.ledger, x.vault_data] using encoded_same_length _ _ _ x.store_eq))
  | @authorize v t x =>
    cases active
    have enc : encode (storeInput (l v.idx).data true x.next) x.next = .ok (true,x.data) := x.encode_eq
    have h := store_resize_only_authorize _ _ _ true enc (by
      simpa only [Success.ledger, Authorized.ledger, put_here] using changed)
    exact ⟨rfl, rfl, h.2.2.1, by simpa [Success.ledger, Authorized.ledger] using h.2.2.2⟩

/-- Payment rent is measured at the actual exit allocation. -/
theorem Withdrawn.exit_rent {v r t : Ref n} (x : Withdrawn w l slot v r t) (d : v.idx ≠ r.idx) :
    (w.rent (x.ledger v.idx).data.length).val ≤ (x.ledger v.idx).lamports.val := by
  have size : (x.ledger v.idx).data.length = (l v.idx).data.length := by
    simpa only [Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ d] using
      encoded_same_length _ _ _ x.encode_eq
  rw [size]
  exact (x.balances d).2.2

theorem Claimed.exit_rent {v r : Ref n} (x : Claimed w l slot v r) (d : v.idx ≠ r.idx) :
    (w.rent (x.ledger v.idx).data.length).val ≤ (x.ledger v.idx).lamports.val := by
  have size : (x.ledger v.idx).data.length = (l v.idx).data.length := by
    simpa only [Claimed.ledger, paymentLedger_vault _ _ _ _ _ d] using
      encoded_same_length _ _ _ x.encode_eq
  rw [size]
  exact (x.balances d).2.2

private theorem decoded_unique {s : Slice U8} {a b : Record}
    (ha : decode s = .ok (some a)) (hb : decode s = .ok (some b)) : a = b := by
  have h := ha.symm.trans hb
  simpa only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] using h

/-- The nonce of an old decodable vault cannot decrease in one typed success. -/
theorem Success.nonce_nondecreasing (x : Success w c l slot) (i : Fin n) (before : Record)
    (owned : (l i).owner = w.program) (read : decode (l i).data = .ok (some before)) :
    ∃ after, (x.ledger i).owner = w.program ∧
      decode (x.ledger i).data = .ok (some after) ∧ before.nonce.val ≤ after.nonce.val := by
  have owner := (x.vault_identity i owned ⟨before, read⟩).1.trans owned
  by_cases active : x.active = some i
  · obtain ⟨old, after, nonce, expiry, oldRead, newRead, _, _, advanced, _, _⟩ :=
      x.nonce_expiry active
    have eq := decoded_unique read oldRead
    exact ⟨after, owner, newRead, by rw [eq]; omega⟩
  · have same := (x.outside_vault i owned ⟨before, read⟩ active).2.1
    exact ⟨before, owner, by rw [same]; exact read, Nat.le_refl _⟩

/-- One raw committed instruction includes rollback of every refused dispatch. -/
theorem committed_nonce_nondecreasing (o : Oracle w c) (slot : U64)
    (refs : List (Ref n)) (data : Bytes) (i : Fin n) (before : Record)
    (owned : (l i).owner = w.program) (read : decode (l i).data = .ok (some before)) :
    let out := commit l (dispatch w c o l slot refs data)
    ∃ after, (out i).owner = w.program ∧ decode (out i).data = .ok (some after) ∧
      before.nonce.val ≤ after.nonce.val := by
  cases h : dispatch w c o l slot refs data with
  | error e => exact ⟨before, owned, read, Nat.le_refl _⟩
  | ok out =>
    obtain ⟨x, _, rfl⟩ := dispatch_success h
    exact x.nonce_nondecreasing i before owned read

/-- Finite committed ledgers allow arbitrary slots, inputs, and callee results per instruction. -/
inductive CommittedTrace (w : World n) (c : Callee n) : Ledger n → Ledger n → Prop where
  | nil {l : Ledger n} : CommittedTrace w c l l
  | step {l out : Ledger n} (o : Oracle w c) (slot : U64) (refs : List (Ref n)) (data : Bytes)
      (rest : CommittedTrace w c (commit l (dispatch w c o l slot refs data)) out) :
      CommittedTrace w c l out

/-- Every intermediate success and refusal preserves the old vault and monotone nonce. -/
theorem CommittedTrace.nonce_nondecreasing {out : Ledger n} (trace : CommittedTrace w c l out)
    (i : Fin n) (before : Record) (owned : (l i).owner = w.program)
    (read : decode (l i).data = .ok (some before)) :
    ∃ after, (out i).owner = w.program ∧ decode (out i).data = .ok (some after) ∧
      before.nonce.val ≤ after.nonce.val := by
  induction trace generalizing before with
  | nil => exact ⟨before, owned, read, Nat.le_refl _⟩
  | step o slot refs data rest ih =>
    obtain ⟨middle, om, rm, monotone⟩ := committed_nonce_nondecreasing o slot refs data i before owned read
    obtain ⟨after, oa, ra, further⟩ := ih middle om rm
    exact ⟨after, oa, ra, monotone.trans further⟩

/-- A consumed nonce cannot be used by a later successful action on the same vault,
with an arbitrary finite committed interleaving between the actions. -/
theorem separated_replay (first : Success w c l slot) (i : Fin n)
    (active : first.active = some i) {out : Ledger n}
    (between : CommittedTrace w c first.ledger out) {laterSlot : U64}
    (later : Success w c out laterSlot) (laterActive : later.active = some i)
    {nonce expiry laterExpiry : U64} (used : first.terms = some (nonce,expiry))
    (reused : later.terms = some (nonce,laterExpiry)) : False := by
  obtain ⟨before, consumed, usedNonce, usedExpiry, rb, rc, terms, current, advanced, _, _⟩ :=
    first.nonce_expiry active
  have pair : (usedNonce,usedExpiry) = (nonce,expiry) := Option.some.inj (terms.symm.trans used)
  have consumedOwner : (first.ledger i).owner = w.program := by
    have oldOwner : (l i).owner = w.program := by
      cases first with
      | init | receipt => cases active
      | withdraw d x => cases active; exact x.loaded.owned
      | authorize x => cases active; exact x.loaded.owned
      | claim d x => cases active; exact x.loaded.owned
      | execute x => cases active; exact x.loaded.owned
    exact (first.vault_identity i oldOwner ⟨before,rb⟩).1.trans oldOwner
  obtain ⟨middle, _, rm, monotone⟩ := between.nonce_nondecreasing i consumed consumedOwner rc
  obtain ⟨old, final, laterNonce, checkedExpiry, ro, _, laterTerms, laterCurrent, _, _, _⟩ :=
    later.nonce_expiry laterActive
  have same := decoded_unique rm ro
  have laterPair : (laterNonce,checkedExpiry) = (nonce,laterExpiry) :=
    Option.some.inj (laterTerms.symm.trans reused)
  have n1 : usedNonce = nonce := congrArg Prod.fst pair
  have n2 : laterNonce = nonce := congrArg Prod.fst laterPair
  have n3 := congrArg (fun r : Record => r.nonce.val) same
  have n4 := congrArg UScalar.val current
  have n5 := congrArg UScalar.val laterCurrent
  have n6 := congrArg UScalar.val n1
  have n7 := congrArg UScalar.val n2
  omega

/-- Raw-dispatch form of R1, summing distinct actual input accounts. -/
theorem dispatch_R1 {o : Oracle w c} {refs : List (Ref n)} {data : Bytes} {out : Ledger n}
    (h : dispatch w c o l slot refs data = .ok out) :
    (∑ i ∈ (refs.map Ref.idx).toFinset, (out i).lamports.val) =
      ∑ i ∈ (refs.map Ref.idx).toFinset, (l i).lamports.val := by
  obtain ⟨x, observed, rfl⟩ := dispatch_success h
  obtain ⟨_, _, _, actual, _⟩ := run_wire observed
  simpa only [Success.participants, actual] using x.R1

/-- Concrete decoded-core conformance: 20/40 become 17/43, nonce 5 becomes 6,
and another request retaining nonce 5 is refused. -/
theorem ledger_nonce_witness : ∃ paid,
    withdraw Basalt.walletFixture Basalt.walletPayment 90#u64 90#u64 true = .ok (.Ok paid) ∧
    paid.vault.lamports = 17#u64 ∧ paid.recipient_lamports = 43#u64 ∧
    paid.vault.nonce = 6#u64 ∧
    ∃ err, withdraw paid.vault Basalt.walletPayment 90#u64 90#u64 true = .ok (.Err err) := by
  obtain ⟨paid, success, debit, credit, nonce⟩ := Basalt.wallet_withdraw_witness
  refine ⟨paid, success, debit, credit, nonce, ?_⟩
  apply Basalt.wallet_withdraw_wrong_nonce
  change 5#u64 ≠ paid.vault.nonce
  rw [nonce]
  decide

/-- The existing storage witness supplies a 121-byte result with identical identity bytes. -/
theorem ledger_identity_witness : ∃ out : Slice U8, out.length = 121 ∧
    ∀ j : Nat, j < 72 ∨ j = 80 → out.val[j]! =
      (initialData witnessDomain witnessKey 254#u8).val[j]! := by
  obtain ⟨out, _, _, length, identity⟩ := store_witness
  exact ⟨out, length, identity⟩

end Basalt.Shell
