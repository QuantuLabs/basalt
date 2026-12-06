/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellEffects
import Basalt.ShellWire
import Basalt.ShellIntegrity

/-! # Committed vault persistence

Proves participant balance conservation, enrollment-identity preservation, rent consequences and
nonce monotonicity for successful instructions and committed traces. Separates active-vault
changes from preserved accounts and derives refusal of separated replay.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {c : Callee n} {l : Ledger n} {slot : U64}

/-- The participating indices selected by the successful opcode branch. -/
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
  | @withdraw v r t s d x =>
    apply paymentLedger_frame
    all_goals apply away
    all_goals by_cases self : s.idx = r.idx <;> simp [Success.inputs, self]
  | authorize x => exact put_other _ _ _ _ (away _ (by simp [Success.inputs]))
  | claim d x =>
    exact paymentLedger_frame _ _ _ _ _ i
      (away _ (by simp [Success.inputs])) (away _ (by simp [Success.inputs]))
  | execute x =>
    apply x.unchanged i (away _ (by simp [Success.inputs]))
    rintro ⟨e, he, same, _⟩
    exact away e.outer (x.callMetas.outer_mem he) same.symm
  | receipt d x => exact x.others i (away _ (by simp [Success.inputs])) (away _ (by simp [Success.inputs]))

/-- The total balance of the distinct participating accounts is conserved. -/
theorem Success.participating_lamports_eq (x : Success w c l slot) :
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
  | @authorize v t sponsor x =>
    cases active
    have enc : encode (storeInput (l v.idx).data true x.next) x.next = .ok (true,x.data) := x.encode_eq
    have h := store_resize_only_authorize _ _ _ true enc (by
      simpa only [Success.ledger, Authorized.ledger, put_here] using changed)
    exact ⟨rfl, rfl, h.2.2.1, by simpa [Success.ledger, Authorized.ledger] using h.2.2.2⟩

/-- For distinct vault and recipient indices, the withdrawal leaves a positive vault balance
covering its effective floor at the exit data length. -/
theorem Withdrawn.exit_rent {v r t sponsor : Ref n} (x : Withdrawn w l slot v r t sponsor) (d : v.idx ≠ r.idx) :
    0 < (x.ledger v.idx).lamports.val ∧
      (w.rent (x.ledger v.idx).data.length).val ≤ (x.ledger v.idx).lamports.val := by
  have size : (x.ledger v.idx).data.length = (l v.idx).data.length := by
    simpa only [Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ d] using
      encoded_same_length _ _ _ x.encode_eq
  rw [size]
  exact (x.balances d).2.2

/-- Given Claimed and distinct vault/recipient indices, the exit vault has positive lamports and
covers modeled rent for its actual exit data length. -/
theorem Claimed.exit_rent {v r : Ref n} (x : Claimed w l slot v r) (d : v.idx ≠ r.idx) :
    0 < (x.ledger v.idx).lamports.val ∧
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

/-- Vault persistence requires final program ownership, a decodable record with the enrolled key and
minimum nonce, and a positive final balance whenever the entry balance was positive. -/
structure VaultPersists (w : World n) (entry final : Cell) (key : Addr) (minNonce : Nat) : Prop where
  owned : final.owner = w.program
  record : ∃ after, decode final.data = .ok (some after) ∧ after.key = key ∧ minNonce ≤ after.nonce.val
  positive : 0 < entry.lamports.val → 0 < final.lamports.val

private theorem VaultPersists.follow {entry middle final : Cell} {key : Addr} {lower : Nat}
    (p : VaultPersists w entry middle key lower)
    (step : ∀ r, middle.owner = w.program → decode middle.data = .ok (some r) →
      VaultPersists w middle final r.key r.nonce.val) : VaultPersists w entry final key lower := by
  obtain ⟨mid, rm, km, nm⟩ := p.record
  have q := step mid p.owned rm
  obtain ⟨after, ra, ka, na⟩ := q.record
  exact ⟨q.owned, ⟨after, ra, ka.trans km, nm.trans na⟩, fun h => q.positive (p.positive h)⟩

private theorem VaultPersists.nonce_bound {entry final : Cell} {key : Addr} {lower : Nat}
    (p : VaultPersists w entry final key lower) :
    ∃ r, final.owner = w.program ∧ decode final.data = .ok (some r) ∧ lower ≤ r.nonce.val := by
  obtain ⟨r, hr, _, hn⟩ := p.record
  exact ⟨r, p.owned, hr, hn⟩

/-- The active vault remains enrolled at the incremented nonce. -/
theorem Success.consumed_vault (x : Success w c l slot) {i : Fin n} (active : x.active = some i) :
    ∃ before, decode (l i).data = .ok (some before) ∧
      VaultPersists w (l i) (x.ledger i) before.key (before.nonce.val + 1) := by
  cases x with
  | init | receipt => cases active
  | withdraw d x =>
    cases active
    refine ⟨_, x.loaded.decoded, ?_, ⟨_, x.decoded d, rfl, x.core.paid.advanced.ge⟩,
      fun _ => (x.exit_rent d).1⟩
    simpa only [Success.ledger, Withdrawn.ledger, paymentLedger_vault _ _ _ _ _ d] using x.loaded.owned
  | authorize x =>
    cases active
    refine ⟨_, x.loaded.decoded, ?_, ⟨_, x.decoded, rfl, x.core.advanced.ge⟩, ?_⟩
    · simpa only [Success.ledger, Authorized.ledger, put_here] using x.loaded.owned
    · intro h
      simpa only [Success.ledger, x.balances] using h
  | claim d x =>
    cases active
    refine ⟨_, x.loaded.decoded, ?_, ⟨_, x.decoded d, rfl, x.core.paid.advanced.ge⟩,
      fun _ => (x.exit_rent d).1⟩
    simpa only [Success.ledger, Claimed.ledger, paymentLedger_vault _ _ _ _ _ d] using x.loaded.owned
  | execute x =>
    cases active
    exact ⟨_, x.loaded.decoded, (x.basalt_preserved _ x.loaded.owned).1,
      ⟨_, x.decoder, rfl, x.core_facts.advanced.ge⟩, fun h => h.trans_le x.nondecrease⟩

/-- Given Success, Basalt ownership and a decoded input record at i, the exit remains Basalt-owned
and decodes with the same key and nonce at least the input nonce, and positive input balance implies
positive exit balance. -/
theorem Success.vault_persists (x : Success w c l slot) (i : Fin n) (before : Record)
    (owned : (l i).owner = w.program) (read : decode (l i).data = .ok (some before)) :
    VaultPersists w (l i) (x.ledger i) before.key before.nonce.val := by
  by_cases active : x.active = some i
  · obtain ⟨old, ro, p⟩ := x.consumed_vault active
    obtain rfl := decoded_unique read ro
    obtain ⟨after, ra, ka, na⟩ := p.record
    exact ⟨p.owned, ⟨after, ra, ka, by omega⟩, p.positive⟩
  · obtain ⟨owner, same, balances⟩ := x.outside_vault i owned ⟨before, read⟩ active
    exact ⟨owner.trans owned, ⟨before, same ▸ read, rfl, le_rfl⟩, fun h => h.trans_le balances⟩

theorem Success.nonce_nondecreasing (x : Success w c l slot) (i : Fin n) (before : Record)
    (owned : (l i).owner = w.program) (read : decode (l i).data = .ok (some before)) :
    ∃ after, (x.ledger i).owner = w.program ∧
      decode (x.ledger i).data = .ok (some after) ∧ before.nonce.val ≤ after.nonce.val :=
  (x.vault_persists i before owned read).nonce_bound

/-- One raw committed instruction includes rollback of every refused dispatch. -/
theorem committed_vault_persists (o : Oracle w c) (slot : U64)
    (refs : List (Ref n)) (data : Bytes) (i : Fin n) (before : Record)
    (owned : (l i).owner = w.program) (read : decode (l i).data = .ok (some before)) :
    let out := commit l (dispatch w c o l slot refs data)
    VaultPersists w (l i) (out i) before.key before.nonce.val := by
  cases h : dispatch w c o l slot refs data with
  | error e => exact ⟨owned, ⟨before, read, rfl, le_rfl⟩, id⟩
  | ok out =>
    obtain ⟨x, _, rfl⟩ := dispatch_success h
    exact x.vault_persists i before owned read

theorem committed_nonce_nondecreasing (o : Oracle w c) (slot : U64)
    (refs : List (Ref n)) (data : Bytes) (i : Fin n) (before : Record)
    (owned : (l i).owner = w.program) (read : decode (l i).data = .ok (some before)) :
    let out := commit l (dispatch w c o l slot refs data)
    ∃ after, (out i).owner = w.program ∧ decode (out i).data = .ok (some after) ∧
      before.nonce.val ≤ after.nonce.val :=
  (committed_vault_persists o slot refs data i before owned read).nonce_bound

/-- Finite committed ledgers include System allocation at arbitrary targets and instructions with
arbitrary slots, inputs, and callee results, including refusal rollback. -/
inductive CommittedTrace (w : World n) (c : Callee n) : Ledger n → Ledger n → Prop where
  | nil {l : Ledger n} : CommittedTrace w c l l
  | system {l out : Ledger n} {target : Fin n} (a : SystemAllocation w l target)
      (rest : CommittedTrace w c a.ledger out) : CommittedTrace w c l out
  | step {l out : Ledger n} (o : Oracle w c) (slot : U64) (refs : List (Ref n)) (data : Bytes)
      (rest : CommittedTrace w c (commit l (dispatch w c o l slot refs data)) out) :
      CommittedTrace w c l out

/-- At every committed prefix the vault retains its owner, key, positive balance and nonce bound. -/
theorem CommittedTrace.vault_persists {out : Ledger n} (trace : CommittedTrace w c l out)
    (i : Fin n) (before : Record) (owned : (l i).owner = w.program)
    (read : decode (l i).data = .ok (some before)) :
    VaultPersists w (l i) (out i) before.key before.nonce.val := by
  induction trace generalizing before with
  | nil => exact ⟨owned, ⟨before, read, rfl, le_rfl⟩, id⟩
  | system a rest ih =>
    rw [a.owned_unchanged i owned] at ih
    exact ih before owned read
  | step o slot refs data rest ih =>
    exact (committed_vault_persists o slot refs data i before owned read).follow ih

theorem CommittedTrace.nonce_nondecreasing {out : Ledger n} (trace : CommittedTrace w c l out)
    (i : Fin n) (before : Record) (owned : (l i).owner = w.program)
    (read : decode (l i).data = .ok (some before)) :
    ∃ after, (out i).owner = w.program ∧ decode (out i).data = .ok (some after) ∧
      before.nonce.val ≤ after.nonce.val :=
  (trace.vault_persists i before owned read).nonce_bound

/-- Enrollment leaves at least one lamport at every subsequent committed prefix. -/
theorem Initialized.vault_persists {payer v system : Ref n} (x : Initialized w l payer v system)
    {out : Ledger n} (trace : CommittedTrace w c x.ledger out) :
    0 < (out v.idx).lamports.val ∧ (out v.idx).owner = w.program ∧
      ∃ after, decode (out v.idx).data = .ok (some after) ∧ after.key = x.key := by
  obtain ⟨_, _, _, owner, _, read⟩ := x.enrollment_record
  have p := trace.vault_persists v.idx _ owner read
  obtain ⟨after, ra, key, _⟩ := p.record
  refine ⟨p.positive ?_, p.owned, after, ra, key⟩
  rw [x.vault_effect]
  refine Nat.le_trans ?_ x.postcheck.2.2
  rw [x.rent_call]
  exact le_max_left 1#u64 (w.rent 81)

/-- After a nonce is consumed, the vault persists above that nonce throughout the interleaving. -/
theorem separated_replay (first : Success w c l slot) (i : Fin n)
    (active : first.active = some i) {out : Ledger n}
    (between : CommittedTrace w c first.ledger out) {nonce expiry : U64}
    (used : first.terms = some (nonce,expiry)) :
    (∃ before, decode (l i).data = .ok (some before) ∧ before.nonce = nonce ∧
      VaultPersists w (l i) (out i) before.key (before.nonce.val + 1)) ∧
    ∀ {laterSlot} (later : Success w c out laterSlot), later.active = some i →
      ∀ {laterExpiry}, later.terms ≠ some (nonce,laterExpiry) := by
  obtain ⟨before, read, p⟩ := first.consumed_vault active
  have persists := p.follow (between.vault_persists i)
  obtain ⟨old, _, u, e, ro, _, terms, current, _⟩ := first.nonce_expiry active
  have consumed : before.nonce = nonce := by
    rw [← decoded_unique ro read, ← current]
    exact congrArg Prod.fst (Option.some.inj (terms.symm.trans used))
  refine ⟨⟨before, read, consumed, persists⟩, ?_⟩
  intro laterSlot later laterActive laterExpiry reused
  obtain ⟨mid, rm, _, above⟩ := persists.record
  obtain ⟨rec, _, q, _, rr, _, laterTerms, laterCurrent, _⟩ := later.nonce_expiry laterActive
  have sameNonce : q = nonce := congrArg Prod.fst (Option.some.inj (laterTerms.symm.trans reused))
  rw [decoded_unique rm rr, ← laterCurrent, sameNonce, consumed] at above
  omega

/-- A successful dispatch preserves the sum over distinct input accounts. -/
theorem dispatch_participating_lamports_eq {o : Oracle w c} {refs : List (Ref n)} {data : Bytes} {out : Ledger n}
    (h : dispatch w c o l slot refs data = .ok out) :
    (∑ i ∈ (refs.map Ref.idx).toFinset, (out i).lamports.val) =
      ∑ i ∈ (refs.map Ref.idx).toFinset, (l i).lamports.val := by
  obtain ⟨x, observed, rfl⟩ := dispatch_success h
  obtain ⟨_, _, _, actual, _⟩ := run_wire observed
  simpa only [Success.participants, actual] using x.participating_lamports_eq

end Basalt.Shell
