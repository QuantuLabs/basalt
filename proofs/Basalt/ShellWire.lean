/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Shell

/-! # Raw instruction fields and account envelopes

Reconstructs raw fields and account references from success certificates and relates parsed
nonces and account counts to instruction routing. Proves refusal controls for repeated
references, unknown opcodes, malformed plan fields and empty-plan claims.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

variable {n : Nat} {w : World n} {c : Callee n} {o : Oracle w c}
  {l : Ledger n} {slot : U64} {p v r t g s : Ref n} {fields : Bytes}

/-- Reconstructs the instruction fields corresponding to the recorded receipt change. -/
def ReceiptChange.fieldBytes : ReceiptChange w l p r → Bytes
  | .begin fields .. => fields
  | .advance fields .. => fields
  | .close fields .. => fields

theorem initialize_fields {x : Initialized w l p v t}
    (h : Basalt.Shell.initialize w l p v t fields = .ok x) : x.fields = fields := by
  unfold Basalt.Shell.initialize at h
  iterate 12 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

/-- A successful withdrawal certificate retains exactly the supplied raw field bytes. -/
theorem withdraw_fields {x : Withdrawn w l slot v r t s}
    (h : walletWithdraw w l slot v r t s fields = .ok x) : x.fields = fields := by
  unfold walletWithdraw at h
  iterate 8 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

/-- A successful authorization certificate retains exactly the supplied raw field bytes. -/
theorem authorize_fields {x : Authorized w l slot v t s}
    (h : walletAuthorize w l slot v t s fields = .ok x) : x.fields = fields := by
  unfold walletAuthorize at h
  iterate 8 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

theorem claim_fields {x : Claimed w l slot v r}
    (h : walletClaim w l slot v r fields = .ok x) : x.fields = fields := by
  unfold walletClaim at h
  iterate 6 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

theorem begin_fields {x : ReceiptChange w l p r}
    (h : beginReceipt w l p r fields = .ok x) : x.fieldBytes = fields := by
  unfold beginReceipt at h
  iterate 3 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

theorem advance_fields {x : ReceiptChange w l p r}
    (h : advanceReceipt w l p r fields = .ok x) : x.fieldBytes = fields := by
  unfold advanceReceipt at h
  iterate 3 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

/-- A successful close certificate retains exactly the supplied raw seed bytes. -/
theorem close_fields {x : ReceiptChange w l p r}
    (h : closeReceipt w l p r fields = .ok x) : x.fieldBytes = fields := by
  unfold closeReceipt at h
  iterate 5 obtain ⟨_, _, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have same := Except.ok.inj h
  cases same
  rfl

/-- Actual outer input references, including read-only program and receipt accounts. -/
def Success.inputs : Success w c l slot → List (Ref n)
  | .init (p := p) (v := v) (s := s) .. => [p,v,s]
  | .withdraw (v := v) (r := r) (t := t) (s := s) .. =>
    if s.idx = r.idx then [v,r,t] else [v,r,t,s]
  | .authorize (v := v) (t := t) (s := s) .. => [v,t,s]
  | .claim (v := v) (r := r) .. => [v,r]
  | .execute (v := v) (t := t) (g := g) (s := s) (extras := extras) .. => v :: t :: g :: s :: extras
  | .receipt (s := s) (r := r) .. => [s,r]

/-- Reconstructs the modeled successful branch's raw payload fields. -/
def Success.fieldBytes : Success w c l slot → Bytes
  | .init _ x => x.fields
  | .withdraw _ x => x.fields
  | .authorize x => x.fields
  | .claim _ x => x.fields
  | .execute (fields := fields) _ => fields
  | .receipt _ x => x.fieldBytes

/-- A returned route certificate retains tag, account roles, and the original parameter bytes. -/
theorem route_wire {opcode : Nat} {refs : List (Ref n)}
    {distinct : (refs.map Ref.idx).Nodup} {bound : refs.length ≤ maxAccounts}
    {x : Success w c l slot}
    (h : route w c o l slot opcode fields refs distinct bound = .ok x) :
    x.opcode = opcode ∧ x.inputs = refs ∧ x.fieldBytes = fields := by
  have fresh := distinct
  unfold route at h
  split at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := initialize_fields ha
      exact ⟨rfl, rfl, hf⟩
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := withdraw_fields ha
      exact ⟨rfl, by simp [Success.inputs], hf⟩
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := withdraw_fields ha
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, List.nodup_nil, not_false_eq_true, not_or, and_true] at fresh
      exact ⟨rfl, by simp [Success.inputs, Ne.symm fresh.2.1.2], hf⟩
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := authorize_fields ha
      exact ⟨rfl, rfl, hf⟩
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := claim_fields ha
      exact ⟨rfl, rfl, hf⟩
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      exact ⟨rfl, rfl, rfl⟩
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := begin_fields ha
      have hk := beginReceipt_kind ha
      simp [Success.opcode, Success.inputs, Success.fieldBytes, hk, hf]
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := advance_fields ha
      have hk := advanceReceipt_kind ha
      simp [Success.opcode, Success.inputs, Success.fieldBytes, hk, hf]
    · simp at h
  · split at h
    · obtain ⟨a, ha, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
      have same := Except.ok.inj h
      cases same
      have hf := close_fields ha
      have hk := closeReceipt_kind ha
      simp [Success.opcode, Success.inputs, Success.fieldBytes, hk, hf]
    · simp at h
  · simp at h

/-- Successful raw input is exactly the selected opcode followed by its stored fields. -/
theorem run_wire {refs : List (Ref n)} {data : Bytes} {x : Success w c l slot}
    (h : run w c o l slot refs data = .ok x) :
    ∃ tag : U8, data = tag :: x.fieldBytes ∧ tag.val = x.opcode ∧
      x.inputs = refs ∧ (refs.map Ref.idx).Nodup ∧
      0 < refs.length ∧ refs.length ≤ maxAccounts := by
  unfold run at h
  obtain ⟨bound, hb, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  obtain ⟨distinct, hd, h⟩ := Basalt.Shell.exists_ok_of_bind_ok h
  have bounds : 0 < refs.length ∧ refs.length ≤ maxAccounts := by
    unfold check at hb
    split at hb
    · assumption
    · simp at hb
  have nodup : (refs.map Ref.idx).Nodup := by
    unfold check at hd
    split at hd
    · assumption
    · simp at hd
  cases data with
  | nil => simp at h
  | cons tag fields =>
    have wire := route_wire h
    exact ⟨tag, by rw [wire.2.2], wire.1.symm, wire.2.1, nodup, bounds⟩

/-- The nonce is read from the retained successful parser call. -/
def Success.wireNonce : Success w c l slot → Option U64
  | .withdraw _ x => some x.nonce
  | .authorize x => some x.nonce
  | .claim _ x => some x.nonce
  | .execute x => some x.request.nonce
  | .init .. | .receipt .. => none

/-- Parses the nonce position appropriate to withdrawal, authorization, claim or execute and returns
no nonce for other opcodes. -/
def parsedWireNonce (opcode : Nat) (fields : Bytes) : Res (Option U64) :=
  match opcode with
  | 1 => do return some (← withdrawFields fields).2.1
  | 2 => do return some (← planFields fields).1
  | 3 => do return some (← planFields fields).2.1
  | 4 => do return some (← readExecute fields).nonce
  | _ => .ok none

theorem Success.nonce_parsed (x : Success w c l slot) :
    parsedWireNonce x.opcode x.fieldBytes = .ok x.wireNonce := by
  cases x with
  | init => rfl
  | withdraw _ x => simp [Success.opcode, Success.fieldBytes, Success.wireNonce,
      parsedWireNonce, x.parsed, Bind.bind, Except.bind, pure, Except.pure]
  | authorize x => simp [Success.opcode, Success.fieldBytes, Success.wireNonce,
      parsedWireNonce, x.parsed, Bind.bind, Except.bind, pure, Except.pure]
  | claim _ x => simp [Success.opcode, Success.fieldBytes, Success.wireNonce,
      parsedWireNonce, x.parsed, Bind.bind, Except.bind, pure, Except.pure]
  | execute x => simp [Success.opcode, Success.fieldBytes, Success.wireNonce,
      parsedWireNonce, x.parsed, Bind.bind, Except.bind, pure, Except.pure]
  | receipt _ x => cases x <;> rfl

/-- The same original raw bytes determine the same nonce across separate returned records,
including different entry ledgers, account lists, slots, and callee resolvers. -/
theorem run_same_nonce {l' : Ledger n} {slot' : U64} {o' : Oracle w c}
    {refs refs' : List (Ref n)} {data : Bytes}
    {x : Success w c l slot} {y : Success w c l' slot'}
    (hx : run w c o l slot refs data = .ok x)
    (hy : run w c o' l' slot' refs' data = .ok y) :
    x.opcode = y.opcode ∧ x.wireNonce = y.wireNonce := by
  obtain ⟨a, ha, hao, _⟩ := run_wire hx
  obtain ⟨b, hb, hbo, _⟩ := run_wire hy
  have parts := List.cons.inj (ha.symm.trans hb)
  have tags : x.opcode = y.opcode := hao.symm.trans ((congrArg UScalar.val parts.1).trans hbo)
  have parsed := x.nonce_parsed
  rw [tags, parts.2] at parsed
  exact ⟨tags, Except.ok.inj (parsed.symm.trans y.nonce_parsed)⟩

/-- Account count refusal precedes all raw-data parsing. -/
theorem run_count_refused (refs : List (Ref n)) (data : Bytes)
    (bad : ¬ (0 < refs.length ∧ refs.length ≤ maxAccounts)) :
    run w c o l slot refs data = .error .argument := by
  simp [run, check, -maxAccounts, bad, Bind.bind, Except.bind]

/-- An admitted execute instruction has at most 64 outer accounts and at most 61 CPI entries. -/
theorem execute_account_bounds {refs : List (Ref n)} {data : Bytes} {v r target s extras fields}
    {x : Executed w c l slot v r target s extras fields}
    (accepted : run w c o l slot refs data = .ok (.execute x)) :
    refs.length ≤ 64 ∧ x.request.count.val ≤ 61 := by
  refine ⟨?_, x.request.bounded⟩
  by_contra tooMany
  have refused := run_count_refused (w := w) (c := c) (o := o) (l := l) (slot := slot)
    refs data (fun bounds => tooMany bounds.2)
  rw [accepted] at refused
  cases refused

/-- Repeated positions are refused before tag dispatch. -/
theorem run_repeated_refused (refs : List (Ref n)) (data : Bytes)
    (bad : ¬ (refs.map Ref.idx).Nodup) :
    run w c o l slot refs data = .error .argument := by
  by_cases bound : 0 < refs.length ∧ refs.length ≤ maxAccounts
  · simp [run, check, -maxAccounts, bound, bad, Bind.bind, Except.bind]
  · exact run_count_refused refs data bound

/-- A repeated actual address is a repeated position by the world's injective address map. -/
theorem run_repeated_address_refused (a b : Ref n) (rest : List (Ref n)) (data : Bytes)
    (same : w.addr a.idx = w.addr b.idx) :
    run w c o l slot (a :: b :: rest) data = .error .argument := by
  apply run_repeated_refused
  have idx := w.distinct same
  simp [idx]

/-- Unknown tags are declined after envelope validation. -/
theorem run_unknown_refused (refs : List (Ref n)) (tag : U8) (fields : Bytes)
    (bound : 0 < refs.length ∧ refs.length ≤ maxAccounts)
    (distinct : (refs.map Ref.idx).Nodup) (unknown : 7 < tag.val) :
    run w c o l slot refs (tag :: fields) = .error .instruction := by
  have routeUnknown : ∀ (k : Nat), 7 < k →
      route w c o l slot k fields refs distinct bound.2 = .error .instruction := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
    | _ + 8 => rfl
  simpa [run, check, -maxAccounts, bound, distinct, Bind.bind, Except.bind] using routeUnknown tag.val unknown

/-- The nonempty envelope identifies the returned handler and its exact original arguments. -/
theorem run_envelope {refs : List (Ref n)} {tag : U8} {fields : Bytes}
    {x : Success w c l slot}
    (h : run w c o l slot refs (tag :: fields) = .ok x) :
    x.opcode = tag.val ∧ x.inputs = refs ∧ x.fieldBytes = fields := by
  obtain ⟨a, ha, hao, hrefs, _⟩ := run_wire h
  have parts := List.cons.inj ha
  exact ⟨hao.symm.trans (congrArg UScalar.val parts.1.symm), hrefs, parts.2.symm⟩

/-- For a success with an active wallet index, the first reference in the certificate’s inputs has
that index. -/
theorem Success.active_role (x : Success w c l slot) (i : Fin n)
    (h : x.active = some i) :
    ∃ a rest, x.inputs = a :: rest ∧ a.idx = i := by
  cases x with
  | init => simp [Success.active] at h
  | receipt => simp [Success.active] at h
  | withdraw =>
    simp only [Success.inputs]
    split <;> exact ⟨_, _, rfl, Option.some.inj h⟩
  | authorize => exact ⟨_, _, rfl, Option.some.inj h⟩
  | claim => exact ⟨_, _, rfl, Option.some.inj h⟩
  | execute => exact ⟨_, _, rfl, Option.some.inj h⟩

theorem run_active_role {refs : List (Ref n)} {data : Bytes}
    {x : Success w c l slot} {i : Fin n}
    (h : run w c o l slot refs data = .ok x) (active : x.active = some i) :
    ∃ a rest, refs = a :: rest ∧ a.idx = i := by
  obtain ⟨_, _, _, hr, _⟩ := run_wire h
  rw [← hr]
  exact x.active_role i active

/-- Initialization and authorization use three roles, withdrawal three or four, execution
at least four, and the remaining opcodes two. -/
def wireCount (opcode count : Nat) : Prop :=
  match opcode with
  | 0 | 2 => count = 3
  | 1 => count = 3 ∨ count = 4
  | 4 => 4 ≤ count
  | _ => count = 2

/-- Each recognized tag enforces its own account-list shape. -/
theorem route_count_refused {opcode : Nat} {refs : List (Ref n)}
    {distinct : (refs.map Ref.idx).Nodup} {bound : refs.length ≤ maxAccounts}
    (recognized : opcode ≤ 7) (bad : ¬ wireCount opcode refs.length) :
    route w c o l slot opcode fields refs distinct bound = .error .argument := by
  have tags : opcode = 0 ∨ opcode = 1 ∨ opcode = 2 ∨ opcode = 3 ∨
      opcode = 4 ∨ opcode = 5 ∨ opcode = 6 ∨ opcode = 7 := by omega
  rcases tags with h | h | h | h | h | h | h | h <;> subst opcode <;>
    rcases refs with _ | ⟨a, _ | ⟨b, _ | ⟨g, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
    simp_all [wireCount, route]

/-- Recognized-tag arity refusal holds for raw input as well. -/
theorem run_arity_refused (refs : List (Ref n)) (tag : U8) (fields : Bytes)
    (recognized : tag.val ≤ 7) (bad : ¬ wireCount tag.val refs.length) :
    run w c o l slot refs (tag :: fields) = .error .argument := by
  by_cases bound : 0 < refs.length ∧ refs.length ≤ maxAccounts
  · by_cases distinct : (refs.map Ref.idx).Nodup
    · simpa [run, check, -maxAccounts, bound, distinct, Bind.bind, Except.bind] using
        (route_count_refused (w := w) (c := c) (o := o) (l := l) (slot := slot)
          (fields := fields) (distinct := distinct) (bound := bound.2) recognized bad)
    · exact run_repeated_refused refs _ distinct
  · exact run_count_refused refs _ bound

/-- Even an allocated plan must have a nonempty commitment before claim can proceed. -/
theorem claim_empty_plan_refused (vault : Vault) (payment : Payment)
    (next link : Addr) (slot : U64) (empty : vault.head = Basalt.zeroHead) :
    basalt_core.claim vault payment next slot link = .ok (.Err Refusal.Plan) := by
  cases extended : vault.extended <;>
    simp [basalt_core.claim, extended, empty, Basalt.wallet_array_eq, Basalt.zeroHead]

/-- A nonempty one-byte plan envelope is refused before loading any account state. -/
theorem run_short_plan_refused (v t s : Ref n)
    (distinct : ([v,t,s].map Ref.idx).Nodup) :
    run w c o l slot [v,t,s] [2#u8, 0#u8] = .error .instruction := by
  simp only [run, check, dite_eq_left distinct]
  simp [route, walletAuthorize, observe, planFields, word, chunk,
    fixed, Bind.bind, Except.bind]

/-- The nonce parser equation is obtained from the successful original raw envelope. -/
theorem run_parsed_nonce {refs : List (Ref n)} {tag : U8} {fields : Bytes}
    {x : Success w c l slot}
    (h : run w c o l slot refs (tag :: fields) = .ok x) :
    parsedWireNonce tag.val fields = .ok x.wireNonce := by
  obtain ⟨ht, _, hf⟩ := run_envelope h
  rw [← ht, ← hf]
  exact x.nonce_parsed

end Basalt.Shell
