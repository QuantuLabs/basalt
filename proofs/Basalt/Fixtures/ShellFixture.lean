/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellBase
import Basalt.EncodingLayout

/-! # Nominal receipt and account fixtures

Defines six distinct account roles, fixed test signature fragments and cryptography for a
receipt-backed withdrawal. Checks receipt stages, soundness and layout within that interface and
refusal of wrong keys, bindings and signing scopes.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Fixture

/-- Constructs a 32-byte fixture address by repeating the supplied natural number reduced modulo
256. -/
def address (n : Nat) : Addr := Array.repeat 32#usize ⟨BitVec.ofNat 8 n⟩
/-- Uses 32 repetitions of byte 7 as the nominal fixture's signing key. -/
def key : Addr := address 7
/-- Uses 32 repetitions of byte 6 as the nominal fixture's enrollment domain. -/
def domain : Addr := address 6
/-- Uses 32 repetitions of byte 8 as the nominal fixture's program address. -/
def program : Addr := address 8
/-- Uses 32 repetitions of byte 10 as the nominal request's test digest. -/
def digest : Addr := address 10
/-- Uses 32 repetitions of byte 11 as the nominal receipt's context-message binding. -/
def bound : Addr := address 11
/-- Supplies the sixteen byte-48 values used to derive the sponsored receipt address. -/
def seed : Bytes := List.replicate 16 48#u8
/-- Supplies 2928 byte-1 values as the test signature head consumed by receipt begin. -/
def head : Bytes := List.replicate 2928 1#u8
/-- Supplies 3520 byte-2 values as the five-layer fragment advancing the test receipt from stage 1
to stage 6. -/
def fiveLayers : Bytes := List.replicate 3520 2#u8
/-- Supplies 1408 byte-3 values as the two-layer fragment advancing the test receipt from stage 6 to
stage 8. -/
def twoLayers : Bytes := List.replicate 1408 3#u8
/-- Concatenates the test signature head and the five-layer and two-layer fragments. -/
def signature : Bytes := head ++ fiveLayers ++ twoLayers

/-- Constructs a 93-byte test receipt containing the supplied stage, fixed key and binding, and 28
zero trailing bytes. -/
def receipt (stage : U8) : Slice U8 :=
  Slice.from ([stage] ++ key.val ++ bound.val ++ List.replicate 28 0#u8) (by scalar_tac)
/-- Provides the stage-1 receipt returned by the nominal test begin operation. -/
def started : Slice U8 := receipt 1#u8
/-- Provides the stage-6 receipt returned after the nominal five-layer fragment. -/
def intermediate : Slice U8 := receipt 6#u8
/-- Provides the stage-8 receipt accepted by the nominal test verifier. -/
def verified : Slice U8 := receipt 8#u8

/-- Assigns fixed test digests to the sponsored-address preimage, nominal request and wallet binding
frame, with a separate fallback digest. -/
def hash (request bs : Bytes) : Addr :=
  if bs = (address 1).val ++ seed ++ program.val then address 4
  else if bs = request then digest
  else if bs = frame WALLET_CONTEXT.val digest.val then bound
  else address 12

/-- Defines fixture-only cryptography admitting the fixed signature and its begin, five-layer and
two-layer receipt sequence for the chosen request. -/
def crypto (request : Bytes) : Crypto where
  sha256 := hash request
  binding := fun ctx msg =>
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some (hash request (frame ctx msg)) else none
  slhVerify := fun k ctx msg sig =>
    decide (k = key ∧ ctx = WALLET_CONTEXT.val ∧ msg = digest.val ∧ sig = signature)
  start := fun old k ctx msg h =>
    if old.length = 93 ∧ k = key ∧ ctx = WALLET_CONTEXT.val ∧ msg = digest.val ∧ h = head then
      .ok started else .error .signature
  step := fun old layers =>
    if old = started ∧ layers = fiveLayers then .ok intermediate
    else if old = intermediate ∧ layers = twoLayers then .ok verified
    else .error .account
  proves := fun s k b => decide (s = verified ∧ k = key ∧ b = bound)
  start_input_length := by
    intro old k ctx msg h out success
    split at success
    · rename_i valid
      exact valid.1
    · cases success
  step_input_length := by
    intro old layers out success
    split at success
    · rename_i valid
      rw [valid.1]
      simp [receipt, started, Slice.length, key, address]
    · split at success
      · rename_i valid
        rw [valid.1]
        simp [receipt, intermediate, Slice.length, key, address]
      · cases success

theorem payload_lengths : head.length = 2928 ∧ fiveLayers.length = 3520 ∧
    twoLayers.length = 1408 ∧ signature.length = 7856 := by
  simp only [signature, head, fiveLayers, twoLayers, List.length_append, List.length_replicate]
  decide

theorem receipt_length (s : U8) : (receipt s).length = 93 := by
  simp [receipt, key, address, Slice.length]

private theorem blank_ne_started : blank ≠ started := by decide
private theorem blank_ne_intermediate : blank ≠ intermediate := by decide
private theorem blank_ne_verified : blank ≠ verified := by decide

theorem layout (request : Bytes) : ReceiptLayout (crypto request) where
  proves_length := by
    intro s k b h
    simp only [crypto, decide_eq_true_eq] at h
    rw [h.1]
    exact receipt_length _
  proves_binding := by
    intro s k a b ha hb
    simp only [crypto, decide_eq_true_eq] at ha hb
    exact ha.2.2.trans hb.2.2.symm
  blank_proves := by
    intro k b
    simp [crypto, blank_ne_verified]
  blank_step := by
    intro layers out
    simp [crypto, blank_ne_started, blank_ne_intermediate]
  start_length := by
    intro old k ctx msg h out success
    simp only [crypto] at success
    split at success
    · cases success; exact receipt_length _
    · cases success
  step_length := by
    intro old layers out success
    simp only [crypto] at success
    split at success
    · cases success; exact receipt_length _
    · split at success
      · cases success; exact receipt_length _
      · cases success
  binding_bytes := by intros; rfl

theorem wallet_binding (request : Bytes)
    (different : frame WALLET_CONTEXT.val digest.val ≠ (address 1).val ++ seed ++ program.val)
    (separate : frame WALLET_CONTEXT.val digest.val ≠ request) :
    (crypto request).binding WALLET_CONTEXT.val digest.val = some bound := by
  change (if WALLET_CONTEXT.val.length ≤ 255 ∧ digest.val.length ≤ 256 then
    some (hash request (frame WALLET_CONTEXT.val digest.val)) else none) = some bound
  have limits : WALLET_CONTEXT.val.length ≤ 255 ∧ digest.val.length ≤ 256 := by
    norm_num [WALLET_CONTEXT, digest, address, Array.repeat]
  rw [ite_eq_left limits]
  unfold hash
  rw [ite_eq_right different, ite_eq_right separate, ite_eq_left rfl]

theorem sound (request : Bytes)
    (binding : (crypto request).binding WALLET_CONTEXT.val digest.val = some bound) :
    ReceiptSound (crypto request) := by
  intro s k b _ valid
  simp only [crypto, decide_eq_true_eq] at valid
  refine ⟨WALLET_CONTEXT.val, digest.val, signature, ?_, ?_⟩
  · simpa only [valid.2.2] using binding
  · simp [crypto, valid.2.1]

theorem inhabited_request (request : Bytes) :
    (crypto request).slhVerify key WALLET_CONTEXT.val digest.val signature = true := by
  simp [crypto]

/-- For every request parameter, the test crypto slhVerify predicate returns false for the fixed
key/digest/signature when context is empty. -/
theorem context_refused (request : Bytes) :
    (crypto request).slhVerify key [] digest.val signature = false := by
  simp [crypto, WALLET_CONTEXT, digest, address, Array.repeat]

theorem message_refused (request : Bytes) :
    (crypto request).slhVerify key WALLET_CONTEXT.val [] signature = false := by
  simp [crypto, WALLET_CONTEXT, digest, address, Array.repeat]

/-- The synthetic crypto starts on the blank 93-byte receipt, then advances the actual five-layer and two-layer fragments to the verified state. -/
theorem stages (request : Bytes) :
    (crypto request).start blank key WALLET_CONTEXT.val digest.val head = .ok started ∧
    (crypto request).step started fiveLayers = .ok intermediate ∧
    (crypto request).step intermediate twoLayers = .ok verified := by
  constructor
  · simp [crypto, blank, Slice.length]
  constructor
  · simp [crypto]
  · have ne : intermediate ≠ started := by decide
    simp [crypto, ne]

/-- Assigns distinct fixture addresses to the payer, vault, System program, recipient, receipt and
invocation target. -/
def addresses (i : Fin 6) : Addr :=
  match i.val with
  | 0 => address 1
  | 1 => address 2
  | 2 => systemId
  | 3 => address 3
  | 4 => address 4
  | _ => address 5

theorem addresses_distinct : Function.Injective addresses := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have hx := congrArg (fun a : Addr => a.val.head?) h
    norm_num [addresses, address, systemId, Basalt.zeroHead, Array.repeat] at hx
  all_goals exact absurd hx (by decide)

/-- Provides the nominal six-account world with test cryptography, a unique admitted vault seed
tuple and constant rent of 10 lamports. -/
def world (request : Bytes) : World 6 where
  addr := addresses
  distinct := addresses_distinct
  program := program
  program_distinct := by decide
  crypto := crypto request
  findPda := fun p d k => if p = program ∧ d = domain ∧ k = key then
    some (address 2, 255#u8) else none
  derivePda := fun p d k b => if p = program ∧ d = domain ∧ k = key ∧ b = 255#u8 then
    some (address 2) else none
  rentRate := some 0#u64
  minimum := fun _ => some 10#u64

/-- In the fixture world the returned bump derives the requested address and is the greatest
successful bump for that program, domain and key. -/
theorem canonical (request : Bytes) : Canonical (world request) := by
  intro p d k a b h
  simp only [world] at h ⊢
  split at h
  · cases h
    constructor
    · simp_all
    · intro other _ _
      exact Nat.le_of_lt_succ (show other.val < 256 from other.hmax)
  · cases h

/-- Provides an empty bounded byte slice for fixture accounts without data. -/
def empty : Slice U8 := Slice.from [] (by scalar_tac)
/-- Starts the six-account journey with payer balance 997, vault balance 100, recipient balance 40
and a funded blank receipt. -/
def initial : Ledger 6 := fun i =>
  match i.val with
  | 0 => ⟨systemId, 997#u64, empty, false⟩
  | 1 => ⟨systemId, 100#u64, empty, false⟩
  | 2 => ⟨systemId, 0#u64, empty, true⟩
  | 3 => ⟨systemId, 40#u64, empty, false⟩
  | 4 => ⟨program, 10#u64, blank, false⟩
  | _ => ⟨systemId, 0#u64, empty, true⟩

/-- The allocated receipt in the example already covers its modeled rent minimum. -/
theorem receipt_funded (request : Bytes) :
    (world request).rent (initial 4).data.length = (initial 4).lamports := by
  change (10#u64 : U64) = 10#u64
  rfl

theorem initial_integrity (request : Bytes) : Integrity (crypto request) program initial := by
  intro i _ hs
  fin_cases i <;> simp_all [initial, empty, Slice.length]

/-- Combines the fixed domain, program, vault address and key into the nominal signing scope. -/
def scope : Scope := ⟨domain, program, address 2, key⟩
/-- Encodes the signed three-lamport withdrawal to the fixture recipient using nonce zero and expiry
90. -/
def withdrawBytes : Bytes :=
  WITHDRAW_TAG.val ++ Basalt.scopeBytes scope ++ (address 1).val ++ (address 3).val ++
    Basalt.leBytes 3#u64 ++ Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64

/-- Canonical withdrawal encoding succeeds for the concrete scope, sponsor and recipient and equals the fixture request bytes. -/
theorem withdraw_message_result : ∃ out,
    withdraw_message scope (address 1) (address 3) 3#u64 0#u64 90#u64 = .ok out ∧
    out.val = withdrawBytes := by
  obtain ⟨out, ho⟩ := Basalt.withdraw_message_total scope (address 1) (address 3) 3#u64 0#u64 90#u64
  have hb := Basalt.withdraw_message_bytes scope (address 1) (address 3) 3#u64 0#u64 90#u64
  simp only [ho, WP.spec_ok] at hb
  exact ⟨out, ho, hb⟩

/-- The nominal sponsor-bound withdrawal message is exactly 233 bytes. -/
theorem nominal_request_length : withdrawBytes.length = 233 := by
  obtain ⟨out, _, bytes⟩ := withdraw_message_result
  rw [← bytes]
  exact out.property

theorem nominal_binding :
    (crypto withdrawBytes).binding WALLET_CONTEXT.val digest.val = some bound := by
  apply wallet_binding
  · intro h
    have hl := congrArg List.length h
    have : (frame WALLET_CONTEXT.val digest.val).length = 49 := by
      norm_num [frame, WALLET_CONTEXT, digest, address, Array.repeat]
    have : ((address 1).val ++ seed ++ program.val).length = 80 := by decide
    omega
  · intro h
    have hl := congrArg List.length h
    have : (frame WALLET_CONTEXT.val digest.val).length = 49 := by
      norm_num [frame, WALLET_CONTEXT, digest, address, Array.repeat]
    have := nominal_request_length
    omega

theorem nominal_sound : ReceiptSound (crypto withdrawBytes) := sound _ nominal_binding

theorem nominal_hash : (crypto withdrawBytes).sha256 withdrawBytes = digest := by
  have different : withdrawBytes ≠ (address 1).val ++ seed ++ program.val := by
    intro h
    have hl := congrArg List.length h
    have : ((address 1).val ++ seed ++ program.val).length = 80 := by decide
    have := nominal_request_length
    omega
  change hash withdrawBytes withdrawBytes = digest
  unfold hash
  rw [ite_eq_right different]
  simp only [↓reduceIte]

theorem verified_reachable : ReceiptReach (crypto withdrawBytes) verified := by
  have st := stages withdrawBytes
  exact .step (.step (.start st.1) st.2.1) st.2.2

theorem nominal_signature :
    signed (world withdrawBytes) {initial 4 with data := verified} key withdrawBytes = .ok true := by
  change (do
    let b ← fromOption ((crypto withdrawBytes).binding WALLET_CONTEXT.val
      ((crypto withdrawBytes).sha256 withdrawBytes).val) .argument
    return (crypto withdrawBytes).proves verified key b) = .ok true
  rw [nominal_hash, nominal_binding]
  simp [fromOption, crypto, Bind.bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 8192 in
theorem wrong_key_refused :
    (crypto withdrawBytes).proves verified (address 9) bound = false := by decide

set_option maxRecDepth 8192 in
theorem wrong_binding_refused :
    (crypto withdrawBytes).proves verified key (address 9) = false := by decide

/-- Encodes the same fixture withdrawal with domain byte 9 in place of its original signing domain.
-/
def otherScopeBytes : Bytes :=
  WITHDRAW_TAG.val ++ Basalt.scopeBytes {scope with domain := address 9} ++ (address 1).val ++ (address 3).val ++
    Basalt.leBytes 3#u64 ++ Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64

theorem other_scope_different : otherScopeBytes ≠ withdrawBytes := by
  unfold otherScopeBytes withdrawBytes WITHDRAW_TAG Basalt.scopeBytes scope domain
  decide

/-- Changing the fixture signing domain preserves the sponsor-bound withdrawal message length of 233 bytes. -/
theorem other_scope_length : otherScopeBytes.length = 233 := by
  obtain ⟨out, ho⟩ := Basalt.withdraw_message_total {scope with domain := address 9} (address 1)
    (address 3) 3#u64 0#u64 90#u64
  have hb := Basalt.withdraw_message_bytes {scope with domain := address 9} (address 1)
    (address 3) 3#u64 0#u64 90#u64
  simp only [ho, WP.spec_ok] at hb
  change out.val = otherScopeBytes at hb
  rw [← hb]
  exact out.property

theorem other_scope_hash : (crypto withdrawBytes).sha256 otherScopeBytes = address 12 := by
  have h80 : ((address 1).val ++ seed ++ program.val).length = 80 := by decide
  have h49 : (frame WALLET_CONTEXT.val digest.val).length = 49 := by
    norm_num [frame, WALLET_CONTEXT, digest, address, Array.repeat]
  have h1 : otherScopeBytes ≠ (address 1).val ++ seed ++ program.val := by
    intro h; have := congrArg List.length h; have := other_scope_length; omega
  have h2 : otherScopeBytes ≠ frame WALLET_CONTEXT.val digest.val := by
    intro h; have := congrArg List.length h; have := other_scope_length; omega
  change hash withdrawBytes otherScopeBytes = address 12
  unfold hash
  rw [ite_eq_right h1, ite_eq_right other_scope_different, ite_eq_right h2]

/-- Unconditionally the nominal verified receipt returns signed false for the fixed withdrawal bytes
whose domain is changed to address 9. -/
theorem cross_scope_refused :
    signed (world withdrawBytes) {initial 4 with data := verified} key otherScopeBytes = .ok false := by
  have h80 : ((address 1).val ++ seed ++ program.val).length = 80 := by decide
  have h49 : (frame WALLET_CONTEXT.val (address 12).val).length = 49 := by
    norm_num [frame, WALLET_CONTEXT, address, Array.repeat]
  have h1 : frame WALLET_CONTEXT.val (address 12).val ≠
      (address 1).val ++ seed ++ program.val := by
    intro h; have := congrArg List.length h; omega
  have h2 : frame WALLET_CONTEXT.val (address 12).val ≠ withdrawBytes := by
    intro h; have := congrArg List.length h; have := nominal_request_length; omega
  have h3 : frame WALLET_CONTEXT.val (address 12).val ≠ frame WALLET_CONTEXT.val digest.val := by
    unfold frame WALLET_CONTEXT digest address Array.repeat
    decide
  change (do
    let b ← fromOption ((crypto withdrawBytes).binding WALLET_CONTEXT.val
      ((crypto withdrawBytes).sha256 otherScopeBytes).val) .argument
    return (crypto withdrawBytes).proves verified key b) = .ok false
  rw [other_scope_hash]
  have limits : WALLET_CONTEXT.val.length ≤ 255 ∧ (address 12).val.length ≤ 256 := by
    norm_num [WALLET_CONTEXT, address, Array.repeat]
  simp only [crypto, ite_eq_left limits]
  unfold hash
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  simp only [fromOption, Option.elim, Bind.bind, Except.bind, pure, Except.pure]
  decide

end Basalt.Shell.Fixture
