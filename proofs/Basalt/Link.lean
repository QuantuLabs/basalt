/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellVerification
import Slh.Correctness

/-! # Extracted receipt verification for wallet authorization

Instantiates the wallet cryptographic interface from extracted receipt operations under a
supplied hash interpretation and proves its soundness and layout contracts. Linked account
authorization retains account-model reachability and runtime premises, while identifying the
hash with SHA-256 requires its separate interpretation.
-/

open Aeneas Aeneas.Std
open Data.Coinductive

namespace Basalt.Link
open Shell

@[simp] theorem resultCases_ok {α β : Type} (x : α) (f : α → β)
    (v : ∀ i, (RustEffect.Output i → Result α) → β) (d : β) :
    (Result.ok x).cases (motive := fun _ => β) f v d = f x := by cbv

@[simp] theorem resultCases_vis {α β : Type} (i) (k : RustEffect.Output i → Result α)
    (f : α → β) (v d : β) :
    (Result.vis i k).cases (motive := fun _ => β) f (fun _ _ => v) d = v := by cbv

@[simp] theorem resultCases_div {α β : Type} (f : α → β)
    (v : ∀ i, (RustEffect.Output i → Result α) → β) (d : β) :
    (Result.div : Result α).cases (motive := fun _ => β) f v d = d := by cbv

/-- Lists enter the extracted interface only when representable as a slice. -/
def toSlice (xs : Bytes) : Res (Slice U8) :=
  if h : xs.length ≤ Usize.max then .ok (Slice.from xs h) else .error .instruction

@[simp] theorem toSlice_val (s : Slice U8) : toSlice s.val = .ok s := by
  simp [toSlice, s.length_ineq]

/-- Preserve the three receipt faults and the extracted execution result. -/
def receiptResult (r : Aeneas.Std.Result (core.result.Result Unit basalt_slh.receipt.Fault × Slice U8)) :
    Res (Slice U8) :=
  r.cases (motive := fun _ => Res (Slice U8)) (fun v => match v.1 with
    | .Ok () => .ok v.2
    | .Err .State => .error .account
    | .Err .Input => .error .instruction
    | .Err .Signature => .error .signature)
    (fun _ _ => .error .runtime) (.error .runtime)

theorem receiptResult_ok {r} {out} (h : receiptResult r = .ok out) :
    r = .ok (.Ok (), out) := by
  cases r with
  | ret v =>
    rcases v with ⟨v, s⟩
    cases v with
    | Ok u => cases u; simpa [receiptResult] using h
    | Err e => cases e <;> simp [receiptResult] at h
  | vis e k => simp [receiptResult] at h
  | div => simp [receiptResult] at h

variable [hm : Slh.HashModel]

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- Adapts the supplied hash interpretation to the wallet address representation. -/
def sha256 (xs : Bytes) : Addr :=
  Array.from ((hm.sha256 (Slh.bytes xs)).toList.map fun b => (⟨b.toBitVec⟩ : U8)) (by simp)

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- Adapts wallet list inputs to bounded slices and forwards them to extracted receipt start. -/
def start (old : Slice U8) (key : Addr) (ctx msg head : Bytes) : Res (Slice U8) := do
  let ctx ← toSlice ctx
  let msg ← toSlice msg
  let head ← toSlice head
  receiptResult (basalt_slh.receipt.start old key ctx msg head)

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- Adapts layer bytes and forwards the state to extracted receipt step. -/
def step (old : Slice U8) (layers : Bytes) : Res (Slice U8) := do
  let layers ← toSlice layers
  receiptResult (basalt_slh.receipt.step old layers)

/-- Reads the extracted receipt predicate as a wallet Boolean. -/
def proves (s : Slice U8) (k b : Addr) : Bool :=
  (basalt_slh.receipt.proves s k b).cases (motive := fun _ => Bool) id (fun _ _ => false) false

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- Adapts bounded context and message bytes to extracted receipt binding. -/
def binding (ctx msg : Bytes) : Option Addr :=
  match toSlice ctx, toSlice msg with
  | .ok c, .ok m => (basalt_slh.receipt.binding c m).cases (motive := fun _ => Option Addr) id (fun _ _ => none) none
  | _, _ => none

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
theorem start_ok {old key ctx msg head out} (h : start old key ctx msg head = .ok out) :
    ∃ c m hd, basalt_slh.receipt.start old key c m hd = .ok (.Ok (), out) := by
  unfold start at h
  cases hc : toSlice ctx <;> simp only [hc, Bind.bind, Except.bind] at h
  case error e => contradiction
  case ok c =>
    cases hm : toSlice msg <;> simp only [hm] at h
    case error e => contradiction
    case ok m =>
      cases hh : toSlice head <;> simp only [hh] at h
      case error e => contradiction
      case ok hd => exact ⟨c, m, hd, receiptResult_ok h⟩

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
theorem step_ok {old layers out} (h : step old layers = .ok out) :
    ∃ ls, basalt_slh.receipt.step old ls = .ok (.Ok (), out) := by
  unfold step at h
  cases hl : toSlice layers <;> simp only [hl, Bind.bind, Except.bind] at h
  case error e => contradiction
  case ok ls => exact ⟨ls, receiptResult_ok h⟩

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- Builds the wallet crypto interface from the extracted receipt calls and the supplied hash
interpretation. -/
def linkedCrypto : Crypto where
  sha256 := sha256
  start := start
  step := step
  start_input_length := by
    intro old k ctx msg head out h
    obtain ⟨c, m, hd, hs⟩ := start_ok h
    by_contra size
    rw [Slh.Receipt.start_wrong_length old k c m hd size] at hs
    cases Result.ok_injective hs
  step_input_length := by
    intro old layers out h
    obtain ⟨ls, hs⟩ := step_ok h
    by_contra size
    rw [Slh.Receipt.step_wrong_length old ls size] at hs
    cases Result.ok_injective hs
  proves := proves
  binding := binding
  slhVerify k c m s := Slh.Spec.slhVerify hm.sha256
    (Slh.bytes k.val) (Slh.bytes c) (Slh.bytes m) (Slh.bytes s)

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
theorem reach {s} (h : ReceiptReach linkedCrypto s) : Slh.Receipt.Reachable s := by
  induction h with
  | start h =>
    obtain ⟨c, m, hd, hh⟩ := start_ok h
    exact .start _ _ c m hd _ hh
  | step _ h ih =>
    obtain ⟨ls, hh⟩ := step_ok h
    exact .step _ ls _ ih hh

omit hm in
theorem proves_ok {s k b} (h : proves s k b = true) :
    basalt_slh.receipt.proves s k b = .ok true := by
  rw [Slh.Receipt.proves_result] at *
  simpa [proves, Slh.Receipt.proves_result] using h

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- For any supplied Slh.HashModel, every linkedCrypto receipt reachable through successful linked
start/step and accepted by linked proves under key/binding has some context, message and signature
with that binding and successful Slh.Spec.slhVerify under that key/hash. -/
theorem linked_receipt_sound : ReceiptSound linkedCrypto := by
  intro s k b hr hp
  obtain ⟨ctx, msg, head, groups, sig, initial, started, hb, _, _, _, hv⟩ :=
    Slh.Correctness.receipt_sound (reach hr) (proves_ok (show proves s k b = true from hp))
  exact ⟨ctx.val, msg.val, sig.val, by simp [linkedCrypto, binding, hb], hv⟩

omit hm in
theorem proves_fields {s k b} (h : proves s k b = true) :
    s.length = 93 ∧ s.val[0]! = 8#u8 ∧
      s.val.slice 1 33 = k.val ∧ s.val.slice 33 65 = b.val := by
  have hh := proves_ok h
  rw [Slh.Receipt.proves_result] at hh
  simpa using Result.ok_injective hh

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
theorem binding_slices (c m : Slice U8) : binding c.val m.val =
    if c.length ≤ 255 ∧ m.length ≤ 256 then some (sha256 (frame c.val m.val)) else none := by
  by_cases hv : c.length ≤ 255 ∧ m.length ≤ 256
  · obtain ⟨b, hb, hh⟩ := Slh.Binding.valid_result c m hv.1 hv.2
    have he : b = sha256 (frame c.val m.val) := by
      apply Std.Array.ext
      apply Slh.Binding.bytes_injective
      rw [hh]
      have hf : Slh.Binding.frame c m = frame c.val m.val := by
        have he : UScalar.cast .U8 c.len = (⟨BitVec.ofNat 8 c.length⟩ : U8) := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U8 c.len (by scalar_tac)]
          simp only [UScalar.val]
          change c.length = c.length % 256
          omega
        simp only [Slh.Binding.frame, frame, he, Slice.length]
      rw [hf]
      simpa only [sha256, Array.from_val] using
        (Slh.Framing.bytes_roundtrip (hm.sha256 (Slh.bytes (frame c.val m.val))).toList).symm
    simp [binding, hb, hv, he]
  · have hi : 255 < c.length ∨ 256 < m.length := by omega
    simp [binding, Slh.Binding.invalid_length c m hi, hv]

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
theorem binding_bytes (ctx msg : Bytes) : binding ctx msg =
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some (sha256 (frame ctx msg)) else none := by
  by_cases hc : ctx.length ≤ Usize.max
  · by_cases hm : msg.length ≤ Usize.max
    · simpa only [Slice.from_val, Slice.length] using
        binding_slices (Slice.from ctx hc) (Slice.from msg hm)
    · have hnot : ¬ (ctx.length ≤ 255 ∧ msg.length ≤ 256) := by
        have hmmax : 256 ≤ Usize.max := by scalar_tac
        omega
      simp [binding, toSlice, hm, hnot]
  · have hnot : ¬ (ctx.length ≤ 255 ∧ msg.length ≤ 256) := by
      have hcmax : 255 ≤ Usize.max := by scalar_tac
      omega
    simp [binding, toSlice, hc, hnot]

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- For every hash interpretation, linked receipt calls satisfy all seven layout obligations,
including the 93-byte bounds, unique binding, blank-state refusals and bounded message framing. -/
theorem linked_receipt_layout : ReceiptLayout linkedCrypto where
  proves_length := by
    intro s k b h
    exact (proves_fields (show proves s k b = true from h)).1
  proves_binding := by
    intro s k a b ha hb
    apply Std.Array.ext
    exact (proves_fields (show proves s k a = true from ha)).2.2.2.symm.trans
      (proves_fields (show proves s k b = true from hb)).2.2.2
  blank_proves := by
    intro k b
    simp [linkedCrypto, proves, Slh.Receipt.blank_never_proves blank k b rfl]
  blank_step := by
    intro layers out h
    obtain ⟨ls, hh⟩ := step_ok h
    have hz : basalt_slh.receipt.step blank ls = .ok (.Err .State, blank) := by
      simp [basalt_slh.receipt.step, basalt_slh.receipt.RECEIPT_LEN, blank,
        Slice.index_usize, Slice.getElem?_Usize_eq]
    rw [hz] at hh
    have he := congrArg Prod.fst (Result.ok_injective hh)
    cases he
  start_length := by
    intro old k ctx msg head out h
    obtain ⟨c, m, hd, hh⟩ := start_ok h
    have hs := Slh.Public.start_total old k c m hd
    rw [hh] at hs
    exact ((Aeneas.Std.WP.spec_ok _).mp hs).1
  step_length := by
    intro old layers out h
    obtain ⟨ls, hh⟩ := step_ok h
    have hs := Slh.Public.step_total old ls
    rw [hh] at hs
    exact ((Aeneas.Std.WP.spec_ok _).mp hs).1
  binding_bytes := binding_bytes

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- Use the linked verifier in an otherwise unchanged shell world. -/
def linkedWorld (w : World n) : World n := {w with crypto := linkedCrypto}

-- The caller supplies the hash interpretation as a local verifier instance.
set_option linter.concreteInstances false in
/-- In a reachable linked world, a successful non-initialization instruction that changes a vault's
data, debits it or lends its signer identifies its opcode, fields, active vault and authority
whenever the vault was Basalt-owned and decodable before the instruction. -/
theorem linked_account_authorization {w : World n} {c : Callee n}
    {o : Oracle (linkedWorld w) c} {l : Ledger n} {slot : U64}
    {refs : List (Ref n)} (history : Reachable (linkedWorld w) c l)
    {tag : U8} {fields : Bytes} {x : Success (linkedWorld w) c l slot}
    (raw : run (linkedWorld w) c o l slot refs (tag :: fields) = .ok x)
    (walletOrReceipt : tag.val ≠ 0) (i : Fin n) (vault : OwnedVault (linkedWorld w) l i)
    (effect : (x.ledger i).data ≠ (l i).data ∨
      (x.ledger i).lamports.val < (l i).lamports.val ∨ x.lends i) :
    x.opcode = tag.val ∧ x.fieldBytes = fields ∧ x.active = some i ∧ x.authority :=
  reachable_instruction_authorization history linked_receipt_layout linked_receipt_sound
    raw walletOrReceipt i vault effect

omit hm in
/-- The two fixed lengths read by the wallet agree with the extracted verifier interface. -/
theorem linked_layout_lengths :
    basalt_slh.HEAD_LEN = 2928#usize ∧ basalt_slh.receipt.RECEIPT_LEN = 93#usize := by
  unfold basalt_slh.HEAD_LEN basalt_slh.receipt.RECEIPT_LEN
  exact ⟨rfl, rfl⟩

omit hm in
/-- The verifier project's SHA-256 implementation instantiates the common hash parameter. -/
theorem fips_sha256_receipt_sound : ReceiptSound (@linkedCrypto ⟨Slh.Sha256.hash⟩) :=
  @linked_receipt_sound ⟨Slh.Sha256.hash⟩

end Basalt.Link
