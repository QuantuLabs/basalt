/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellBase
import Basalt.EncodingInjectivity
import Basalt.EncodingSeparation

/-! # Receipt-backed wallet authorization

Derives valid wallet signatures or explicit hash-collision evidence from receipt acceptance
under integrity, layout and soundness premises. Canonical request injectivity separates actions
and signing scopes accepted by the same receipt.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

/-- A collision records the two actual, distinct inputs to the same hash. -/
def HashCollision (c : Crypto) (a b : Bytes) : Prop :=
  a ≠ b ∧ c.sha256 a = c.sha256 b

theorem binding_some_bytes {c : Crypto} (layout : ReceiptLayout c)
    {ctx msg : Bytes} {b : Addr} (h : c.binding ctx msg = some b) :
    ctx.length ≤ 255 ∧ msg.length ≤ 256 ∧ c.sha256 (frame ctx msg) = b := by
  rw [layout.binding_bytes] at h
  split at h
  · exact ⟨by tauto, by tauto, Option.some.inj h⟩
  · cases h

/-- Bounded FIPS framing determines both context and message. -/
theorem frame_injective {ctx msg ctx' msg' : Bytes}
    (hc : ctx.length ≤ 255) (hc' : ctx'.length ≤ 255)
    (h : frame ctx msg = frame ctx' msg') : ctx = ctx' ∧ msg = msg' := by
  have hl := congrArg (fun xs : Bytes => xs[1]?) h
  simp only [frame, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hl
  have hv := congrArg UScalar.val hl
  change ctx.length % 256 = ctx'.length % 256 at hv
  have hlen : ctx.length = ctx'.length := by
    simpa only [Nat.mod_eq_of_lt (by omega : ctx.length < 256),
      Nat.mod_eq_of_lt (by omega : ctx'.length < 256)] using hv
  have ht := congrArg (List.drop 2) h
  simp only [frame, List.drop_succ_cons, List.drop_zero] at ht
  exact List.append_inj ht hlen

/-- Actual successful receipt acceptance supplies reachability without a second check. -/
theorem signed_reachable {w : World n} {l : Ledger n} {i : Fin n}
    {key : Addr} {msg : Bytes} (integrity : Integrity w.crypto w.program l)
    (layout : ReceiptLayout w.crypto) (h : signed w (l i) key msg = .ok true) :
    ReceiptReach w.crypto (l i).data := by
  obtain ⟨ho, b, _, hp⟩ := signed_true h
  rcases integrity i ho (layout.proves_length _ _ _ hp) with hb | hr
  · rw [hb, layout.blank_proves] at hp
    cases hp
  · exact hr

/-- The alternative names the attested pair, its signature, and its distinct wallet frame. -/
def AttestedCollision (c : Crypto) (key : Addr) (msg : Bytes) : Prop :=
  ∃ ctx m sig, c.slhVerify key ctx m sig = true ∧
    c.binding ctx m = c.binding WALLET_CONTEXT.val (c.sha256 msg).val ∧
    HashCollision c (frame ctx m) (frame WALLET_CONTEXT.val (c.sha256 msg).val)

/-- Given Integrity, ReceiptLayout, ReceiptSound and signed acceptance of key/message at a ledger
cell, either a signature verifies under that key for WALLET_CONTEXT and hash(message), or an
attested valid signature has a distinct context/message frame with the same binding and hash. -/
theorem signed_valid_or_collision {w : World n} {l : Ledger n} {i : Fin n}
    {key : Addr} {msg : Bytes} (integrity : Integrity w.crypto w.program l)
    (layout : ReceiptLayout w.crypto) (sound : ReceiptSound w.crypto)
    (h : signed w (l i) key msg = .ok true) :
    (∃ sig, w.crypto.slhVerify key WALLET_CONTEXT.val (w.crypto.sha256 msg).val sig = true) ∨
    AttestedCollision w.crypto key msg := by
  obtain ⟨_, b, hw, hp⟩ := signed_true h
  obtain ⟨ctx, m, sig, hb, hv⟩ := sound _ _ _ (signed_reachable integrity layout h) hp
  obtain ⟨hc, _, ha⟩ := binding_some_bytes layout hb
  obtain ⟨hcw, _, haw⟩ := binding_some_bytes layout hw
  by_cases he : frame ctx m = frame WALLET_CONTEXT.val (w.crypto.sha256 msg).val
  · obtain ⟨rfl, rfl⟩ := frame_injective hc hcw he
    exact Or.inl ⟨sig, hv⟩
  · exact Or.inr ⟨ctx, m, sig, hv, hb.trans hw.symm, he, ha.trans haw.symm⟩

/-- Other-context-only validity for this binding excludes acceptance except for a collision.
Signatures for unrelated bindings impose no uniqueness condition. -/
theorem signed_only_other_context {w : World n} {l : Ledger n} {i : Fin n}
    {key : Addr} {msg other : Bytes} (integrity : Integrity w.crypto w.program l)
    (layout : ReceiptLayout w.crypto) (sound : ReceiptSound w.crypto)
    (different : other ≠ WALLET_CONTEXT.val)
    (onlyOther : ∀ ctx m sig,
      w.crypto.binding ctx m = w.crypto.binding WALLET_CONTEXT.val (w.crypto.sha256 msg).val →
      w.crypto.slhVerify key ctx m sig = true → ctx = other)
    (h : signed w (l i) key msg = .ok true) : AttestedCollision w.crypto key msg := by
  rcases signed_valid_or_collision integrity layout sound h with ⟨sig, hv⟩ | hc
  · exact False.elim (different (onlyOther _ _ sig rfl hv).symm)
  · exact hc

theorem signed_no_wallet_signature {w : World n} {l : Ledger n} {i : Fin n}
    {key : Addr} {msg : Bytes} (integrity : Integrity w.crypto w.program l)
    (layout : ReceiptLayout w.crypto) (sound : ReceiptSound w.crypto)
    (absent : ∀ sig, w.crypto.slhVerify key WALLET_CONTEXT.val
      (w.crypto.sha256 msg).val sig ≠ true)
    (h : signed w (l i) key msg = .ok true) : AttestedCollision w.crypto key msg := by
  rcases signed_valid_or_collision integrity layout sound h with ⟨sig, hv⟩ | hc
  · exact False.elim (absent sig hv)
  · exact hc

/-- An execute suffix is the concatenated address/flag and call-data bytes actually hashed. -/
inductive SignedRequest where
  | withdraw (scope : Scope) (sponsor : Addr) (recipient : Addr) (amount nonce expiry : U64)
  | plan (scope : Scope) (sponsor : Addr) (nonce expiry : U64) (head : Addr)
  | execute (scope : Scope) (sponsor : Addr) (nonce expiry : U64) (target : Addr) (count : U8) (suffix : Bytes)

/-- Selects the signing scope from the canonical request variant. -/
def SignedRequest.scope : SignedRequest → Scope
  | .withdraw s _ _ _ _ _ | .plan s _ _ _ _ | .execute s _ _ _ _ _ _ => s

/-- Selects the sponsor bound into the signed bytes. -/
def SignedRequest.sponsor : SignedRequest → Addr
  | .withdraw _ p _ _ _ _ | .plan _ p _ _ _ | .execute _ p _ _ _ _ _ => p

/-- Successful extracted calls, rather than a separately assumed byte-layout model. -/
inductive CanonicalSigned : SignedRequest → Bytes → Prop where
  | withdraw {s : Scope} {sp : Addr} {r : Addr} {a n e : U64} {out : Aeneas.Std.Array U8 233#usize}
      (h : withdraw_message s sp r a n e = .ok out) :
      CanonicalSigned (.withdraw s sp r a n e) out.val
  | plan {s : Scope} {sp : Addr} {n e : U64} {head : Addr} {out : Aeneas.Std.Array U8 221#usize}
      (h : plan_message s sp n e head = .ok out) :
      CanonicalSigned (.plan s sp n e head) out.val
  | execute {s : Scope} {sp : Addr} {n e : U64} {target : Addr} {count : U8}
      {out : Aeneas.Std.Array U8 225#usize}
      (h : execute_header s sp n e target count = .ok out) (suffix : Bytes) :
      CanonicalSigned (.execute s sp n e target count suffix) (out.val ++ suffix)

/-- Equal complete execute preimages determine the fixed header and the entire suffix. -/
theorem execute_preimage_injective
    {s t : Scope} {sp sp' : Addr} {n e n' e' : U64} {target target' : Addr} {count count' : U8}
    {out out' : Aeneas.Std.Array U8 225#usize} {suffix suffix' : Bytes}
    (hx : execute_header s sp n e target count = .ok out)
    (hy : execute_header t sp' n' e' target' count' = .ok out')
    (h : out.val ++ suffix = out'.val ++ suffix') :
    s = t ∧ sp = sp' ∧ n = n' ∧ e = e' ∧ target = target' ∧ count = count' ∧ suffix = suffix' := by
  obtain ⟨hh, hs⟩ := List.append_inj h (by simp)
  have he := Basalt.array_val_injective hh
  subst out'
  obtain ⟨h0, hp, h1, h2, h3, h4⟩ := Basalt.execute_header_injective
    s t sp sp' n n' e e' target target' count count' out hx hy
  exact ⟨h0, hp, h1, h2, h3, h4, hs⟩

/-- Two canonical signed requests producing identical bytes are equal as complete requests, including their sponsor. -/
theorem canonical_signed_injective {r r' : SignedRequest} {msg msg' : Bytes}
    (hx : CanonicalSigned r msg) (hy : CanonicalSigned r' msg') (h : msg = msg') : r = r' := by
  cases hx with
  | withdraw hx =>
    cases hy with
    | withdraw hy =>
      have he := Basalt.array_val_injective h
      subst_vars
      obtain ⟨h0, hp, h1, h2, h3, h4⟩ := Basalt.withdraw_message_injective _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy
      cases h0; cases hp; cases h1; cases h2; cases h3; cases h4
      rfl
    | plan hy =>
      have hl := congrArg List.length h
      simp at hl
    | execute hy suffix =>
      exact False.elim (Basalt.execute_suffix_ne_withdraw_message _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy hx h.symm)
  | plan hx =>
    cases hy with
    | withdraw hy =>
      have hl := congrArg List.length h
      simp at hl
    | plan hy =>
      have he := Basalt.array_val_injective h
      subst_vars
      obtain ⟨h0, hp, h1, h2, h3⟩ := Basalt.plan_message_injective _ _ _ _ _ _ _ _ _ _ _ hx hy
      cases h0; cases hp; cases h1; cases h2; cases h3
      rfl
    | execute hy suffix =>
      exact False.elim (Basalt.execute_suffix_ne_plan_message _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy hx h.symm)
  | execute hx suffix =>
    cases hy with
    | withdraw hy =>
      exact False.elim (Basalt.execute_suffix_ne_withdraw_message _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy h)
    | plan hy =>
      exact False.elim (Basalt.execute_suffix_ne_plan_message _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy h)
    | execute hy suffix' =>
      obtain ⟨h0, hp, h1, h2, h3, h4, h5⟩ := execute_preimage_injective hx hy h
      cases h0; cases hp; cases h1; cases h2; cases h3; cases h4; cases h5
      rfl

/-- Same receipt, same enrolled key: layout uniqueness fixes the outer digest. -/
theorem signed_same_receipt_binding {w : World n} {cell : Cell} {key : Addr} {a b : Bytes}
    (layout : ReceiptLayout w.crypto)
    (ha : signed w cell key a = .ok true) (hb : signed w cell key b = .ok true) :
    w.crypto.sha256 (frame WALLET_CONTEXT.val (w.crypto.sha256 a).val) =
      w.crypto.sha256 (frame WALLET_CONTEXT.val (w.crypto.sha256 b).val) := by
  obtain ⟨_, ba, hba, hpa⟩ := signed_true ha
  obtain ⟨_, bb, hbb, hpb⟩ := signed_true hb
  exact (binding_some_bytes layout hba).2.2 |>.trans
    ((layout.proves_binding _ _ _ _ hpa hpb).trans (binding_some_bytes layout hbb).2.2.symm)

theorem signed_distinct_preimages_collision {w : World n} {cell : Cell} {key : Addr} {a b : Bytes}
    (layout : ReceiptLayout w.crypto) (different : a ≠ b)
    (ha : signed w cell key a = .ok true) (hb : signed w cell key b = .ok true) :
    HashCollision w.crypto a b ∨
      HashCollision w.crypto (frame WALLET_CONTEXT.val (w.crypto.sha256 a).val)
        (frame WALLET_CONTEXT.val (w.crypto.sha256 b).val) := by
  by_cases hd : w.crypto.sha256 a = w.crypto.sha256 b
  · exact Or.inl ⟨different, hd⟩
  · refine Or.inr ⟨?_, signed_same_receipt_binding layout ha hb⟩
    intro he
    have ht := frame_injective (by simp : WALLET_CONTEXT.val.length ≤ 255)
      (by simp : WALLET_CONTEXT.val.length ≤ 255) he
    exact hd (Basalt.array_val_injective ht.2)

/-- Crossing scopes or action/field boundaries requires distinct-input equality under SHA. -/
theorem signed_request_crossing {w : World n} {cell : Cell} {key : Addr}
    {r r' : SignedRequest} {a b : Bytes} (layout : ReceiptLayout w.crypto)
    (ca : CanonicalSigned r a) (cb : CanonicalSigned r' b) (different : r ≠ r')
    (ha : signed w cell key a = .ok true) (hb : signed w cell key b = .ok true) :
    HashCollision w.crypto a b ∨
      HashCollision w.crypto (frame WALLET_CONTEXT.val (w.crypto.sha256 a).val)
        (frame WALLET_CONTEXT.val (w.crypto.sha256 b).val) := by
  exact signed_distinct_preimages_collision layout
    (fun he => different (canonical_signed_injective ca cb he)) ha hb

/-- Given ReceiptLayout, two canonical signed requests with unequal scopes, and acceptance of both
byte strings by the same receipt cell under the same key, either those request byte strings form a
hash collision or their distinct wallet frames form one. -/
theorem signed_scope_crossing {w : World n} {l : Ledger n} {i : Fin n} {key : Addr}
    {r r' : SignedRequest} {a b : Bytes} (layout : ReceiptLayout w.crypto)
    (ca : CanonicalSigned r a) (cb : CanonicalSigned r' b) (different : r.scope ≠ r'.scope)
    (ha : signed w (l i) key a = .ok true) (hb : signed w (l i) key b = .ok true) :
    HashCollision w.crypto a b ∨
      HashCollision w.crypto (frame WALLET_CONTEXT.val (w.crypto.sha256 a).val)
        (frame WALLET_CONTEXT.val (w.crypto.sha256 b).val) := by
  exact signed_request_crossing layout ca cb (fun he => different (congrArg SignedRequest.scope he)) ha hb

end Basalt.Shell
