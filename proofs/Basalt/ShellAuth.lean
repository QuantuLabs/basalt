import Basalt.ShellBase
import Basalt.EncodingInjectivity
import Basalt.EncodingSeparation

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
  | withdraw (scope : Scope) (recipient : Addr) (amount nonce expiry : U64)
  | plan (scope : Scope) (nonce expiry : U64) (head : Addr)
  | execute (scope : Scope) (nonce expiry : U64) (target : Addr) (count : U8) (suffix : Bytes)

def SignedRequest.scope : SignedRequest → Scope
  | .withdraw s _ _ _ _ | .plan s _ _ _ | .execute s _ _ _ _ _ => s

/-- Successful extracted calls, rather than a separately assumed byte-layout model. -/
inductive CanonicalSigned : SignedRequest → Bytes → Prop where
  | withdraw {s : Scope} {r : Addr} {a n e : U64} {out : Aeneas.Std.Array U8 201#usize}
      (h : withdraw_message s r a n e = .ok out) :
      CanonicalSigned (.withdraw s r a n e) out.val
  | plan {s : Scope} {n e : U64} {head : Addr} {out : Aeneas.Std.Array U8 189#usize}
      (h : plan_message s n e head = .ok out) :
      CanonicalSigned (.plan s n e head) out.val
  | execute {s : Scope} {n e : U64} {target : Addr} {count : U8}
      {out : Aeneas.Std.Array U8 193#usize}
      (h : execute_header s n e target count = .ok out) (suffix : Bytes) :
      CanonicalSigned (.execute s n e target count suffix) (out.val ++ suffix)

/-- Equal complete execute preimages determine the fixed header and the entire suffix. -/
theorem execute_preimage_injective
    {s t : Scope} {n e n' e' : U64} {target target' : Addr} {count count' : U8}
    {out out' : Aeneas.Std.Array U8 193#usize} {suffix suffix' : Bytes}
    (hx : execute_header s n e target count = .ok out)
    (hy : execute_header t n' e' target' count' = .ok out')
    (h : out.val ++ suffix = out'.val ++ suffix') :
    s = t ∧ n = n' ∧ e = e' ∧ target = target' ∧ count = count' ∧ suffix = suffix' := by
  obtain ⟨hh, hs⟩ := List.append_inj h (by simp)
  have he := Basalt.array_val_injective hh
  subst out'
  obtain ⟨h0, h1, h2, h3, h4⟩ := Basalt.execute_header_injective
    s t n n' e e' target target' count count' out hx hy
  exact ⟨h0, h1, h2, h3, h4, hs⟩

theorem canonical_signed_injective {r r' : SignedRequest} {msg msg' : Bytes}
    (hx : CanonicalSigned r msg) (hy : CanonicalSigned r' msg') (h : msg = msg') : r = r' := by
  cases hx with
  | withdraw hx =>
    cases hy with
    | withdraw hy =>
      have he := Basalt.array_val_injective h
      subst_vars
      obtain ⟨h0, h1, h2, h3, h4⟩ := Basalt.withdraw_message_injective _ _ _ _ _ _ _ _ _ _ _ hx hy
      cases h0; cases h1; cases h2; cases h3; cases h4
      rfl
    | plan hy =>
      have hl := congrArg List.length h
      simp at hl
    | execute hy suffix =>
      exact False.elim (Basalt.execute_suffix_ne_withdraw_message _ _ _ _ _ _ _ _ _ _ _ _ _ hy hx h.symm)
  | plan hx =>
    cases hy with
    | withdraw hy =>
      have hl := congrArg List.length h
      simp at hl
    | plan hy =>
      have he := Basalt.array_val_injective h
      subst_vars
      obtain ⟨h0, h1, h2, h3⟩ := Basalt.plan_message_injective _ _ _ _ _ _ _ _ _ hx hy
      cases h0; cases h1; cases h2; cases h3
      rfl
    | execute hy suffix =>
      exact False.elim (Basalt.execute_suffix_ne_plan_message _ _ _ _ _ _ _ _ _ _ _ _ hy hx h.symm)
  | execute hx suffix =>
    cases hy with
    | withdraw hy =>
      exact False.elim (Basalt.execute_suffix_ne_withdraw_message _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy h)
    | plan hy =>
      exact False.elim (Basalt.execute_suffix_ne_plan_message _ _ _ _ _ _ _ _ _ _ _ _ hx hy h)
    | execute hy suffix' =>
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := execute_preimage_injective hx hy h
      cases h0; cases h1; cases h2; cases h3; cases h4; cases h5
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

theorem signed_scope_crossing {w : World n} {l : Ledger n} {i : Fin n} {key : Addr}
    {r r' : SignedRequest} {a b : Bytes} (layout : ReceiptLayout w.crypto)
    (ca : CanonicalSigned r a) (cb : CanonicalSigned r' b) (different : r.scope ≠ r'.scope)
    (ha : signed w (l i) key a = .ok true) (hb : signed w (l i) key b = .ok true) :
    HashCollision w.crypto a b ∨
      HashCollision w.crypto (frame WALLET_CONTEXT.val (w.crypto.sha256 a).val)
        (frame WALLET_CONTEXT.val (w.crypto.sha256 b).val) := by
  exact signed_request_crossing layout ca cb (fun he => different (congrArg SignedRequest.scope he)) ha hb

namespace AuthWitness

/-- Finite contract models exercise both alternatives; hashes and verification remain parameters. -/
def data : Slice U8 := Slice.from (List.replicate 93 1#u8) (by scalar_tac)

def crypto (context message : Bytes) : Crypto where
  sha256 := fun _ => Basalt.zeroHead
  start := fun _ _ _ _ _ => .ok data
  step := fun _ _ => .error .argument
  proves := fun s _ b => decide (s.val = data.val ∧ b = Basalt.zeroHead)
  binding := fun ctx msg =>
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some Basalt.zeroHead else none
  slhVerify := fun _ ctx msg sig => decide (ctx = context ∧ msg = message ∧ sig = [7#u8])

theorem layout (context message : Bytes) : ReceiptLayout (crypto context message) where
  proves_length := by
    intro s k b h
    have hs : s.val = data.val ∧ b = Basalt.zeroHead := by simpa [crypto] using h
    have hl := congrArg List.length hs.1
    simpa [data, Slice.length] using hl
  proves_binding := by
    intro s k a b ha hb
    have h1 : s.val = data.val ∧ a = Basalt.zeroHead := by simpa [crypto] using ha
    have h2 : s.val = data.val ∧ b = Basalt.zeroHead := by simpa [crypto] using hb
    exact h1.2.trans h2.2.symm
  blank_proves := by
    intro k b
    have hn : blank.val ≠ data.val := by decide
    simp [crypto, hn]
  blank_step := by intros; simp [crypto]
  start_length := by
    intro old k ctx msg head out h
    have he : data = out := Except.ok.inj h
    subst out
    simp [data, Slice.length]
  step_length := by intros; contradiction
  binding_bytes := by intros; rfl

theorem sound (context message : Bytes) (hc : context.length ≤ 255) (hm : message.length ≤ 256) :
    ReceiptSound (crypto context message) := by
  intro s k b _ hp
  have hb : s.val = data.val ∧ b = Basalt.zeroHead := by simpa [crypto] using hp
  refine ⟨context, message, [7#u8], ?_, ?_⟩
  · simp [crypto, hc, hm, hb.2]
  · simp [crypto]

def world (context message : Bytes) : World 1 where
  addr := fun _ => Basalt.zeroHead
  distinct := fun _ _ _ => Subsingleton.elim _ _
  program := Aeneas.Std.Array.repeat 32#usize 1#u8
  program_distinct := by decide
  crypto := crypto context message
  findPda := fun _ _ _ => none
  derivePda := fun _ _ _ _ => none
  rent := fun _ => 0#u64

def ledger (context message : Bytes) : Ledger 1 := fun _ =>
  ⟨(world context message).program, 0#u64, data, false⟩

theorem integrity (context message : Bytes) :
    Integrity (crypto context message) (world context message).program (ledger context message) := by
  intro i _ _
  exact Or.inr (.start (old := blank) (key := Basalt.zeroHead) (ctx := context)
    (msg := message) (head := [7#u8]) rfl)

theorem accepted (context message request : Bytes) :
    signed (world context message) (ledger context message 0) Basalt.zeroHead request = .ok true := by
  simp [signed, world, ledger, crypto, fromOption, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Exact wallet-context validity is inhabited together with every receipt contract. -/
theorem exact_wallet :
    let c := crypto WALLET_CONTEXT.val Basalt.zeroHead.val
    let w := world WALLET_CONTEXT.val Basalt.zeroHead.val
    let l := ledger WALLET_CONTEXT.val Basalt.zeroHead.val
    ReceiptLayout c ∧ ReceiptSound c ∧ Integrity c w.program l ∧
    signed w (l 0) Basalt.zeroHead [] = .ok true ∧
    (∃ sig, c.slhVerify Basalt.zeroHead WALLET_CONTEXT.val (c.sha256 []).val sig = true) := by
  dsimp only
  refine ⟨layout _ _, sound _ _ (by simp) (by simp), integrity _ _, accepted _ _ _, [7#u8], ?_⟩
  simp [crypto]

/-- A distinct-context attestation can inhabit the explicit collision alternative. -/
theorem other_context_collision :
    let c := crypto [] []
    let w := world [] []
    let l := ledger [] []
    ReceiptLayout c ∧ ReceiptSound c ∧ Integrity c w.program l ∧
    signed w (l 0) Basalt.zeroHead [] = .ok true ∧
    (∀ sig, c.slhVerify Basalt.zeroHead WALLET_CONTEXT.val (c.sha256 []).val sig = false) ∧
    AttestedCollision c Basalt.zeroHead [] := by
  dsimp only
  refine ⟨layout _ _, sound _ _ (by simp) (by simp), integrity _ _, accepted _ _ _, ?_, ?_⟩
  · intro sig
    have hn : WALLET_CONTEXT.val ≠ [] := by
      intro he
      have hl := congrArg List.length he
      simp at hl
    simp [crypto, hn]
  · refine ⟨[], [], [7#u8], by simp [crypto], ?_, ?_, rfl⟩
    · simp [crypto]
    · intro he
      have hp := frame_injective (by simp : ([] : Bytes).length ≤ 255)
        (by simp : WALLET_CONTEXT.val.length ≤ 255) he
      have hl := congrArg List.length hp.1
      simp at hl

/-- Different actions use actual extracted bytes and the same accepted receipt. -/
theorem action_crossing :
    ∃ (withdrawBytes : Aeneas.Std.Array U8 201#usize)
      (planBytes : Aeneas.Std.Array U8 189#usize),
      withdraw_message Basalt.encodingScope Basalt.encodingZero 1#u64 0#u64 100#u64 = .ok withdrawBytes ∧
      plan_message Basalt.encodingScope 0#u64 100#u64 Basalt.encodingZero = .ok planBytes ∧
      CanonicalSigned (.withdraw Basalt.encodingScope Basalt.encodingZero 1#u64 0#u64 100#u64) withdrawBytes.val ∧
      CanonicalSigned (.plan Basalt.encodingScope 0#u64 100#u64 Basalt.encodingZero) planBytes.val ∧
      signed (world [] []) (ledger [] [] 0) Basalt.zeroHead withdrawBytes.val = .ok true ∧
      signed (world [] []) (ledger [] [] 0) Basalt.zeroHead planBytes.val = .ok true ∧
      HashCollision (crypto [] []) withdrawBytes.val planBytes.val := by
  obtain ⟨wb, hw⟩ := Basalt.withdraw_message_total Basalt.encodingScope Basalt.encodingZero 1#u64 0#u64 100#u64
  obtain ⟨pb, hp⟩ := Basalt.plan_message_total Basalt.encodingScope 0#u64 100#u64 Basalt.encodingZero
  refine ⟨wb, pb, hw, hp, .withdraw hw, .plan hp, accepted _ _ _, accepted _ _ _, ?_, rfl⟩
  intro he
  have hl := congrArg List.length he
  simp at hl

end AuthWitness

end Basalt.Shell
