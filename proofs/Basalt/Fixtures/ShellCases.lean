/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Shell
import Basalt.ShellAuth
import Basalt.Fixtures.AccountAuth
import Basalt.Fixtures.ShellFixture
import Basalt.Uniform

/-! # Raw authorization claim and invocation examples

Provides concrete raw-opcode successes for authorization, claim and an identity callee with the
vault signer, alongside malformed-execute refusal and unchanged commit. Cryptographic acceptance
is supplied by a constant-digest test interface.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Cases

set_option backward.isDefEq.respectTransparency false

open Fixture (address domain key program addresses empty scope)

deriving instance DecidableEq for Record
deriving instance DecidableEq for Vault
deriving instance DecidableEq for Paid

/-- Uses 32 repetitions of byte 9 as the raw-opcode fixture's test digest and active plan head. -/
def digest : Addr := address 9

/-- Defines constant-digest test cryptography accepting the fixed receipt bytes and the wallet
context with signature byte 7. -/
def crypto : Crypto where
  sha256 := fun _ => digest
  start := fun old _ _ _ _ => if old.length = 93 then .ok AuthWitness.data else .error .account
  step := fun _ _ => .error .argument
  proves := fun s _ b => decide (s.val = AuthWitness.data.val ∧ b = digest)
  binding := fun ctx msg =>
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some digest else none
  slhVerify := fun _ ctx msg sig =>
    decide (ctx = WALLET_CONTEXT.val ∧ msg = digest.val ∧ sig = [7#u8])
  start_input_length := by
    intro old k ctx msg h out success
    split at success
    · assumption
    · cases success
  step_input_length := by intros; contradiction

/-- The concrete test crypto satisfies receipt layout, uniqueness of accepted binding and blank-state rejection, using guarded 93-byte verifier inputs. -/
theorem layout : ReceiptLayout crypto where
  proves_length := by
    intro s k b h
    have hs : s.val = AuthWitness.data.val ∧ b = digest := by simpa [crypto] using h
    have hl := congrArg List.length hs.1
    simpa [AuthWitness.data, Slice.length] using hl
  proves_binding := by
    intro s k a b ha hb
    have h1 : s.val = AuthWitness.data.val ∧ a = digest := by simpa [crypto] using ha
    have h2 : s.val = AuthWitness.data.val ∧ b = digest := by simpa [crypto] using hb
    exact h1.2.trans h2.2.symm
  blank_proves := by
    intro k b
    have hn : blank.val ≠ AuthWitness.data.val := by decide
    simp [crypto, hn]
  blank_step := by intros; simp [crypto]
  start_length := by
    intro old k ctx msg head out h
    simp only [crypto] at h
    split at h
    · cases h; simp [AuthWitness.data, Slice.length]
    · cases h
  step_length := by intros; contradiction
  binding_bytes := by intros; rfl

theorem sound : ReceiptSound crypto := by
  intro s k b _ hp
  have hb : s.val = AuthWitness.data.val ∧ b = digest := by simpa [crypto] using hp
  refine ⟨WALLET_CONTEXT.val, digest.val, [7#u8], ?_, ?_⟩
  · simp [crypto, hb.2]
  · simp [crypto]

/-- Replaces the six-account fixture world's cryptography with the constant-digest raw-opcode test
interface. -/
def world : World 6 := { Fixture.world [] with crypto := crypto }
/-- Selects the signing fee payer as the request sponsor. -/
def sponsorRef : Ref 6 := ⟨0, true, true⟩
/-- Selects writable, nonsigning account 1 as the fixture vault. -/
def vaultRef : Ref 6 := ⟨1, true, false⟩
/-- Selects readonly, nonsigning account 4 as the fixture receipt. -/
def receiptRef : Ref 6 := ⟨4, false, false⟩
/-- Selects writable, nonsigning account 3 as the fixture payment recipient. -/
def recipientRef : Ref 6 := ⟨3, true, false⟩
/-- Selects readonly, nonsigning account 5 as the fixture invocation target. -/
def targetRef : Ref 6 := ⟨5, false, false⟩

/-- Constructs an extended fixture enrollment record with the supplied nonce, head and expiry and
bump 255. -/
def record (nonce : U64) (head : Addr) (expiry : U64) : Record :=
  ⟨domain, key, nonce, 255#u8, true, head, expiry⟩

/-- Serializes the extended fixture record's magic, enrollment identity, nonce, bump, head and
expiry into vault account data. -/
def bytes (nonce : U64) (head : Addr) (expiry : U64) : Slice U8 :=
  Slice.from (MAGIC.val ++ domain.val ++ key.val ++ Basalt.leBytes nonce ++
    [255#u8] ++ head.val ++ Basalt.leBytes expiry) (by
      simp [Basalt.leBytes, BitVec.toLEBytes_length, MAGIC, domain, key, address]; scalar_tac)

/-- Installs the parameterized extended vault with 100 lamports and a 10-lamport test receipt into
the six-account ledger. -/
def ledger (nonce : U64) (head : Addr) (expiry : U64) : Ledger 6 := fun i =>
  if i = 1 then ⟨program, 100#u64, bytes nonce head expiry, false⟩
  else if i = 4 then ⟨program, 10#u64, AuthWitness.data, false⟩
  else Fixture.initial i

/-- Starts the raw-opcode fixture with nonce zero, a nonzero digest head and expiry 90. -/
def entry : Ledger 6 := ledger 0#u64 digest 90#u64

theorem receipt_reachable : ReceiptReach crypto AuthWitness.data :=
  .start (old := blank) (key := key) (ctx := WALLET_CONTEXT.val)
    (msg := digest.val) (head := [7#u8]) rfl

theorem entry_integrity : Integrity crypto world.program entry := by
  intro i ho hl
  fin_cases i <;> simp_all [entry, ledger, bytes, Slice.length, Fixture.initial,
    empty, world, Fixture.world, Basalt.leBytes, BitVec.toLEBytes_length, MAGIC,
    domain, key, address, digest]
  exact Or.inr receipt_reachable

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
theorem entry_decode : decode (entry 1).data = .ok (some (record 0#u64 digest 90#u64)) := by
  obtain ⟨r, hr⟩ := (Basalt.decode_accepts_iff (entry 1).data).mpr
    (by constructor <;> simp [entry, ledger, bytes, Slice.length, MAGIC, Basalt.leBytes])
  have hs := Basalt.decode_spec (entry 1).data
  rw [hr] at hs
  simp only [WP.spec_ok] at hs
  obtain ⟨hd, hk, ⟨bn, hn, nv⟩, hb, he, hp⟩ := hs.2.2
  have d : r.domain = domain := Std.Array.ext _ _ (hd.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]))
  have k : r.key = key := Std.Array.ext _ _ (hk.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]))
  have nb : bn = core.num.U64.to_le_bytes 0#u64 := Std.Array.ext _ _ (hn.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]))
  have b : r.bump = 255#u8 := Option.some.inj (hb.symm.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]))
  have e : r.extended = true := he.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length])
  simp only [show (entry 1).data.length = 121 from by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length], ↓reduceIte] at hp
  obtain ⟨hh, ⟨be, hv, ev⟩⟩ := hp
  have h : r.head = digest := Std.Array.ext _ _ (hh.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]))
  have eb : be = core.num.U64.to_le_bytes 90#u64 := Std.Array.ext _ _ (hv.trans (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]))
  have nr : r.nonce = 0#u64 := nv.trans (nb ▸ Basalt.word_readback _)
  have er : r.expiry = 90#u64 := ev.trans (eb ▸ Basalt.word_readback _)
  have same : r = record 0#u64 digest 90#u64 := by
    cases r
    simp_all [record]
  simpa only [same] using hr

/-- Certifies ownership, decoding and PDA derivation for account 1 of the raw-opcode entry ledger.
-/
def loaded : Loaded world entry 1 where
  record := record 0#u64 digest 90#u64
  owned := rfl
  decoded := entry_decode
  derived := by decide

theorem signed_accepts (msg : Bytes) : signed world (entry 4) key msg = .ok true := by
  simp [signed, world, Fixture.world, ledger, entry, crypto, fromOption, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Records authorization's unchanged 100-lamport balance, incremented nonce 1 and active digest
head expiring at 90. -/
def nextVault : Vault := ⟨100#u64, 1#u64, true, digest, 90#u64⟩
/-- Encodes nonce zero, expiry 90 and the digest head as raw authorization fields. -/
def authFields : Bytes := Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64 ++ digest.val

theorem auth_parse : planFields authFields = .ok (0#u64, 90#u64, digest) := by
  simp [authFields, planFields, List.append_assoc, Basalt.Shell.word_le, Basalt.Shell.fixed_array,
    Bind.bind, Except.bind, pure, Except.pure]

theorem auth_core : authorize loaded.vault 0#u64 90#u64 digest 90#u64 10#u64 true =
    .ok (.Ok nextVault) := by
  have hn : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hz : digest ≠ Basalt.zeroHead := by decide
  simp [authorize, live, next_nonce, loaded, Loaded.vault, entry, ledger, record,
    nextVault, lift, core.result.Result.Insts.CoreOpsTry.branch,
    Basalt.wallet_array_ne, hz, hn]

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
theorem auth_encoded : ∃ out, encode (entry 1).data nextVault = .ok (true, out) := by
  obtain ⟨⟨b, out⟩, enc, hb, _⟩ := Basalt.returns_of_spec
    (Basalt.encode_plan_spec (entry 1).data nextVault (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]) rfl)
  cases hb
  exact ⟨out, enc⟩

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
/-- The sponsor-bearing authorization handler succeeds and identifies the loaded vault and installed plan. -/
theorem authorize_handler : ∃ x : Authorized world entry 90#u64 vaultRef receiptRef sponsorRef,
    walletAuthorize world entry 90#u64 vaultRef receiptRef sponsorRef authFields = .ok x ∧
    x.loaded = loaded ∧ x.next = nextVault := by
  obtain ⟨msg, hm⟩ := Basalt.plan_message_total loaded.scope (world.addr sponsorRef.idx) 0#u64 90#u64 digest
  obtain ⟨out, ho⟩ := auth_encoded
  have hs : signed world (entry receiptRef.idx) loaded.record.key msg.val = .ok true :=
    signed_accepts _
  have loadedHere : load world entry vaultRef.idx = .ok loaded := load_complete loaded
  unfold walletAuthorize
  simp only [Basalt.Shell.observe_of_ok auth_parse, Bind.bind, Except.bind]
  simp only [check, dite_eq_left (show vaultRef.writable = true from rfl),
    dite_eq_left (show sponsorRef.signer = true from rfl), Bind.bind, Except.bind]
  simp only [loadedHere, Bind.bind, Except.bind]
  simp only [Basalt.Shell.extracted_ok hm, Bind.bind, Except.bind]
  simp only [Basalt.Shell.observe_of_ok hs, Bind.bind, Except.bind]
  have hc : authorize loaded.vault 0#u64 90#u64 digest 90#u64 (world.rent 121) true =
      .ok (.Ok nextVault) := by simpa [world, Fixture.world, World.rent] using auth_core
  simp only [Basalt.Shell.decision_ok hc, Bind.bind, Except.bind]
  have ha : storeInput (entry 1).data true nextVault = (entry 1).data := by
    simp [storeInput, growData, nextVault, show (entry 1).data.length = 121 from by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]]
  have hoe : encode (storeInput (entry vaultRef.idx).data true nextVault) nextVault =
      .ok (true, out) := by
    change encode (storeInput (entry 1).data true nextVault) nextVault = _
    rw [ha]; exact ho
  simp only [Basalt.Shell.store_ok hoe, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Selects the successful authorization certificate supplied by the concrete handler existence
theorem. -/
noncomputable def plan : Authorized world entry 90#u64 vaultRef receiptRef sponsorRef :=
  Classical.choose authorize_handler

/-- The selected concrete plan certificate is returned by the sponsor-bearing authorization handler. -/
theorem plan_handler : walletAuthorize world entry 90#u64 vaultRef receiptRef sponsorRef authFields = .ok plan :=
  (Classical.choose_spec authorize_handler).1

theorem plan_loaded : plan.loaded = loaded := (Classical.choose_spec authorize_handler).2.1
theorem plan_next : plan.next = nextVault := (Classical.choose_spec authorize_handler).2.2

/-- Projects the ledger produced by the fixture's successful authorization. -/
noncomputable def planned : Ledger 6 := plan.ledger

/-- Certifies that the authorized fixture vault decodes with nonce 1, the digest head and expiry 90.
-/
noncomputable def plannedLoad : Loaded world planned 1 where
  record := record 1#u64 digest 90#u64
  owned := by simp [planned, Authorized.ledger, vaultRef, sponsorRef]; exact loaded.owned
  decoded := by
    have h := plan.decoded
    rw [plan_loaded, plan_next] at h
    exact h
  derived := by decide

theorem planned_balance : (planned 1).lamports = 100#u64 := plan.balances 1

/-- The synthetic receipt in the planned ledger accepts any supplied message under the fixture key. -/
theorem planned_signature (msg : Bytes) : signed world (planned 4) key msg = .ok true := by
  have same : planned 4 = entry 4 := by simp [planned, Authorized.ledger, vaultRef, sponsorRef]
  rw [same]
  exact signed_accepts _

/-- Unconditionally Cases.plannedLoad has nonzero head, stored expiry 90 and nonce 1. -/
theorem planned_nonempty : plannedLoad.vault.head ≠ Basalt.zeroHead ∧
    plannedLoad.vault.expiry = 90#u64 ∧ plannedLoad.vault.nonce = 1#u64 := by
  exact ⟨by decide, rfl, rfl⟩

/-- Encodes a three-lamport claim with nonce 1 and a zero terminating head. -/
def claimFields : Bytes := Basalt.leBytes 3#u64 ++ Basalt.leBytes 1#u64 ++ Basalt.zeroHead.val

theorem claim_parse : planFields claimFields = .ok (3#u64, 1#u64, Basalt.zeroHead) := by
  simp only [claimFields, planFields, List.append_assoc, Basalt.Shell.word_le, Basalt.Shell.fixed_array,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Records a three-lamport claim leaving 97 vault lamports, nonce 2, no active plan and recipient
balance 43. -/
def paid : Paid := ⟨⟨97#u64, 2#u64, true, Basalt.zeroHead, 0#u64⟩, 43#u64⟩

/-- The concrete three-lamport claim returns the stated updated vault and recipient balances. -/
theorem claim_core : claim plannedLoad.vault
    (paymentAt world planned vaultRef recipientRef 3#u64 1#u64) Basalt.zeroHead 90#u64 digest =
    .ok (.Ok paid) := by
  have hn : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  have hd : U64.checked_sub 100#u64 3#u64 = some 97#u64 := by decide
  have hc : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
  have hz : digest ≠ Basalt.zeroHead := by decide
  have recipient : (planned 3).lamports = 40#u64 := by
    simp [planned, Authorized.ledger, vaultRef, entry, ledger, Fixture.initial, sponsorRef]
  simp [claim, live, settle, next_nonce, paymentAt, Loaded.vault, plannedLoad, record,
    planned_balance, recipient, world, Fixture.world, vaultRef, recipientRef, World.rent,
    paid, lift, core.result.Result.Insts.CoreOpsTry.branch,
    Basalt.wallet_array_eq, Basalt.wallet_array_ne, hz, hn, hd, hc]

/-- The concrete claim handler succeeds and produces the stated payment certificate. -/
theorem claim_handler : ∃ x : Claimed world planned 90#u64 vaultRef recipientRef,
    walletClaim world planned 90#u64 vaultRef recipientRef claimFields = .ok x ∧ x.paid = paid := by
  obtain ⟨msg, hm⟩ := Basalt.pay_message_total plannedLoad.scope (world.addr recipientRef.idx)
    3#u64 1#u64 plannedLoad.vault.expiry Basalt.zeroHead
  obtain ⟨⟨b, out⟩, ho, hb, _⟩ := Basalt.returns_of_spec
    (Basalt.encode_plan_spec (planned 1).data paid.vault
      (by have h := (Basalt.decode_accepts_iff (planned 1).data).mp ⟨_, plannedLoad.decoded⟩
          rcases h.1 with h | h
          · have he := Basalt.decode_base_plan_zero _ _ h plannedLoad.decoded
            cases he.1
          · exact h) rfl)
  cases hb
  have hc : claim plannedLoad.vault (paymentAt world planned vaultRef recipientRef 3#u64 1#u64)
      Basalt.zeroHead 90#u64 (world.crypto.sha256 msg.val) = .ok (.Ok paid) := claim_core
  have writable : vaultRef.writable = true ∧ recipientRef.writable = true ∧
      (planned recipientRef.idx).executable = false := by
    simp [vaultRef, recipientRef, planned, Authorized.ledger, entry, ledger, Fixture.initial, sponsorRef]
  have hl : load world planned vaultRef.idx = .ok plannedLoad := load_complete plannedLoad
  have he : store (planned vaultRef.idx).data paid.vault = .ok ⟨out, ho⟩ := Basalt.Shell.store_ok ho
  simp only [walletClaim, Basalt.Shell.observe_of_ok claim_parse, Bind.bind, Except.bind,
    check, dite_eq_left writable, hl, Basalt.Shell.extracted_ok hm,
    Basalt.Shell.decision_ok hc, he]
  exact ⟨_, rfl, rfl⟩

/-- For every callee relation and corresponding oracle in Cases.world, raw authorize at slot 90 on
Cases.entry with vault/receipt references returns Cases.planned. -/
theorem authorize_dispatch (c : Callee 6) (o : Oracle world c) :
    dispatch world c o entry 90#u64 [vaultRef, receiptRef, sponsorRef] (2#u8 :: authFields) = .ok planned := by
  have hh := plan_handler
  simp only [vaultRef, receiptRef, sponsorRef] at hh
  simp [dispatch, run, route, check, vaultRef, receiptRef, hh,
    planned, Success.ledger, Bind.bind, Except.bind, pure, Except.pure, sponsorRef]

/-- For every callee/oracle, execute opcode-only data [4] on the prepared Cases.planned ledger with
vault/receipt/target returns instruction error. -/
theorem malformed_dispatch (c : Callee 6) (o : Oracle world c) :
    dispatch world c o planned 90#u64 [vaultRef, receiptRef, targetRef, sponsorRef] [4#u8] = .error .instruction := by
  simp [dispatch, run, route, check, vaultRef, receiptRef, targetRef,
    walletExecute, readExecute, Basalt.Shell.word, chunk, fixed, observe,
    Bind.bind, Except.bind, pure, Except.pure, sponsorRef]

/-- For every callee/oracle, committing the malformed execute dispatch on Cases.planned returns that
exact ledger. -/
theorem malformed_rollback (c : Callee 6) (o : Oracle world c) :
    commit planned (dispatch world c o planned 90#u64 [vaultRef, receiptRef, targetRef, sponsorRef] [4#u8]) = planned :=
  refusal_unchanged _ _ _ _ _ _ _ _ (malformed_dispatch c o)

/-- Invokes target account 5 with the vault as writable signer and the single data byte 42. -/
def call : Call 6 := ⟨5, 1, domain, key, 255#u8, [⟨vaultRef, true, true⟩], [42#u8]⟩
/-- Permits only invocations whose output ledger equals their input ledger. -/
def identityCallee : Callee 6 := fun _ before after => after = before

theorem identity_permitted (before : Ledger 6) : Permitted world call before before where
  privileges := by simp [Call.privileges, call, vaultRef]
  pda := by decide
  untouched := by intros; rfl
  owned := by intros; exact ⟨rfl, rfl, Nat.le_refl _⟩
  reassigned := by intro _ i h _; exact False.elim (h rfl)
  conserved := rfl

deriving instance DecidableEq for CallEntry
deriving instance DecidableEq for Call

/-- Accepts only the fixture call and supplies its unchanged ledger with the required permission
evidence. -/
def identityOracle : Oracle world identityCallee := fun c before =>
  if h : c = call then .ok ⟨before, rfl, h ▸ identity_permitted before⟩ else .error .runtime

/-- Encodes nonce 1, expiry 90, one writable-signing vault metadata byte and invocation data byte
42. -/
def executeFields : Bytes := Basalt.leBytes 1#u64 ++ Basalt.leBytes 90#u64 ++ [1#u8, 192#u8, 42#u8]
/-- Supplies the bounded parsed execute request with nonce 1, expiry 90, metadata byte 192 and data
byte 42. -/
def executeParsed : ExecuteFields :=
  ⟨1#u64, 90#u64, 1#u8, Slice.from [192#u8] (by scalar_tac), [42#u8], by decide, rfl⟩

theorem execute_parse : readExecute executeFields = .ok executeParsed := by
  simp [readExecute, executeFields, List.append_assoc, Basalt.Shell.word_le, check,
    executeParsed, Bind.bind, Except.bind, pure, Except.pure]

/-- Requests outer account index zero as both writable and signer for the fixture invocation. -/
def metaValue : Meta := ⟨0#usize, true, true⟩
/-- Metadata byte 192 selects outer index zero, requesting writability and signer privilege among four outer accounts. -/
theorem meta_result : basalt_core.meta 192#u8 4#usize = .ok (.Ok metaValue) := by
  have hi : UScalar.cast .Usize (192#u8 &&& 63#u8) = 0#usize := by
    apply UScalar.eq_imp
    have hb : (192#u8 &&& 63#u8).bv = 0#8 := by decide
    simp only [UScalar.cast, UScalar.val, hb, BitVec.zeroExtend]
    simp
  simp [basalt_core.meta, metaValue, lift, hi]

theorem flag_result : meta_flags metaValue = .ok 3#u8 := by
  have shift : (1#u8 <<< 1#i32) = Aeneas.Std.Result.ok 2#u8 := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
      IScalar.toNat, IScalar.val, UScalarTy.numBits]
    rfl
  simp only [meta_flags, metaValue, UScalar.cast_fromBool, ite_true, lift, Aeneas.Std.bind_ok]
  change (do let i ← (1#u8 <<< 1#i32); pure (1#u8 ||| i)) = _
  rw [shift]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  change Aeneas.Std.Result.ok (1#u8 ||| 2#u8) = Aeneas.Std.Result.ok 3#u8
  congr 1

/-- Certifies parsing metadata byte 192 and converting it to writable-signer flag byte 3 for three
outer accounts. -/
def flagReads : FlagReads 4#usize [192#u8] :=
  .cons ⟨metaValue, meta_result, 3#u8, flag_result⟩ .nil

/-- Certifies that metadata byte 192 resolves to the fixture vault among the three outer references.
-/
def metaReads : MetaReads [vaultRef, receiptRef, targetRef, sponsorRef] 4#usize [192#u8] :=
  .cons ⟨metaValue, meta_result, vaultRef, by simp [metaValue]⟩ .nil

/-- Metadata byte 192 resolves to the stated writable/signer flags for a four-account outer list. -/
theorem flags_result : readFlags 4#usize [192#u8] = .ok flagReads := by
  simp only [readFlags, Basalt.Shell.decision_ok meta_result, Basalt.Shell.extracted_ok flag_result, Bind.bind,
    Except.bind, pure, Except.pure]
  rfl

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
/-- The four-account outer list resolves the concrete metadata byte to its vault reference. -/
theorem metas_result : resolveMetas [vaultRef, receiptRef, targetRef, sponsorRef] 4#usize [192#u8] = .ok metaReads := by
  simp only [resolveMetas, Basalt.Shell.decision_ok meta_result, Bind.bind, Except.bind]
  simp only [metaValue, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
  rfl

/-- Records execute's unchanged 100-lamport balance, nonce 2 and cleared plan head and expiry. -/
def executedVault : Vault := ⟨100#u64, 2#u64, true, Basalt.zeroHead, 0#u64⟩

theorem execute_core : execute plannedLoad.vault 1#u64 90#u64 90#u64 true = .ok (.Ok executedVault) := by
  have hn : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  simp [execute, live, next_nonce, Loaded.vault, plannedLoad, record, planned_balance,
    executedVault, lift, core.result.Result.Insts.CoreOpsTry.branch, hn]

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
/-- The four-role execution handler succeeds with the single writable/signing vault CPI entry and the stated stored ledger. -/
theorem execute_handler : ∃ x : Executed world identityCallee planned 90#u64
    vaultRef receiptRef targetRef sponsorRef [] executeFields,
    walletExecute world identityCallee identityOracle planned 90#u64
      vaultRef receiptRef targetRef sponsorRef [] executeFields (by decide) = .ok x ∧
    x.callMetas.entries = [⟨vaultRef, true, true⟩] ∧
    x.ledger = executeStored planned 1 x.stored := by
  obtain ⟨header, hh⟩ := Basalt.execute_header_total plannedLoad.scope (world.addr sponsorRef.idx) 1#u64 90#u64
    (world.addr targetRef.idx) 1#u8
  obtain ⟨⟨b, out⟩, ho, hb, _⟩ := Basalt.returns_of_spec
    (Basalt.encode_plan_spec (planned 1).data executedVault
      (by have h := (Basalt.decode_accepts_iff (planned 1).data).mp ⟨_, plannedLoad.decoded⟩
          rcases h.1 with h | h
          · have he := Basalt.decode_base_plan_zero _ _ h plannedLoad.decoded; cases he.1
          · exact h) rfl)
  cases hb
  have hl : load world planned vaultRef.idx = .ok plannedLoad := load_complete plannedLoad
  have hs : signed world (planned receiptRef.idx) plannedLoad.record.key
      (header.val ++ executeSuffix world flagReads metaReads ++ [42#u8]) = .ok true := planned_signature _
  have hu : uniform executeParsed.metas = .ok true := by
    apply (Basalt.uniform_true_iff _).mpr
    intro i j hi hj _
    have hi0 : i = 0 := by have : i < 1 := hi; omega
    have hj0 : j = 0 := by have : j < 1 := hj; omega
    subst i; subst j; rfl
  have ht : (planned targetRef.idx).executable = true := by
    simp [planned, Authorized.ledger, targetRef, vaultRef, entry, ledger, Fixture.initial, sponsorRef]
  have hp : world.addr targetRef.idx ≠ world.program := by decide
  have he : store (planned vaultRef.idx).data executedVault = .ok ⟨out, ho⟩ := Basalt.Shell.store_ok ho
  have hi : identityOracle call (executeStored planned 1 out) =
      .ok ⟨executeStored planned 1 out, rfl, identity_permitted _⟩ := by simp [identityOracle]
  have heldEq : held (executeStored planned 1 out 1).lamports
      (executeStored planned 1 out 1).lamports = .ok (.Ok ()) := by simp [held]
  simp only [walletExecute, Basalt.Shell.observe_of_ok execute_parse, Bind.bind, Except.bind]
  simp only [Basalt.Shell.extracted_ok hu, check, dite_eq_left rfl, dite_eq_left ht, dite_eq_left hp,
    Bind.bind, Except.bind, hl, Basalt.Shell.extracted_ok hh]
  have hw : vaultRef.writable = true := rfl
  simp only [_root_.dite_true, dite_eq_left hw, dite_eq_left (show sponsorRef.signer = true from rfl), Bind.bind, Except.bind]
  have hheader : execute_header plannedLoad.scope (world.addr sponsorRef.idx) executeParsed.nonce executeParsed.expiry
      (world.addr targetRef.idx) executeParsed.count = .ok header := hh
  simp only [Basalt.Shell.extracted_ok hheader, Bind.bind, Except.bind]
  have hmval : executeParsed.metas.val = [192#u8] := by simp [executeParsed]
  have hcount : [vaultRef, receiptRef, targetRef, sponsorRef].length#usize = 4#usize := rfl
  have hf : readFlags [vaultRef, receiptRef, targetRef, sponsorRef].length#usize executeParsed.metas.val =
      .ok flagReads := by
    with_unfolding_all exact flags_result
  have hmeta : resolveMetas [vaultRef, receiptRef, targetRef, sponsorRef]
      [vaultRef, receiptRef, targetRef, sponsorRef].length#usize executeParsed.metas.val = .ok metaReads := by
    with_unfolding_all exact metas_result
  simp only [hf, Basalt.Shell.observe_of_ok hmeta, Bind.bind, Except.bind]
  have hs' : signed world (planned receiptRef.idx) plannedLoad.record.key
      (header.val ++ executeSuffix world flagReads metaReads ++ executeParsed.data) = .ok true := hs
  simp only [Basalt.Shell.observe_of_ok hs', Bind.bind, Except.bind]
  have hc : execute plannedLoad.vault executeParsed.nonce executeParsed.expiry 90#u64 true =
      .ok (.Ok executedVault) := execute_core
  simp only [Basalt.Shell.decision_ok hc, Bind.bind, Except.bind]
  simp only [he, Bind.bind, Except.bind, Basalt.Shell.observe_of_ok hmeta]
  have hi' : identityOracle
      ⟨targetRef.idx, vaultRef.idx, plannedLoad.record.domain, plannedLoad.record.key,
        plannedLoad.record.bump, metaReads.entries, executeParsed.data⟩
      (executeStored planned vaultRef.idx out) =
      .ok ⟨executeStored planned 1 out, rfl, identity_permitted _⟩ := by
    simpa [call, metaReads, MetaReads.entries, metaValue, plannedLoad, record, executeParsed, targetRef, vaultRef] using hi
  simp only [hi', Bind.bind, Except.bind]
  have hheld : held (executeStored planned vaultRef.idx out vaultRef.idx).lamports
      (executeStored planned 1 out vaultRef.idx).lamports = .ok (.Ok ()) := heldEq
  simp only [Basalt.Shell.decision_ok hheld, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, rfl⟩

/-- For every callee and corresponding oracle, there exists Claimed for Cases.planned at slot 90
whose handler succeeds and whose raw claim dispatch with vault/recipient references returns its exit
ledger. -/
theorem claim_dispatch (c : Callee 6) (o : Oracle world c) :
    ∃ x : Claimed world planned 90#u64 vaultRef recipientRef,
      walletClaim world planned 90#u64 vaultRef recipientRef claimFields = .ok x ∧
      dispatch world c o planned 90#u64 [vaultRef, recipientRef] (3#u8 :: claimFields) = .ok x.ledger := by
  obtain ⟨x, h, _⟩ := claim_handler
  refine ⟨x, h, ?_⟩
  simp only [vaultRef, recipientRef] at h
  simp [dispatch, run, route, check, vaultRef, recipientRef, h,
    Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

/-- There exists Executed from Cases.planned at slot 90 under the permitted identity callee such
that raw execute succeeds and its invoked entries are exactly one writable/signing vault entry. -/
theorem execute_dispatch : ∃ x : Executed world identityCallee planned 90#u64
    vaultRef receiptRef targetRef sponsorRef [] executeFields,
    dispatch world identityCallee identityOracle planned 90#u64
      [vaultRef, receiptRef, targetRef, sponsorRef] (4#u8 :: executeFields) = .ok x.ledger ∧
    x.callMetas.entries = [⟨vaultRef, true, true⟩] := by
  obtain ⟨x, h, signer, _⟩ := execute_handler
  refine ⟨x, ?_, signer⟩
  simp only [vaultRef, receiptRef, targetRef, sponsorRef] at h
  simp [dispatch, run, route, check, vaultRef, receiptRef, targetRef, h,
    Success.ledger, Bind.bind, Except.bind, pure, Except.pure, sponsorRef]

/-- The accepted plan bytes concatenate the plan tag, scope, sponsor, nonce, expiry and head exactly. -/
theorem plan_preimage : plan.message.val = PLAN_TAG.val ++ Basalt.scopeBytes plan.loaded.scope ++ (world.addr sponsorRef.idx).val ++
    Basalt.leBytes plan.nonce ++ Basalt.leBytes plan.expiry ++ plan.head.val := by
  have h := Basalt.plan_message_bytes plan.loaded.scope (world.addr sponsorRef.idx) plan.nonce plan.expiry plan.head
  simpa only [plan.message_eq, WP.spec_ok] using h

theorem claim_preimage (x : Claimed world planned 90#u64 vaultRef recipientRef) :
    x.message.val = PAY_TAG.val ++ Basalt.scopeBytes x.loaded.scope ++
      (world.addr recipientRef.idx).val ++ Basalt.leBytes x.amount ++ Basalt.leBytes x.nonce ++
      Basalt.leBytes x.loaded.vault.expiry ++ x.next.val := by
  have h := Basalt.pay_message_bytes x.loaded.scope (world.addr recipientRef.idx)
    x.amount x.nonce x.loaded.vault.expiry x.next
  simpa only [x.message_eq, WP.spec_ok] using h

/-- The concrete execution header concatenates its tag, scope, signing sponsor, nonce, expiry, target and metadata count. -/
theorem execute_preimage (x : Executed world identityCallee planned 90#u64
    vaultRef receiptRef targetRef sponsorRef [] executeFields) :
    x.header.val = EXECUTE_TAG.val ++ Basalt.scopeBytes x.loaded.scope ++ (world.addr sponsorRef.idx).val ++
      Basalt.leBytes x.request.nonce ++ Basalt.leBytes x.request.expiry ++
      (world.addr targetRef.idx).val ++ [x.request.count] := by
  have h := Basalt.execute_header_bytes x.loaded.scope (world.addr sponsorRef.idx) x.request.nonce x.request.expiry
    (world.addr targetRef.idx) x.request.count
  simpa only [x.header_eq, WP.spec_ok] using h

end Basalt.Shell.Cases
