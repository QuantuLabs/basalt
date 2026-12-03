import Basalt.Shell
import Basalt.ShellAuth
import Basalt.ShellFixture
import Basalt.Uniform

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Cases

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Fixture (address domain key program addresses empty scope)

deriving instance DecidableEq for Record
deriving instance DecidableEq for Vault
deriving instance DecidableEq for Paid

def digest : Addr := address 9

def crypto : Crypto where
  sha256 := fun _ => digest
  start := fun _ _ _ _ _ => .ok AuthWitness.data
  step := fun _ _ => .error .argument
  proves := fun s _ b => decide (s.val = AuthWitness.data.val ∧ b = digest)
  binding := fun ctx msg =>
    if ctx.length ≤ 255 ∧ msg.length ≤ 256 then some digest else none
  slhVerify := fun _ ctx msg sig =>
    decide (ctx = WALLET_CONTEXT.val ∧ msg = digest.val ∧ sig = [7#u8])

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
    cases h
    simp [AuthWitness.data, Slice.length]
  step_length := by intros; contradiction
  binding_bytes := by intros; rfl

theorem sound : ReceiptSound crypto := by
  intro s k b _ hp
  have hb : s.val = AuthWitness.data.val ∧ b = digest := by simpa [crypto] using hp
  refine ⟨WALLET_CONTEXT.val, digest.val, [7#u8], ?_, ?_⟩
  · simp [crypto, hb.2]
  · simp [crypto]

def world : World 6 := { Fixture.world [] with crypto := crypto }
def vaultRef : Ref 6 := ⟨1, true, false⟩
def receiptRef : Ref 6 := ⟨4, false, false⟩
def recipientRef : Ref 6 := ⟨3, true, false⟩
def targetRef : Ref 6 := ⟨5, false, false⟩

def record (nonce : U64) (head : Addr) (expiry : U64) : Record :=
  ⟨domain, key, nonce, 255#u8, true, head, expiry⟩

def bytes (nonce : U64) (head : Addr) (expiry : U64) : Slice U8 :=
  Slice.from (MAGIC.val ++ domain.val ++ key.val ++ Basalt.leBytes nonce ++
    [255#u8] ++ head.val ++ Basalt.leBytes expiry) (by
      simp [Basalt.leBytes, BitVec.toLEBytes_length, MAGIC, domain, key, address]; scalar_tac)

def ledger (nonce : U64) (head : Addr) (expiry : U64) : Ledger 6 := fun i =>
  if i = 1 then ⟨program, 100#u64, bytes nonce head expiry, false⟩
  else if i = 4 then ⟨program, 10#u64, AuthWitness.data, false⟩
  else Fixture.initial i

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

private theorem word_readback (v : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes v) = v := by
  have bytes : (core.num.U64.to_le_bytes v).val.map U8.bv = v.bv.toLEBytes := by
    have le := core.num.U64.to_le_bytes.step_spec v
    simp only [lift, WP.spec_ok] at le
    rw [le, List.map_map]
    simp
  have value := core.num.U64.from_le_bytes.step_spec (core.num.U64.to_le_bytes v)
  simp only [lift, WP.spec_ok] at value
  have bits := congrArg BitVec.toNat value
  simp only [BitVec.toNat_cast] at bits
  rw [bytes, BitVec.fromLEBytes_toLEBytes (by decide : 64 % 8 = 0)] at bits
  exact UScalar.eq_imp _ _ bits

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
  have nr : r.nonce = 0#u64 := nv.trans (nb ▸ word_readback _)
  have er : r.expiry = 90#u64 := ev.trans (eb ▸ word_readback _)
  have same : r = record 0#u64 digest 90#u64 := by
    cases r
    simp_all [record]
  simpa only [same] using hr

def loaded : Loaded world entry 1 where
  record := record 0#u64 digest 90#u64
  owned := rfl
  nonExecutable := rfl
  decoded := entry_decode
  derived := by decide

theorem signed_accepts (msg : Bytes) : signed world (entry 4) key msg = .ok true := by
  simp [signed, world, Fixture.world, ledger, entry, crypto, fromOption, Bind.bind, Except.bind,
    pure, Except.pure]


def nextVault : Vault := ⟨100#u64, 1#u64, true, digest, 90#u64⟩
def authFields : Bytes := Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64 ++ digest.val

private theorem fixed_array (a : Array U8 size) : fixed size a.val = .ok a := by
  unfold fixed
  split
  · congr 1; apply Std.Array.ext; simp
  · rename_i h; exact False.elim (h a.property)

private theorem chunk_array (a : Array U8 size) (rest : Bytes) :
    chunk size (a.val ++ rest) = .ok (a, rest) := by
  have ht : (a.val ++ rest).take size.val = a.val := by simp [List.take_append, a.property]
  have hd : (a.val ++ rest).drop size.val = rest := by simp [List.drop_append, a.property]
  simp [chunk, ht, hd, fixed_array, Bind.bind, Except.bind, pure, Except.pure]

private theorem word_le (v : U64) (rest : Bytes) :
    Basalt.Shell.word (Basalt.leBytes v ++ rest) = .ok (v, rest) := by
  have le : (core.num.U64.to_le_bytes v).val = Basalt.leBytes v := by
    simp [core.num.U64.to_le_bytes, Basalt.leBytes]
  rw [← le]
  simp [Basalt.Shell.word, chunk_array, word_readback, Bind.bind, Except.bind, pure, Except.pure]

theorem auth_parse : planFields authFields = .ok (0#u64, 90#u64, digest) := by
  simp [authFields, planFields, List.append_assoc, word_le, fixed_array,
    Bind.bind, Except.bind, pure, Except.pure]

theorem auth_core : authorize loaded.vault 0#u64 90#u64 digest 90#u64 10#u64 true =
    .ok (.Ok nextVault) := by
  have hn : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hz : digest ≠ Basalt.zeroHead := by decide
  simp [authorize, live, next_nonce, loaded, Loaded.vault, entry, ledger, record,
    nextVault, lift, core.result.Result.Insts.CoreOpsTry.branch,
    Basalt.wallet_array_ne, hz, hn]

theorem auth_encoded : ∃ out, encode (entry 1).data nextVault = .ok (true, out) := by
  obtain ⟨⟨b, out⟩, enc, hb, _⟩ := Basalt.returns_of_spec
    (Basalt.encode_plan_spec (entry 1).data nextVault (by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]) rfl)
  cases hb
  exact ⟨out, enc⟩

private theorem observe_ok {m : Res α} {a : α} (h : m = .ok a) :
    observe m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem extracted_ok {m : Aeneas.Std.Result α} {a : α} (h : m = .ok a) :
    extracted m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem decision_ok {m : Aeneas.Std.Result (core.result.Result α Refusal)} {a : α}
    (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem store_ok {s out : Slice U8} {v : Vault} (h : encode s v = .ok (true, out)) :
    store s v = .ok ⟨out, h⟩ := by
  simp only [store, extracted_ok h, Bind.bind, Except.bind]
  rfl

theorem authorize_handler : ∃ x : Authorized world entry 90#u64 vaultRef receiptRef,
    walletAuthorize world entry 90#u64 vaultRef receiptRef authFields = .ok x ∧
    x.loaded = loaded ∧ x.next = nextVault := by
  obtain ⟨msg, hm⟩ := Basalt.plan_message_total loaded.scope 0#u64 90#u64 digest
  obtain ⟨out, ho⟩ := auth_encoded
  have hs : signed world (entry receiptRef.idx) loaded.record.key msg.val = .ok true :=
    signed_accepts _
  unfold walletAuthorize
  simp only [observe_ok auth_parse, Bind.bind, Except.bind]
  simp only [vaultRef, check, ↓reduceDIte, Bind.bind, Except.bind]
  simp only [load_complete loaded, Bind.bind, Except.bind]
  simp only [extracted_ok hm, Bind.bind, Except.bind]
  simp only [observe_ok hs, Bind.bind, Except.bind]
  have hc : authorize loaded.vault 0#u64 90#u64 digest 90#u64 (world.rent 121) true =
      .ok (.Ok nextVault) := auth_core
  simp only [decision_ok hc, Bind.bind, Except.bind]
  have ha : storeInput (entry 1).data true nextVault = (entry 1).data := by
    simp [storeInput, growData, nextVault, show (entry 1).data.length = 121 from by simp [entry, ledger, bytes, Slice.length, MAGIC, domain, key, digest, address, Basalt.leBytes, core.num.U64.to_le_bytes, List.take_append, List.drop_append, BitVec.toLEBytes_length]]
  have hoe : encode (storeInput (entry 1).data true nextVault) nextVault = .ok (true, out) := by
    rw [ha]; exact ho
  simp only [store_ok hoe, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, rfl⟩

noncomputable def plan : Authorized world entry 90#u64 vaultRef receiptRef :=
  Classical.choose authorize_handler

theorem plan_handler : walletAuthorize world entry 90#u64 vaultRef receiptRef authFields = .ok plan :=
  (Classical.choose_spec authorize_handler).1

theorem plan_loaded : plan.loaded = loaded := (Classical.choose_spec authorize_handler).2.1
theorem plan_next : plan.next = nextVault := (Classical.choose_spec authorize_handler).2.2

noncomputable def planned : Ledger 6 := plan.ledger

noncomputable def plannedLoad : Loaded world planned 1 where
  record := record 1#u64 digest 90#u64
  owned := by simp [planned, Authorized.ledger, vaultRef]; exact loaded.owned
  nonExecutable := by simp [planned, Authorized.ledger, vaultRef]; exact loaded.nonExecutable
  decoded := by
    have h := plan.decoded
    rw [plan_loaded, plan_next] at h
    exact h
  derived := by decide

theorem planned_balance : (planned 1).lamports = 100#u64 := plan.balances 1

theorem planned_signature (msg : Bytes) : signed world (planned 4) key msg = .ok true := by
  have same : planned 4 = entry 4 := by simp [planned, Authorized.ledger, vaultRef]
  rw [same]
  exact signed_accepts _

theorem planned_nonempty : plannedLoad.vault.head ≠ Basalt.zeroHead ∧
    plannedLoad.vault.expiry = 90#u64 ∧ plannedLoad.vault.nonce = 1#u64 := by
  exact ⟨by decide, rfl, rfl⟩

def claimFields : Bytes := Basalt.leBytes 3#u64 ++ Basalt.leBytes 1#u64 ++ Basalt.zeroHead.val

theorem claim_parse : planFields claimFields = .ok (3#u64, 1#u64, Basalt.zeroHead) := by
  simp only [claimFields, planFields, List.append_assoc, word_le, fixed_array,
    Bind.bind, Except.bind, pure, Except.pure]

def paid : Paid := ⟨⟨97#u64, 2#u64, true, Basalt.zeroHead, 0#u64⟩, 43#u64⟩

theorem claim_core : claim plannedLoad.vault
    (paymentAt world planned vaultRef recipientRef 3#u64 1#u64) Basalt.zeroHead 90#u64 digest =
    .ok (.Ok paid) := by
  have hn : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  have hd : U64.checked_sub 100#u64 3#u64 = some 97#u64 := by decide
  have hc : U64.checked_add 40#u64 3#u64 = some 43#u64 := by decide
  have hz : digest ≠ Basalt.zeroHead := by decide
  have recipient : (planned 3).lamports = 40#u64 := by
    simp [planned, Authorized.ledger, vaultRef, entry, ledger, Fixture.initial]
  simp [claim, live, settle, next_nonce, paymentAt, Loaded.vault, plannedLoad, record,
    planned_balance, recipient, world, Fixture.world, vaultRef, recipientRef,
    paid, lift, core.result.Result.Insts.CoreOpsTry.branch,
    Basalt.wallet_array_eq, Basalt.wallet_array_ne, hz, hn, hd, hc]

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
    simp [vaultRef, recipientRef, planned, Authorized.ledger, entry, ledger, Fixture.initial]
  have hl : load world planned vaultRef.idx = .ok plannedLoad := load_complete plannedLoad
  have he : store (planned vaultRef.idx).data paid.vault = .ok ⟨out, ho⟩ := store_ok ho
  simp only [walletClaim, observe_ok claim_parse, Bind.bind, Except.bind,
    check, dite_eq_left writable, hl, extracted_ok hm,
    decision_ok hc, he]
  exact ⟨_, rfl, rfl⟩


theorem authorize_dispatch (c : Callee 6) (o : Oracle world c) :
    dispatch world c o entry 90#u64 [vaultRef, receiptRef] (2#u8 :: authFields) = .ok planned := by
  have hh := plan_handler
  simp only [vaultRef, receiptRef] at hh
  simp [dispatch, run, route, check, vaultRef, receiptRef, hh,
    planned, Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

theorem malformed_dispatch (c : Callee 6) (o : Oracle world c) :
    dispatch world c o planned 90#u64 [vaultRef, receiptRef, targetRef] [4#u8] = .error .instruction := by
  simp [dispatch, run, route, check, vaultRef, receiptRef, targetRef,
    walletExecute, readExecute, Basalt.Shell.word, chunk, fixed, observe,
    Bind.bind, Except.bind, pure, Except.pure]

theorem malformed_rollback (c : Callee 6) (o : Oracle world c) :
    commit planned (dispatch world c o planned 90#u64 [vaultRef, receiptRef, targetRef] [4#u8]) = planned :=
  refusal_unchanged _ _ _ _ _ _ _ _ (malformed_dispatch c o)


def call : Call 6 := ⟨5, 1, domain, key, 255#u8, [⟨vaultRef, true, true⟩], [42#u8]⟩
def identityCallee : Callee 6 := fun _ before after => after = before

theorem identity_permitted (before : Ledger 6) : Permitted world call before before where
  privileges := by simp [Call.privileges, call, vaultRef]
  pda := by decide
  untouched := by intros; rfl
  foreign := by intros; exact ⟨rfl, rfl, Nat.le_refl _⟩
  reassigned := by intros i h; exact False.elim (h rfl)
  executable := by intros; rfl
  conserved := rfl

deriving instance DecidableEq for CallEntry
deriving instance DecidableEq for Call

def identityOracle : Oracle world identityCallee := fun c before =>
  if h : c = call then .ok ⟨before, rfl, h ▸ identity_permitted before⟩ else .error .runtime

def executeFields : Bytes := Basalt.leBytes 1#u64 ++ Basalt.leBytes 90#u64 ++ [1#u8, 192#u8, 42#u8]
def executeParsed : ExecuteFields :=
  ⟨1#u64, 90#u64, 1#u8, Slice.from [192#u8] (by scalar_tac), [42#u8], by decide, rfl⟩

theorem execute_parse : readExecute executeFields = .ok executeParsed := by
  simp [readExecute, executeFields, List.append_assoc, word_le, check,
    executeParsed, Bind.bind, Except.bind, pure, Except.pure]

def metaValue : Meta := ⟨0#usize, true, true⟩
theorem meta_result : basalt_core.meta 192#u8 3#usize = .ok (.Ok metaValue) := by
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

def flagReads : FlagReads 3#usize [192#u8] :=
  .cons ⟨metaValue, meta_result, 3#u8, flag_result⟩ .nil

def metaReads : MetaReads [vaultRef, receiptRef, targetRef] 3#usize [192#u8] :=
  .cons ⟨metaValue, meta_result, vaultRef, by simp [metaValue]⟩ .nil

theorem flags_result : readFlags 3#usize [192#u8] = .ok flagReads := by
  simp only [readFlags, decision_ok meta_result, extracted_ok flag_result, Bind.bind,
    Except.bind, pure, Except.pure]
  rfl

theorem metas_result : resolveMetas [vaultRef, receiptRef, targetRef] 3#usize [192#u8] = .ok metaReads := by
  simp only [resolveMetas, decision_ok meta_result, Bind.bind, Except.bind]
  simp only [metaValue, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
  rfl

def executedVault : Vault := ⟨100#u64, 2#u64, true, Basalt.zeroHead, 0#u64⟩

theorem execute_core : execute plannedLoad.vault 1#u64 90#u64 90#u64 true = .ok (.Ok executedVault) := by
  have hn : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  simp [execute, live, next_nonce, Loaded.vault, plannedLoad, record, planned_balance,
    executedVault, lift, core.result.Result.Insts.CoreOpsTry.branch, hn]

theorem execute_handler : ∃ x : Executed world identityCallee planned 90#u64
    vaultRef receiptRef targetRef [] executeFields,
    walletExecute world identityCallee identityOracle planned 90#u64
      vaultRef receiptRef targetRef [] executeFields (by decide) = .ok x ∧
    x.callMetas.entries = [⟨vaultRef, true, true⟩] ∧
    x.ledger = executeStored planned 1 x.stored := by
  obtain ⟨header, hh⟩ := Basalt.execute_header_total plannedLoad.scope 1#u64 90#u64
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
    simp [planned, Authorized.ledger, targetRef, vaultRef, entry, ledger, Fixture.initial]
  have hp : world.addr targetRef.idx ≠ world.program := by decide
  have he : store (planned vaultRef.idx).data executedVault = .ok ⟨out, ho⟩ := store_ok ho
  have hi : identityOracle call (executeStored planned 1 out) =
      .ok ⟨executeStored planned 1 out, rfl, identity_permitted _⟩ := by simp [identityOracle]
  have heldEq : held (executeStored planned 1 out 1).lamports
      (executeStored planned 1 out 1).lamports = .ok (.Ok ()) := by simp [held]
  simp only [walletExecute, observe_ok execute_parse, Bind.bind, Except.bind]
  simp only [extracted_ok hu, check, dite_eq_left rfl, dite_eq_left ht, dite_eq_left hp,
    Bind.bind, Except.bind, hl, extracted_ok hh]
  have hw : vaultRef.writable = true := rfl
  simp only [_root_.dite_true, dite_eq_left hw, Bind.bind, Except.bind]
  have hheader : execute_header plannedLoad.scope executeParsed.nonce executeParsed.expiry
      (world.addr targetRef.idx) executeParsed.count = .ok header := hh
  simp only [extracted_ok hheader, Bind.bind, Except.bind]
  have hmval : executeParsed.metas.val = [192#u8] := by simp [executeParsed]
  have hcount : [vaultRef, receiptRef, targetRef].length#usize = 3#usize := rfl
  have hf : readFlags [vaultRef, receiptRef, targetRef].length#usize executeParsed.metas.val =
      .ok flagReads := by
    with_unfolding_all exact flags_result
  have hmeta : resolveMetas [vaultRef, receiptRef, targetRef]
      [vaultRef, receiptRef, targetRef].length#usize executeParsed.metas.val = .ok metaReads := by
    with_unfolding_all exact metas_result
  simp only [hf, observe_ok hmeta, Bind.bind, Except.bind]
  have hs' : signed world (planned receiptRef.idx) plannedLoad.record.key
      (header.val ++ executeSuffix world flagReads metaReads ++ executeParsed.data) = .ok true := hs
  simp only [observe_ok hs', Bind.bind, Except.bind]
  have hc : execute plannedLoad.vault executeParsed.nonce executeParsed.expiry 90#u64 true =
      .ok (.Ok executedVault) := execute_core
  simp only [decision_ok hc, Bind.bind, Except.bind]
  simp only [he, Bind.bind, Except.bind, observe_ok hmeta]
  have hi' : identityOracle
      ⟨targetRef.idx, vaultRef.idx, plannedLoad.record.domain, plannedLoad.record.key,
        plannedLoad.record.bump, metaReads.entries, executeParsed.data⟩
      (executeStored planned vaultRef.idx out) =
      .ok ⟨executeStored planned 1 out, rfl, identity_permitted _⟩ := by
    simpa [call, metaReads, MetaReads.entries, metaValue, plannedLoad, record, executeParsed, targetRef, vaultRef] using hi
  simp only [hi', Bind.bind, Except.bind]
  have hheld : held (executeStored planned vaultRef.idx out vaultRef.idx).lamports
      (executeStored planned 1 out vaultRef.idx).lamports = .ok (.Ok ()) := heldEq
  simp only [decision_ok hheld, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, rfl⟩


theorem claim_dispatch (c : Callee 6) (o : Oracle world c) :
    ∃ x : Claimed world planned 90#u64 vaultRef recipientRef,
      walletClaim world planned 90#u64 vaultRef recipientRef claimFields = .ok x ∧
      dispatch world c o planned 90#u64 [vaultRef, recipientRef] (3#u8 :: claimFields) = .ok x.ledger := by
  obtain ⟨x, h, _⟩ := claim_handler
  refine ⟨x, h, ?_⟩
  simp only [vaultRef, recipientRef] at h
  simp [dispatch, run, route, check, vaultRef, recipientRef, h,
    Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

theorem execute_dispatch : ∃ x : Executed world identityCallee planned 90#u64
    vaultRef receiptRef targetRef [] executeFields,
    dispatch world identityCallee identityOracle planned 90#u64
      [vaultRef, receiptRef, targetRef] (4#u8 :: executeFields) = .ok x.ledger ∧
    x.callMetas.entries = [⟨vaultRef, true, true⟩] := by
  obtain ⟨x, h, signer, _⟩ := execute_handler
  refine ⟨x, ?_, signer⟩
  simp only [vaultRef, receiptRef, targetRef] at h
  simp [dispatch, run, route, check, vaultRef, receiptRef, targetRef, h,
    Success.ledger, Bind.bind, Except.bind, pure, Except.pure]

theorem plan_preimage : plan.message.val = PLAN_TAG.val ++ Basalt.scopeBytes plan.loaded.scope ++
    Basalt.leBytes plan.nonce ++ Basalt.leBytes plan.expiry ++ plan.head.val := by
  have h := Basalt.plan_message_bytes plan.loaded.scope plan.nonce plan.expiry plan.head
  simpa only [plan.message_eq, WP.spec_ok] using h

theorem claim_preimage (x : Claimed world planned 90#u64 vaultRef recipientRef) :
    x.message.val = PAY_TAG.val ++ Basalt.scopeBytes x.loaded.scope ++
      (world.addr recipientRef.idx).val ++ Basalt.leBytes x.amount ++ Basalt.leBytes x.nonce ++
      Basalt.leBytes x.loaded.vault.expiry ++ x.next.val := by
  have h := Basalt.pay_message_bytes x.loaded.scope (world.addr recipientRef.idx)
    x.amount x.nonce x.loaded.vault.expiry x.next
  simpa only [x.message_eq, WP.spec_ok] using h

theorem execute_preimage (x : Executed world identityCallee planned 90#u64
    vaultRef receiptRef targetRef [] executeFields) :
    x.header.val = EXECUTE_TAG.val ++ Basalt.scopeBytes x.loaded.scope ++
      Basalt.leBytes x.request.nonce ++ Basalt.leBytes x.request.expiry ++
      (world.addr targetRef.idx).val ++ [x.request.count] := by
  have h := Basalt.execute_header_bytes x.loaded.scope x.request.nonce x.request.expiry
    (world.addr targetRef.idx) x.request.count
  simpa only [x.header_eq, WP.spec_ok] using h

end Basalt.Shell.Cases





