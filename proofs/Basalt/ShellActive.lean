import Basalt.ShellCases
import Basalt.ShellIsolation
import Basalt.ShellNomInit

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Active

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Fixture (address domain key program initial empty sponsorRef vaultRef systemRef receiptRef
  initializedLedger initializeData seedArray headArray)

def addresses (i : Fin 6) : Addr :=
  if i = 4 then Cases.digest else Fixture.addresses i

def world : World 6 := { Fixture.world [] with
  addr := addresses
  distinct := by decide
  program_distinct := by decide
  crypto := Cases.crypto }

theorem layout : ReceiptLayout world.crypto := Cases.layout

theorem sound : ReceiptSound world.crypto := Cases.sound

def callee : Callee 6 := Fixture.unchangedCallee

def oracle : Oracle world callee := fun _ _ => .error .runtime

theorem initial_reachable : Reachable world callee initial := by
  let l : Ledger 6 := put initial 4 ⟨systemId, 10#u64, empty, false⟩
  have genesis : Reachable world callee l := by
    apply Reachable.genesis
    intro i
    fin_cases i <;> simp [l, put, initial, world, Fixture.world] <;> decide
  let a : SystemAllocation world l 4 :=
    ⟨by simp [l, empty, Slice.length], 93#usize, program⟩
  have allocated : a.ledger = initial := by
    funext i
    by_cases same : i = 4
    · subst i; rfl
    · simp [SystemAllocation.ledger, a, l, same]
  rw [← allocated]
  exact Reachable.system genesis a

theorem initialize_dispatch :
    dispatch world callee oracle initial 90#u64
      [sponsorRef, vaultRef, systemRef] initializeData = .ok initializedLedger := by
  have topup : UScalar.saturating_sub 10#u64 100#u64 = 0#u64 := by decide
  have nzD : domain ≠ systemId := by decide
  have nzK : key ≠ systemId := by decide
  change (do
    let x ← «initialize» world initial sponsorRef vaultRef systemRef (domain.val ++ key.val)
    pure x.ledger) = .ok initializedLedger
  unfold «initialize»
  rw [Fixture.observe_of_ok Fixture.initialize_fields]
  dsimp only [Bind.bind, Except.bind]
  simp [observe, check, world, Fixture.world, addresses, sponsorRef, vaultRef, systemRef,
    empty, Slice.length, nzD, nzK, fromOption, topup, initTransfer, initAllocate, initAssign,
    Success.ledger, Initialized.ledger, Initialized.payerCell, Initialized.vaultCell,
    initializedLedger, Bind.bind, Except.bind, pure, Except.pure]
  change put (put initial 0 (initial 0)) 1 _ = put initial 1 _
  congr 1
  exact Function.update_eq_self ..

def beginFields : Bytes := Fixture.seed ++ key.val ++ Fixture.head ++
  (15#u8 :: (WALLET_CONTEXT.val ++ Cases.digest.val))

def beginParsed : ReceiptBeginFields :=
  ⟨seedArray, key, headArray, WALLET_CONTEXT.val, Cases.digest.val⟩

theorem begin_parse : parseReceiptBegin beginFields = .ok beginParsed := by
  have sd : seedArray.val = Fixture.seed := by simp [seedArray]
  have hd : headArray.val = Fixture.head := by simp [headArray]
  unfold beginFields
  rw [← sd, ← hd]
  simp only [List.append_assoc]
  simp [parseReceiptBegin, Fixture.chunk_array, check, List.take_append, List.drop_append,
    beginParsed, Cases.digest, address, Bind.bind, Except.bind, pure, Except.pure]

def begunLedger : Ledger 6 :=
  put initializedLedger 4 {initial 4 with data := AuthWitness.data}

def sponsorChecks : SponsoredReceipt world initializedLedger sponsorRef receiptRef seedArray where
  signer := rfl
  writable := rfl
  owner := rfl
  length := by decide
  nonexec := rfl
  derived := rfl

theorem begin_dispatch :
    dispatch world callee oracle initializedLedger 90#u64 [sponsorRef, receiptRef]
      (5#u8 :: beginFields) = .ok begunLedger := by
  have checks : sponsoredReceipt world initializedLedger sponsorRef receiptRef seedArray =
      .ok sponsorChecks := by
    have ha := And.intro sponsorChecks.owner
      (And.intro sponsorChecks.length sponsorChecks.nonexec)
    simp only [sponsoredReceipt, check, dite_eq_left sponsorChecks.signer,
      dite_eq_left sponsorChecks.writable, dite_eq_left ha,
      dite_eq_left sponsorChecks.derived, Bind.bind, Except.bind, pure, Except.pure]
  have st : world.crypto.start (initializedLedger receiptRef.idx).data beginParsed.key
      beginParsed.context beginParsed.message beginParsed.head.val = .ok AuthWitness.data := rfl
  let q := ReceiptChange.begin beginFields beginParsed begin_parse sponsorChecks AuthWitness.data st
  have handler : beginReceipt world initializedLedger sponsorRef receiptRef beginFields = .ok q := by
    simp only [beginReceipt, Fixture.observe_of_ok begin_parse, Bind.bind, Except.bind]
    have chk : sponsoredReceipt world initializedLedger sponsorRef receiptRef beginParsed.seed =
        .ok sponsorChecks := checks
    rw [chk]
    simp only [Fixture.observe_of_ok st, Except.bind, pure, Except.pure, q]
  have raw : dispatch world callee oracle initializedLedger 90#u64 [sponsorRef, receiptRef]
      (5#u8 :: beginFields) = .ok q.ledger := by
    simp only [sponsorRef, receiptRef] at handler
    simp [dispatch, run, route, check, sponsorRef, receiptRef, handler, Success.ledger,
      Bind.bind, Except.bind, pure, Except.pure]
  change _ = (Except.ok (ε := Err)
    (put initializedLedger 4 {initializedLedger 4 with data := AuthWitness.data})) at raw
  have cell : initializedLedger 4 = initial 4 := by simp [initializedLedger]
  rw [cell] at raw
  exact raw

def baseRecord : Record :=
  ⟨domain, key, 0#u64, 255#u8, false, Basalt.zeroHead, 0#u64⟩

def loaded : Loaded world begunLedger 1 where
  record := baseRecord
  owned := rfl
  nonExecutable := rfl
  decoded := initialized_decode domain key 255#u8
  derived := by decide

theorem fresh_vault : (begunLedger 1).data.length = 81 :=
  initialData_length domain key 255#u8

theorem signed_accepts (msg : Bytes) :
    signed world (begunLedger 4) key msg = .ok true := by
  simp [signed, world, Fixture.world, begunLedger, Cases.crypto, fromOption,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem extracted_ok {m : Aeneas.Std.Result α} {a : α} (h : m = .ok a) :
    extracted m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem decision_ok {m : Aeneas.Std.Result (core.result.Result α Refusal)} {a : α}
    (h : m = .ok (.Ok a)) : decision m = .ok ⟨a, h⟩ := by cases h; rfl

private theorem store_ok {s out : Slice U8} {v : Vault} (h : encode s v = .ok (true, out)) :
    store s v = .ok ⟨out, h⟩ := by
  simp only [store, extracted_ok h, Bind.bind, Except.bind]
  rfl

theorem auth_core : authorize loaded.vault 0#u64 90#u64 Cases.digest 90#u64 10#u64 true =
    .ok (.Ok Cases.nextVault) := by
  have hn : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hz : Cases.digest ≠ Basalt.zeroHead := by decide
  simp [authorize, live, next_nonce, loaded, Loaded.vault, begunLedger, initializedLedger,
    baseRecord, Cases.nextVault, lift, core.result.Result.Insts.CoreOpsTry.branch,
    Basalt.wallet_array_ne, hz, hn, initial]

theorem authorize_handler : ∃ x : Authorized world begunLedger 90#u64 vaultRef receiptRef,
    walletAuthorize world begunLedger 90#u64 vaultRef receiptRef Cases.authFields = .ok x ∧
    x.loaded = loaded ∧ x.next = Cases.nextVault ∧
    x.nonce = 0#u64 ∧ x.expiry = 90#u64 ∧ x.head = Cases.digest := by
  obtain ⟨msg, hm⟩ := Basalt.plan_message_total loaded.scope 0#u64 90#u64 Cases.digest
  have grown := grown_decode (begunLedger 1).data baseRecord fresh_vault loaded.decoded
  have base : Basalt.WalletBaseInvariant Cases.nextVault := by
    intro h
    simp [Cases.nextVault] at h
  obtain ⟨out, ho, _⟩ := Basalt.vault_roundtrip_written
    (growData (begunLedger 1).data) Cases.nextVault _ grown
    (by simp [growData_length, fresh_vault, Cases.nextVault]) base
  have hs : signed world (begunLedger receiptRef.idx) loaded.record.key msg.val = .ok true :=
    signed_accepts _
  unfold walletAuthorize
  simp only [Fixture.observe_of_ok Cases.auth_parse, Bind.bind, Except.bind]
  simp only [vaultRef, check, ↓reduceDIte, Bind.bind, Except.bind]
  simp only [load_complete loaded, Bind.bind, Except.bind]
  simp only [extracted_ok hm, Bind.bind, Except.bind]
  simp only [Fixture.observe_of_ok hs, Bind.bind, Except.bind]
  have hc : authorize loaded.vault 0#u64 90#u64 Cases.digest 90#u64 (world.rent 121) true =
      .ok (.Ok Cases.nextVault) := auth_core
  simp only [decision_ok hc, Bind.bind, Except.bind]
  have input : storeInput (begunLedger 1).data true Cases.nextVault =
      growData (begunLedger 1).data := by simp [storeInput, Cases.nextVault]
  have encoded : encode (storeInput (begunLedger 1).data true Cases.nextVault) Cases.nextVault =
      .ok (true, out) := by rw [input]; exact ho
  simp only [store_ok encoded, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def plan : Authorized world begunLedger 90#u64 vaultRef receiptRef :=
  Classical.choose authorize_handler

theorem plan_handler :
    walletAuthorize world begunLedger 90#u64 vaultRef receiptRef Cases.authFields = .ok plan :=
  (Classical.choose_spec authorize_handler).1

theorem plan_loaded : plan.loaded = loaded := (Classical.choose_spec authorize_handler).2.1

theorem plan_next : plan.next = Cases.nextVault := (Classical.choose_spec authorize_handler).2.2.1

theorem plan_request : plan.nonce = 0#u64 ∧ plan.expiry = 90#u64 ∧ plan.head = Cases.digest :=
  (Classical.choose_spec authorize_handler).2.2.2

theorem exact_plan_message :
    plan_message Fixture.scope 0#u64 90#u64 Cases.digest = .ok plan.message := by
  have h := plan.message_eq
  rw [plan_loaded, plan_request.1, plan_request.2.1, plan_request.2.2] at h
  exact h

noncomputable def planned : Ledger 6 := plan.ledger

theorem authorize_dispatch :
    dispatch world callee oracle begunLedger 90#u64 [vaultRef, receiptRef]
      (2#u8 :: Cases.authFields) = .ok planned := by
  have hh := plan_handler
  simp only [vaultRef, receiptRef] at hh
  simp [dispatch, run, route, check, vaultRef, receiptRef, hh, planned, Success.ledger,
    Bind.bind, Except.bind, pure, Except.pure]

theorem planned_reachable : Reachable world callee planned := by
  have hi := Reachable.dispatch initial_reachable oracle 90#u64
    [sponsorRef, vaultRef, systemRef] initializeData
  rw [initialize_dispatch] at hi
  have hb := Reachable.dispatch hi oracle 90#u64 [sponsorRef, receiptRef] (5#u8 :: beginFields)
  change Reachable world callee (commit initializedLedger
    (dispatch world callee oracle initializedLedger 90#u64 _ _)) at hb
  rw [begin_dispatch] at hb
  have hp := Reachable.dispatch hb oracle 90#u64 [vaultRef, receiptRef] (2#u8 :: Cases.authFields)
  change Reachable world callee (commit begunLedger
    (dispatch world callee oracle begunLedger 90#u64 _ _)) at hp
  rw [authorize_dispatch] at hp
  exact hp

theorem planned_readback :
    decode (planned 1).data = .ok (some (Cases.record 1#u64 Cases.digest 90#u64)) := by
  have h := plan.decoded
  rw [plan_loaded, plan_next] at h
  exact h

theorem planned_length : (planned 1).data.length = 121 := by
  have encoded : encode (storeInput (begunLedger 1).data true plan.next) plan.next =
      .ok (true, plan.data) := plan.encode_eq
  have read := store_readback (begunLedger 1).data plan.data plan.loaded.record plan.next true
    plan.loaded.decoded encoded
    (Basalt.wallet_authorize_base _ _ _ _ _ _ _ _ plan.decision_eq)
  change plan.data.length = 121
  simpa only [plan_next, Cases.nextVault, Bool.true_and, fresh_vault, ite_true] using read.2

theorem plan_preimage : plan.message.val = PLAN_TAG.val ++ Basalt.scopeBytes Fixture.scope ++
    Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64 ++ Cases.digest.val := by
  have h := Basalt.plan_message_bytes Fixture.scope 0#u64 90#u64 Cases.digest
  simpa only [exact_plan_message, WP.spec_ok] using h

theorem begin_plan_digest : beginParsed.context = WALLET_CONTEXT.val ∧
    beginParsed.message = (world.crypto.sha256 plan.message.val).val := ⟨rfl, rfl⟩

theorem planned_nonempty : Cases.digest ≠ Basalt.zeroHead ∧
    (Cases.record 1#u64 Cases.digest 90#u64).head = Cases.digest ∧
    (Cases.record 1#u64 Cases.digest 90#u64).expiry = 90#u64 ∧
    (Cases.record 1#u64 Cases.digest 90#u64).nonce = 1#u64 := by decide

theorem malformed_dispatch :
    dispatch world callee oracle planned 90#u64 [vaultRef, receiptRef, Cases.targetRef]
      [4#u8] = .error .instruction := by
  simp [dispatch, run, route, check, vaultRef, receiptRef, Cases.targetRef,
    walletExecute, readExecute, Basalt.Shell.word, chunk, fixed, observe,
    Bind.bind, Except.bind, pure, Except.pure]

theorem malformed_rollback :
    commit planned (dispatch world callee oracle planned 90#u64
      [vaultRef, receiptRef, Cases.targetRef] [4#u8]) = planned :=
  refusal_unchanged _ _ _ _ _ _ _ _ malformed_dispatch

theorem reachable_nonempty_refusal : ∃ l : Ledger 6,
    Reachable world callee l ∧
    decode (l 1).data = .ok (some (Cases.record 1#u64 Cases.digest 90#u64)) ∧
    Cases.digest ≠ Basalt.zeroHead ∧
    (l 1).data.length = 121 ∧
    dispatch world callee oracle l 90#u64 [vaultRef, receiptRef, Cases.targetRef]
      [4#u8] = .error .instruction ∧
    commit l (dispatch world callee oracle l 90#u64
      [vaultRef, receiptRef, Cases.targetRef] [4#u8]) = l :=
  ⟨planned, planned_reachable, planned_readback, planned_nonempty.1, planned_length,
    malformed_dispatch, malformed_rollback⟩

/-- Two distinct signing sponsors select the same receipt under the fixture's constant hash. -/
theorem sponsor_collision_witness :
    let other : Ref 6 := ⟨3, true, true⟩
    Nonempty (SponsoredReceipt world initializedLedger other receiptRef seedArray) ∧
    HashCollision world.crypto ((world.addr sponsorRef.idx).val ++ seedArray.val ++ world.program.val)
      ((world.addr other.idx).val ++ seedArray.val ++ world.program.val) := by
  intro other
  let second : SponsoredReceipt world initializedLedger other receiptRef seedArray :=
    ⟨rfl, rfl, sponsorChecks.owner, sponsorChecks.length, sponsorChecks.nonexec, rfl⟩
  exact ⟨⟨second⟩, sponsors_share_only_collision sponsorChecks second (.inl (by decide))⟩

end Basalt.Shell.Active
