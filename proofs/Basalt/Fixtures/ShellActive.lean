/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Fixtures.ShellCases
import Basalt.ShellIsolation
import Basalt.Fixtures.ShellNomInit

/-! # Reachable active-plan refusal example

Constructs a reachable extended vault with an installed nonzero plan and shows that malformed
execute data is refused without changing its ledger. Uses explicit test cryptography and also
exhibits the sponsored-address collision boundary.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell.Active

set_option backward.isDefEq.respectTransparency false

open Fixture (address domain key program initial empty sponsorRef vaultRef systemRef receiptRef
  initializedLedger initializeData seedArray headArray)

/-- Assigns the six active-plan fixture accounts distinct addresses, including the derived
sponsored-receipt address. -/
def addresses (i : Fin 6) : Addr :=
  if i = 4 then Cases.digest else Fixture.addresses i

/-- Provides the active-plan fixture's six-account world with test cryptography and its enrollment
PDA rules. -/
def world : World 6 := { Fixture.world [] with
  addr := addresses
  distinct := by decide
  program_distinct := by decide
  crypto := Cases.crypto }

theorem layout : ReceiptLayout world.crypto := Cases.layout

theorem sound : ReceiptSound world.crypto := Cases.sound

/-- Permits only invocations that leave the active-plan fixture ledger unchanged. -/
def callee : Callee 6 := Fixture.unchangedCallee

/-- Refuses every invocation because the active-plan refusal journey requires no successful CPI. -/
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

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
/-- Raw initialization with payer, vault and System roles produces the concrete initialized ledger. -/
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
  rw [Basalt.Shell.observe_of_ok Fixture.initialize_fields]
  dsimp only [Bind.bind, Except.bind]
  simp [observe, check, World.rent, world, Fixture.world, addresses, sponsorRef, vaultRef, systemRef,
    empty, Slice.length, nzD, nzK, fromOption, topup, initTransfer, initAllocate, initAssign,
    Success.ledger, Initialized.ledger, Initialized.payerCell, Initialized.vaultCell,
    initializedLedger, Bind.bind, Except.bind, pure, Except.pure]
  change put (put initial 0 (initial 0)) 1 _ = put initial 1 _
  congr 1
  exact Function.update_eq_self ..

/-- Encodes the fixture seed, key and signature head with the wallet context and raw-opcode digest
for receipt begin. -/
def beginFields : Bytes := Fixture.seed ++ key.val ++ Fixture.head ++
  (15#u8 :: (WALLET_CONTEXT.val ++ Cases.digest.val))

/-- Supplies the parsed begin request binding the fixture key and signature head to the wallet
context and raw-opcode digest. -/
def beginParsed : ReceiptBeginFields :=
  ⟨seedArray, key, headArray, WALLET_CONTEXT.val, Cases.digest.val⟩

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
theorem begin_parse : parseReceiptBegin beginFields = .ok beginParsed := by
  have sd : seedArray.val = Fixture.seed := by simp [seedArray]
  have hd : headArray.val = Fixture.head := by simp [headArray]
  unfold beginFields
  rw [← sd, ← hd]
  simp only [List.append_assoc]
  simp [parseReceiptBegin, Basalt.Shell.chunk_array, check, List.take_append, List.drop_append,
    beginParsed, Cases.digest, address, Bind.bind, Except.bind, pure, Except.pure]

/-- Installs the accepted test receipt bytes at account 4 of the initialized fixture ledger. -/
def begunLedger : Ledger 6 :=
  put initializedLedger 4 {initial 4 with data := AuthWitness.data}

/-- Certifies signer, writability, ownership and derived address for the active-plan
fixture's sponsored receipt. -/
def sponsorChecks : SponsoredReceipt world initializedLedger sponsorRef receiptRef seedArray.val where
  signer := rfl
  writable := rfl
  owner := rfl
  derived := rfl

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
/-- The nominal sponsored begin instruction installs the concrete started receipt bytes. -/
theorem begin_dispatch :
    dispatch world callee oracle initializedLedger 90#u64 [sponsorRef, receiptRef]
      (5#u8 :: beginFields) = .ok begunLedger := by
  have checks : sponsoredReceipt world initializedLedger sponsorRef receiptRef seedArray.val =
      .ok sponsorChecks := by
    simp only [sponsoredReceipt, check, dite_eq_left sponsorChecks.signer,
      dite_eq_left sponsorChecks.writable, dite_eq_left sponsorChecks.owner,
      dite_eq_left sponsorChecks.derived, Bind.bind, Except.bind, pure, Except.pure]
  have st : world.crypto.start (initializedLedger receiptRef.idx).data beginParsed.key
      beginParsed.context beginParsed.message beginParsed.head.val = .ok AuthWitness.data := by
    change (if blank.length = 93 then Except.ok AuthWitness.data else .error .account) = _
    simp [blank, Slice.length]
  let q := ReceiptChange.begin beginFields beginParsed begin_parse sponsorChecks AuthWitness.data st
  have handler : beginReceipt world initializedLedger sponsorRef receiptRef beginFields = .ok q := by
    simp only [beginReceipt, Basalt.Shell.observe_of_ok begin_parse, Bind.bind, Except.bind]
    have chk : sponsoredReceipt world initializedLedger sponsorRef receiptRef beginParsed.seed.val =
        .ok sponsorChecks := checks
    rw [chk]
    simp only [Basalt.Shell.observe_of_ok st, Except.bind, pure, Except.pure, q]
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

/-- Supplies the initialized base vault record with nonce zero, bump 255 and no active plan. -/
def baseRecord : Record :=
  ⟨domain, key, 0#u64, 255#u8, false, Basalt.zeroHead, 0#u64⟩

/-- Certifies ownership, decoding and PDA derivation for the initialized base vault after receipt
begin. -/
def loaded : Loaded world begunLedger 1 where
  record := baseRecord
  owned := rfl
  decoded := initialized_decode domain key 255#u8
  derived := by decide

theorem fresh_vault : (begunLedger 1).data.length = 81 :=
  initialData_length domain key 255#u8

theorem signed_accepts (msg : Bytes) :
    signed world (begunLedger 4) key msg = .ok true := by
  simp [signed, world, Fixture.world, begunLedger, Cases.crypto, fromOption,
    Bind.bind, Except.bind, pure, Except.pure]

theorem auth_core : authorize loaded.vault 0#u64 90#u64 Cases.digest 90#u64 10#u64 true =
    .ok (.Ok Cases.nextVault) := by
  have hn : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hz : Cases.digest ≠ Basalt.zeroHead := by decide
  simp [authorize, live, next_nonce, loaded, Loaded.vault, begunLedger, initializedLedger,
    baseRecord, Cases.nextVault, lift, core.result.Result.Insts.CoreOpsTry.branch,
    Basalt.wallet_array_ne, hz, hn, initial]

-- The fixture unfolds the same account and dispatch equations across its concrete cases.
set_option linter.unusedSimpArgs false in
/-- The sponsor-bearing authorization handler succeeds and identifies the loaded vault and installed plan. -/
theorem authorize_handler : ∃ x : Authorized world begunLedger 90#u64 vaultRef receiptRef sponsorRef,
    walletAuthorize world begunLedger 90#u64 vaultRef receiptRef sponsorRef Cases.authFields = .ok x ∧
    x.loaded = loaded ∧ x.next = Cases.nextVault ∧
    x.nonce = 0#u64 ∧ x.expiry = 90#u64 ∧ x.head = Cases.digest := by
  obtain ⟨msg, hm⟩ := Basalt.plan_message_total loaded.scope (world.addr sponsorRef.idx) 0#u64 90#u64 Cases.digest
  have grown := grown_decode (begunLedger 1).data baseRecord fresh_vault loaded.decoded
  have base : Basalt.WalletBaseInvariant Cases.nextVault := by
    intro h
    simp [Cases.nextVault] at h
  obtain ⟨out, ho, _⟩ := Basalt.vault_roundtrip_written
    (growData (begunLedger 1).data) Cases.nextVault _ grown
    (by simp [growData_length, fresh_vault, Cases.nextVault]) base
  have hs : signed world (begunLedger receiptRef.idx) loaded.record.key msg.val = .ok true :=
    signed_accepts _
  have loadedHere : load world begunLedger vaultRef.idx = .ok loaded := load_complete loaded
  unfold walletAuthorize
  simp only [Basalt.Shell.observe_of_ok Cases.auth_parse, Bind.bind, Except.bind]
  simp only [check, dite_eq_left (show vaultRef.writable = true from rfl),
    dite_eq_left (show sponsorRef.signer = true from rfl), Bind.bind, Except.bind]
  simp only [loadedHere, Bind.bind, Except.bind]
  simp only [Basalt.Shell.extracted_ok hm, Bind.bind, Except.bind]
  simp only [Basalt.Shell.observe_of_ok hs, Bind.bind, Except.bind]
  have hc : authorize loaded.vault 0#u64 90#u64 Cases.digest 90#u64 (world.rent 121) true =
      .ok (.Ok Cases.nextVault) := by simpa [world, Fixture.world, World.rent] using auth_core
  simp only [Basalt.Shell.decision_ok hc, Bind.bind, Except.bind]
  have input : storeInput (begunLedger 1).data true Cases.nextVault =
      growData (begunLedger 1).data := by simp [storeInput, Cases.nextVault]
  have encoded : encode (storeInput (begunLedger vaultRef.idx).data true Cases.nextVault)
      Cases.nextVault = .ok (true, out) := by
    change encode (storeInput (begunLedger 1).data true Cases.nextVault) Cases.nextVault = _
    rw [input]
    exact ho
  simp only [Basalt.Shell.store_ok encoded, Bind.bind, Except.bind]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Selects a successful authorization certificate on the active-plan fixture at slot 90. -/
noncomputable def plan : Authorized world begunLedger 90#u64 vaultRef receiptRef sponsorRef :=
  Classical.choose authorize_handler

/-- The selected concrete plan certificate is returned by the sponsor-bearing authorization handler. -/
theorem plan_handler :
    walletAuthorize world begunLedger 90#u64 vaultRef receiptRef sponsorRef Cases.authFields = .ok plan :=
  (Classical.choose_spec authorize_handler).1

theorem plan_loaded : plan.loaded = loaded := (Classical.choose_spec authorize_handler).2.1

theorem plan_next : plan.next = Cases.nextVault := (Classical.choose_spec authorize_handler).2.2.1

theorem plan_request : plan.nonce = 0#u64 ∧ plan.expiry = 90#u64 ∧ plan.head = Cases.digest :=
  (Classical.choose_spec authorize_handler).2.2.2

/-- The accepted plan message is exactly the canonical encoding for the concrete scope, sponsor, nonce, expiry and head. -/
theorem exact_plan_message :
    plan_message Fixture.scope (world.addr sponsorRef.idx) 0#u64 90#u64 Cases.digest = .ok plan.message := by
  have h := plan.message_eq
  rw [plan_loaded, plan_request.1, plan_request.2.1, plan_request.2.2] at h
  exact h

/-- Projects the ledger after authorizing the active-plan fixture. -/
noncomputable def planned : Ledger 6 := plan.ledger

/-- Raw authorization with vault, receipt and signing sponsor returns the concrete planned ledger. -/
theorem authorize_dispatch :
    dispatch world callee oracle begunLedger 90#u64 [vaultRef, receiptRef, sponsorRef]
      (2#u8 :: Cases.authFields) = .ok planned := by
  have hh := plan_handler
  simp only [vaultRef, receiptRef, sponsorRef] at hh
  simp [dispatch, run, route, check, vaultRef, receiptRef, hh, planned, Success.ledger,
    Bind.bind, Except.bind, pure, Except.pure, sponsorRef]

/-- The concrete initialized, begun and authorized ledger is reachable by the stated raw instructions. -/
theorem planned_reachable : Reachable world callee planned := by
  have hi := Reachable.dispatch initial_reachable oracle 90#u64
    [sponsorRef, vaultRef, systemRef] initializeData
  rw [initialize_dispatch] at hi
  have hb := Reachable.dispatch hi oracle 90#u64 [sponsorRef, receiptRef] (5#u8 :: beginFields)
  change Reachable world callee (commit initializedLedger
    (dispatch world callee oracle initializedLedger 90#u64 _ _)) at hb
  rw [begin_dispatch] at hb
  have hp := Reachable.dispatch hb oracle 90#u64 [vaultRef, receiptRef, sponsorRef] (2#u8 :: Cases.authFields)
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

/-- The accepted plan bytes concatenate the plan tag, scope, sponsor, nonce, expiry and head exactly. -/
theorem plan_preimage : plan.message.val = PLAN_TAG.val ++ Basalt.scopeBytes Fixture.scope ++ (world.addr sponsorRef.idx).val ++
    Basalt.leBytes 0#u64 ++ Basalt.leBytes 90#u64 ++ Cases.digest.val := by
  have h := Basalt.plan_message_bytes Fixture.scope (world.addr sponsorRef.idx) 0#u64 90#u64 Cases.digest
  simpa only [exact_plan_message, WP.spec_ok] using h

theorem begin_plan_digest : beginParsed.context = WALLET_CONTEXT.val ∧
    beginParsed.message = (world.crypto.sha256 plan.message.val).val := ⟨rfl, rfl⟩

theorem planned_nonempty : Cases.digest ≠ Basalt.zeroHead ∧
    (Cases.record 1#u64 Cases.digest 90#u64).head = Cases.digest ∧
    (Cases.record 1#u64 Cases.digest 90#u64).expiry = 90#u64 ∧
    (Cases.record 1#u64 Cases.digest 90#u64).nonce = 1#u64 := by decide

/-- Execute opcode-only data with four role accounts returns an instruction error. -/
theorem malformed_dispatch :
    dispatch world callee oracle planned 90#u64 [vaultRef, receiptRef, Cases.targetRef, sponsorRef]
      [4#u8] = .error .instruction := by
  simp [dispatch, run, route, check, vaultRef, receiptRef, Cases.targetRef,
    walletExecute, readExecute, Basalt.Shell.word, chunk, fixed, observe,
    Bind.bind, Except.bind, pure, Except.pure, sponsorRef]

/-- Committing the malformed execute result leaves the entire input ledger unchanged. -/
theorem malformed_rollback :
    commit planned (dispatch world callee oracle planned 90#u64
      [vaultRef, receiptRef, Cases.targetRef, sponsorRef] [4#u8]) = planned :=
  refusal_unchanged _ _ _ _ _ _ _ _ malformed_dispatch

/-- Exhibits a reachable 121-byte vault with nonce 1 and a nonzero plan expiring at 90 whose
malformed execute instruction is refused and commits no change. -/
theorem reachable_nonempty_refusal : ∃ l : Ledger 6,
    Reachable world callee l ∧
    decode (l 1).data = .ok (some (Cases.record 1#u64 Cases.digest 90#u64)) ∧
    Cases.digest ≠ Basalt.zeroHead ∧
    (l 1).data.length = 121 ∧
    dispatch world callee oracle l 90#u64 [vaultRef, receiptRef, Cases.targetRef, sponsorRef]
      [4#u8] = .error .instruction ∧
    commit l (dispatch world callee oracle l 90#u64
      [vaultRef, receiptRef, Cases.targetRef, sponsorRef] [4#u8]) = l :=
  ⟨planned, planned_reachable, planned_readback, planned_nonempty.1, planned_length,
    malformed_dispatch, malformed_rollback⟩

/-- Two distinct signing sponsors select the same receipt under the fixture's constant hash. -/
theorem sponsor_collision_witness :
    let other : Ref 6 := ⟨3, true, true⟩
    Nonempty (SponsoredReceipt world initializedLedger other receiptRef seedArray.val) ∧
    HashCollision world.crypto ((world.addr sponsorRef.idx).val ++ seedArray.val ++ world.program.val)
      ((world.addr other.idx).val ++ seedArray.val ++ world.program.val) := by
  intro other
  let second : SponsoredReceipt world initializedLedger other receiptRef seedArray.val :=
    ⟨rfl, rfl, sponsorChecks.owner, rfl⟩
  exact ⟨⟨second⟩, sponsors_share_only_collision sponsorChecks second (.inl (by decide))⟩

end Basalt.Shell.Active
