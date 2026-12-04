/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import RuntimeBridge.Representation

/-! # Enrollment System instruction and signer preparation

Specifies initialization's System instruction data and prepares callee frames using the payer
signer for positive transfers and vault seeds for allocation and assignment. Relates prepared
privileges and native execution to the requested account operations.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge.InitCpi

/-- The signer seed group passed to the SDK for both vault operations. -/
def vaultSeeds (domain key : Shell.Addr) (b : U8) : List Bytes :=
  seeds domain key ++ [[UInt8.ofBitVec b.bv]]

/-- Deriving the sole PDA signer from the vault seed group and caller program succeeds with the
vault address exactly when stored-bump derivation returns that address. -/
theorem signer_iff (P : Prims) (pid domain key vault : Shell.Addr) (b : U8) :
    pdaSigners P (pubkey pid) [vaultSeeds domain key b] = .ok [pubkey vault] ↔
      derivePda P pid domain key b = some vault := by
  let ss := vaultSeeds domain key b
  have limits : ¬ MAX_SEEDS < ss.length := by change ¬ MAX_SEEDS < 4; decide
  have one : ¬ MAX_SIGNERS < 1 := by decide
  change pdaSigners P (pubkey pid) [ss] = _ ↔
    ((createProgramAddressBytes P.toCryptoPrimitives ss (pubkey pid).bytes).map
      Pubkey.ofBytes).toOption.map address = _
  cases h : createProgramAddressBytes P.toCryptoPrimitives ss (pubkey pid).bytes with
  | error e => simp [pdaSigners, pdaSignersCrypto, List.length_cons, mapE, limits, one, h,
      Except.map, Except.toOption]
  | ok raw =>
    simp only [pdaSigners, pdaSignersCrypto, List.length_cons, List.length_nil, one,
      ite_false, mapE, limits, h, Except.map, Except.toOption, Option.map_some, Except.ok.injEq,
      List.cons.injEq, and_true, Option.some.injEq]
    constructor
    · intro eq
      simpa only [address_pubkey] using congrArg address eq
    · intro eq
      simpa only [pubkey_address] using congrArg pubkey eq

/-- The successful canonical search supplies the exact PDA signer for invoke_signed. -/
theorem canonical_signer {P : Prims} {pid domain key vault : Shell.Addr} {b : U8}
    (found : findPda P pid domain key = some (vault, b)) :
    pdaSigners P (pubkey pid) [vaultSeeds domain key b] = .ok [pubkey vault] :=
  (signer_iff ..).2 (find_pda_canonical _ _ _ _ _ _ found).1

/-- The Allocate and Assign CPI has one writable signer meta, at the vault address. -/
def vaultInstruction (vault : Pubkey) (bytes : Bytes) : CpiInstruction :=
  ⟨Ids.systemProgram, [⟨vault, 1, 1⟩], bytes⟩

/-- The positive top-up CPI uses the payer signer and a writable nonsigning vault. -/
def transferInstruction (payer vault : Pubkey) (amount : Nat) : CpiInstruction :=
  ⟨Ids.systemProgram, [⟨payer, 1, 1⟩, ⟨vault, 0, 1⟩], u32le 2 ++ u64le amount⟩

/-- Given correct vault lookup, caller access and writability, and System-program lookup, preparing
a native vault instruction with the vault signer produces the System frame with one writable signer
vault and unchanged instruction bytes. -/
theorem prepare_vault (ts : TxState) (f : Frame) (vaultIdx : Nat) (sys : InstrAcct) (bytes : Bytes)
    (lookup : txIndexOf ts (ts.key vaultIdx) = some vaultIdx)
    (has : f.hasTx vaultIdx = true) (writable : f.writableTx vaultIdx = true)
    (system : instrAcctOf ts f Ids.systemProgram = some sys) :
    prepareCallee ts f (vaultInstruction (ts.key vaultIdx) bytes) [ts.key vaultIdx] =
      .ok ⟨sys.txIdx, [⟨vaultIdx, true, true⟩], bytes⟩ := by
  simp [prepareCallee, vaultInstruction, foldE, mergeMeta, lookup, forE, checkPrivileges,
    has, writable, system, calleeAccounts]

/-- Without an outer signer or a derived signer the same requested vault privilege fails. -/
theorem unsigned_vault_refused (ts : TxState) (f : Frame) (vaultIdx : Nat) (bytes : Bytes)
    (lookup : txIndexOf ts (ts.key vaultIdx) = some vaultIdx)
    (has : f.hasTx vaultIdx = true) (writable : f.writableTx vaultIdx = true)
    (unsigned : f.signerTx vaultIdx = false) :
    prepareCallee ts f (vaultInstruction (ts.key vaultIdx) bytes) [] =
      .error .PrivilegeEscalation := by
  simp [prepareCallee, vaultInstruction, foldE, mergeMeta, lookup, forE, checkPrivileges,
    has, writable, unsigned]

/-- A positive top-up requests exactly the two ordered roles and needs no PDA signers. -/
theorem prepare_transfer (ts : TxState) (f : Frame) (i j amount : Nat) (sys : InstrAcct)
    (distinct : i ≠ j) (payer : txIndexOf ts (ts.key i) = some i)
    (vault : txIndexOf ts (ts.key j) = some j)
    (hasPayer : f.hasTx i = true) (hasVault : f.hasTx j = true)
    (writesPayer : f.writableTx i = true) (writesVault : f.writableTx j = true)
    (signer : f.signerTx i = true) (system : instrAcctOf ts f Ids.systemProgram = some sys) :
    prepareCallee ts f (transferInstruction (ts.key i) (ts.key j) amount) [] =
      .ok ⟨sys.txIdx, [⟨i, true, true⟩, ⟨j, false, true⟩], u32le 2 ++ u64le amount⟩ := by
  simp [prepareCallee, transferInstruction, foldE, mergeMeta, payer, vault, distinct, forE,
    checkPrivileges, hasPayer, hasVault, writesPayer, writesVault, signer, system, calleeAccounts]

private theorem read_tag (tag : Nat) (suffix : Bytes) (fits : tag < 256^4) :
    readLE 4 (u32le tag ++ suffix) 0 = some (tag, 4) := by
  simp [readLE, u32le, slice, leNat_leBytes_of_lt fits]

private theorem read_amount (tag value : Nat) (fits : value < 256^8) :
    readLE 8 (u32le tag ++ u64le value) 4 = some (value, 12) := by
  have full : (Solanalib.Runtime.leBytes 8 value).take 8 = Solanalib.Runtime.leBytes 8 value :=
    List.take_of_length_le (by simp)
  simp [readLE, slice, u32le, u64le, full, leNat_leBytes_of_lt fits]

/-- The native System decoder reads the exact bounded top-up from the emitted 12 bytes. -/
theorem transfer_data (P : Prims) (amount : U64) :
    decodeSystemIx P (u32le 2 ++ u64le amount.val) = some (.transfer amount.val) := by
  simp [decodeSystemIx, read_tag 2 _ (by decide),
    read_amount 2 amount.val (show amount.val < 256^8 from amount.bv.isLt)]

/-- Allocate's discriminant and 81-byte amount decode to the native allocation. -/
theorem allocate_data (P : Prims) :
    decodeSystemIx P (u32le 8 ++ u64le 81) = some (.allocate 81) := by
  simp [decodeSystemIx, read_tag 8 _ (by decide), read_amount 8 81 (by decide)]

/-- Assign's data carries the 32 owner bytes of the running program. -/
theorem assign_data (P : Prims) (owner : Pubkey) :
    decodeSystemIx P (u32le 1 ++ owner.bytes) = some (.assign owner) := by
  have key : readPubkey (u32le 1 ++ owner.bytes) 4 = some (owner, 36) := by
    have full : owner.bytes.take 32 = owner.bytes := List.take_of_length_le owner.length_eq.le
    simp [readPubkey, u32le, slice, full, owner.length_eq, Pubkey.ofBytes_bytes]
  simp [decodeSystemIx, read_tag 1 _ (by decide), key]

/-- Successful CPI preparation retains the exact signer derivation, privilege-checked
callee frame and translated account-info list computed by the runtime. -/
theorem prepared_frame {p : Profile} {P : Prims} {c : InvCtx} {ts : TxState}
    {req : CpiReq} {prep : CpiPrep} (ok : cpiPrepare p P c ts req = .ok prep) :
    ∃ signers, pdaSigners P (ts.key c.frame.programIdx) req.signers = .ok signers ∧
      prepareCallee ts c.frame req.ix signers = .ok prep.callee ∧
      translateInfos p c ts req prep.callee = .ok prep.translated := by
  unfold cpiPrepare at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨_, by assumption, by assumption, by assumption⟩

/-- A successful invoke passes the caller's synchronized state to the actual inner
instruction, copies back its result, and resumes the same outer invocation with the reply. -/
theorem cpi_execution {W : World} {c : InvCtx} {st : InvState} {req : CpiReq} {ans : SysAns}
    {rest : List (Event × Reply)} {fin : Final} {out : TxState}
    (ran : Exec W (.invoke c st ((.sys (.invoke req), .sys ans) :: rest) fin (.ok out))) :
    ∃ prep sync child resumed lengths,
      cpiPrepare W.prof W.prims c st.ts req = .ok prep ∧
      updateCallee W.prof c st prep.translated = .ok sync ∧
      ProcInstr W sync.ts prep.callee (.ok child) ∧
      updateCaller W.prof c {sync with ts := child} prep.translated = .ok (resumed, lengths) ∧
      resumed.ts = child ∧ ans = cpiAnswer resumed req lengths prep.translated ∧
      Exec W (.invoke c resumed rest fin (.ok out)) := by
  cases ran with
  | sys _ bad _ => simp [sysStep] at bad
  | cpi prep sync called copied more =>
    exact ⟨_, _, _, _, _, prep, sync, called, copied, updateCaller_ts copied, rfl, more⟩

/-- The selected native System program executes its decoded non-nonce instruction; an
opaque builtin body cannot supply a different successful result. -/
theorem native_result {W : World} {ts out : TxState} {f : Frame}
    {result : Except InstrError TxState} (selected : dispatch W ts f = .builtin .system)
    (native : systemProcess W.prof W.prims ts f = some result)
    (ran : RunProgram W ts f (.ok out)) : result = .ok out := by
  cases ran with
  | system _ actual => exact Option.some.inj (native.symm.trans actual)
  | systemNonce _ absent _ => rw [native] at absent; cases absent
  | computeBudget code | sbf code _ _ _ | unmodelled code _ _ | loaderV3 code _ _ _ =>
    rw [selected] at code; cases code

/-- The prepared Allocate data and single vault reference select the native zero allocation. -/
theorem allocate_process (p : Profile) (P : Prims) (ts : TxState) (program vault : Nat) :
    let f : Frame := ⟨program, [⟨vault, true, true⟩], u32le 8 ++ u64le 81⟩
    let ctx : SysCtx := ⟨ts, f, p.release⟩
    systemProcess p P ts f = some (sysAllocate ctx ts 0 (ts.key vault, none) 81) := by
  simp [systemProcess, allocate_data, needAccounts, SysCtx.keyAt, SysCtx.acctAt]

/-- Assign dispatches the same signed vault to the decoded program owner. -/
theorem assign_process (p : Profile) (P : Prims) (ts : TxState) (program vault : Nat)
    (owner : Pubkey) :
    let f : Frame := ⟨program, [⟨vault, true, true⟩], u32le 1 ++ owner.bytes⟩
    let ctx : SysCtx := ⟨ts, f, p.release⟩
    systemProcess p P ts f = some (sysAssign ctx ts 0 (ts.key vault, none) owner) := by
  simp [systemProcess, assign_data, needAccounts, SysCtx.keyAt, SysCtx.acctAt]

/-- Transfer dispatches the ordered signer payer and writable vault to the native transfer. -/
theorem transfer_process (p : Profile) (P : Prims) (ts : TxState) (program payer vault : Nat)
    (amount : U64) :
    let f : Frame := ⟨program, [⟨payer, true, true⟩, ⟨vault, false, true⟩],
      u32le 2 ++ u64le amount.val⟩
    let ctx : SysCtx := ⟨ts, f, p.release⟩
    systemProcess p P ts f = some (sysTransfer ctx ts 0 1 amount.val) := by
  simp [systemProcess, transfer_data, needAccounts]

/-- For an admitted Allocate or Assign request, canonical PDA search, the actual signer
seed bytes and the real caller privileges determine the inner System frame. -/
theorem signed_vault_frame {p : Profile} {P : Prims} {c : InvCtx} {ts : TxState}
    {req : CpiReq} {prep : CpiPrep} (ok : cpiPrepare p P c ts req = .ok prep)
    (pid domain key vault : Shell.Addr) (b : U8) (i : Nat) (sys : InstrAcct) (bytes : Bytes)
    (found : findPda P pid domain key = some (vault, b))
    (caller : ts.key c.frame.programIdx = pubkey pid) (account : ts.key i = pubkey vault)
    (ix : req.ix = vaultInstruction (ts.key i) bytes)
    (seedGroup : req.signers = [vaultSeeds domain key b])
    (lookup : txIndexOf ts (ts.key i) = some i)
    (has : c.frame.hasTx i = true) (writable : c.frame.writableTx i = true)
    (system : instrAcctOf ts c.frame Ids.systemProgram = some sys) :
    prep.callee = ⟨sys.txIdx, [⟨i, true, true⟩], bytes⟩ := by
  obtain ⟨signers, derived, selected, _⟩ := prepared_frame ok
  rw [seedGroup, caller, canonical_signer found] at derived
  cases derived
  rw [ix, ← account, prepare_vault ts c.frame i sys bytes lookup has writable system] at selected
  exact (Except.ok.inj selected).symm

/-- The SDK's unsigned System transfer request preserves the outer payer's signer
privilege and neither adds a vault signer nor reorders the two accounts. -/
theorem payer_transfer_frame {p : Profile} {P : Prims} {c : InvCtx} {ts : TxState}
    {req : CpiReq} {prep : CpiPrep} (ok : cpiPrepare p P c ts req = .ok prep)
    (i j amount : Nat) (sys : InstrAcct) (distinct : i ≠ j)
    (ix : req.ix = transferInstruction (ts.key i) (ts.key j) amount) (empty : req.signers = [])
    (payer : txIndexOf ts (ts.key i) = some i) (vault : txIndexOf ts (ts.key j) = some j)
    (hasPayer : c.frame.hasTx i = true) (hasVault : c.frame.hasTx j = true)
    (writesPayer : c.frame.writableTx i = true) (writesVault : c.frame.writableTx j = true)
    (signer : c.frame.signerTx i = true) (system : instrAcctOf ts c.frame Ids.systemProgram =
      some sys) :
    prep.callee = ⟨sys.txIdx, [⟨i, true, true⟩, ⟨j, false, true⟩], u32le 2 ++ u64le amount⟩ := by
  obtain ⟨signers, derived, selected, _⟩ := prepared_frame ok
  rw [empty] at derived
  have none : pdaSigners P (ts.key c.frame.programIdx) [] = .ok [] := rfl
  rw [none] at derived
  cases derived
  rw [ix, prepare_transfer ts c.frame i j amount sys distinct payer vault hasPayer hasVault
    writesPayer writesVault signer system] at selected
  exact (Except.ok.inj selected).symm

end Basalt.RuntimeBridge.InitCpi
