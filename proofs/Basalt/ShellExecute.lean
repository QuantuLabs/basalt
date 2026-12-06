/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.ShellLoad
import Basalt.ShellAuth
import Basalt.Helpers

/-! # Signed invocation account model

Models execute-field parsing, ordered metadata resolution, receipt authorization, vault encoding
and a supplied callee transition constrained by runtime permissions. Derives signer, balance,
ownership and preserved-account consequences of successful invocation certificates.
-/

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

/-- A direct call entry retains the outer privileges and the flags requested by the caller. -/
structure CallEntry (n : Nat) where
  outer : Ref n
  writable : Bool
  signer : Bool

/-- The target, authorized vault, seed fields, ordered metadata and bytes of one modeled CPI. -/
structure Call (n : Nat) where
  target : Fin n
  vault : Fin n
  domain : Addr
  key : Addr
  bump : U8
  entries : List (CallEntry n)
  data : Bytes

/-- Some passed entry for this account requests writable access. -/
def Call.writes (c : Call n) (i : Fin n) : Prop :=
  ∃ e ∈ c.entries, e.outer.idx = i ∧ e.writable = true

/-- Bounds the requested signer and writable bits by the outer privileges and authorized vault
signer. -/
def Call.privileges (c : Call n) : Prop :=
  ∀ e ∈ c.entries,
    (e.writable = true → e.outer.writable = true) ∧
    (e.signer = true → e.outer.signer = true ∨ e.outer.idx = c.vault)

/-- A permitted call has valid privileges and PDA derivation, conserves funds, changes only writable
accounts, and restricts a different target from altering program-owned data or ownership, debiting
those accounts, or assigning nonzero data to the program. -/
structure Permitted (w : World n) (c : Call n) (before after : Ledger n) : Prop where
  privileges : c.privileges
  pda : w.derivePda w.program c.domain c.key c.bump = some (w.addr c.vault)
  untouched : ∀ i, ¬ c.writes i → after i = before i
  owned : w.addr c.target ≠ w.program → ∀ i, (before i).owner = w.program →
    (after i).owner = (before i).owner ∧ (after i).data = (before i).data ∧
      (before i).lamports.val ≤ (after i).lamports.val
  reassigned : w.addr c.target ≠ w.program → ∀ i, (after i).owner ≠ (before i).owner →
    (after i).owner = w.program → (after i).data.val = List.replicate (after i).data.length 0#u8
  conserved : total after = total before

/-- A relation between the ledgers before and after a modeled invocation. -/
abbrev Callee (n : Nat) := Call n → Ledger n → Ledger n → Prop

/-- Records a callee successor together with the runtime permissions required of it. -/
structure Invoked (w : World n) (callee : Callee n) (c : Call n) (before : Ledger n) where
  ledger : Ledger n
  effect : callee c before ledger
  permitted : Permitted w c before ledger

/-- A resolver may choose any allowed callee result or return a runtime error. -/
abbrev Oracle (w : World n) (callee : Callee n) :=
  (c : Call n) → (before : Ledger n) → Res (Invoked w callee c before)

/-- Carries decoded metadata and the corresponding flag-read evidence. -/
structure MetaFlag (count : Usize) (byte : U8) where
  value : basalt_core.Meta
  parsed : basalt_core.meta byte count = .ok (.Ok value)
  flag : U8
  flagged : basalt_core.meta_flags value = .ok flag

/-- Records flag reads in order over the metadata bytes. -/
inductive FlagReads (count : Usize) : Bytes → Type where
  | nil : FlagReads count []
  | cons {b bs} (head : MetaFlag count b) (tail : FlagReads count bs) : FlagReads count (b :: bs)

/-- First execute_signed loop: every meta and flags call precedes account resolution. -/
def readFlags (count : Usize) : (bs : Bytes) → Res (FlagReads count bs)
  | [] => .ok .nil
  | b :: bs => do
    let m ← decision (basalt_core.meta b count)
    let f ← extracted (basalt_core.meta_flags m.val)
    let tail ← readFlags count bs
    return .cons ⟨m.val, m.property, f.val, f.property⟩ tail

/-- Pairs a decoded metadata byte with its referenced outer account. -/
structure ResolvedMeta (accounts : List (Ref n)) (count : Usize) (byte : U8) where
  value : basalt_core.Meta
  parsed : basalt_core.meta byte count = .ok (.Ok value)
  outer : Ref n
  selected : accounts[value.index.val]? = some outer

/-- Records successful metadata resolution in call order. -/
inductive MetaReads (accounts : List (Ref n)) (count : Usize) : Bytes → Type where
  | nil : MetaReads accounts count []
  | cons {b bs} (head : ResolvedMeta accounts count b) (tail : MetaReads accounts count bs) :
      MetaReads accounts count (b :: bs)

/-- Each of the two account loops invokes meta again and resolves its actual index. -/
def resolveMetas (accounts : List (Ref n)) (count : Usize) :
    (bs : Bytes) → Res (MetaReads accounts count bs)
  | [] => .ok .nil
  | b :: bs => do
    let m ← decision (basalt_core.meta b count)
    match hs : accounts[m.val.index.val]? with
    | none => .error .argument
    | some outer => do
      let tail ← resolveMetas accounts count bs
      return .cons ⟨m.val, m.property, outer, hs⟩ tail

/-- Returns the ordered call entries described by the resolution evidence. -/
def MetaReads.entries {accounts : List (Ref n)} {count : Usize} {bs : Bytes} :
    MetaReads accounts count bs → List (CallEntry n)
  | .nil => []
  | .cons h t => ⟨h.outer, h.value.writable, h.value.signer⟩ :: t.entries

/-- Signed suffix uses resolved addresses and the first loop's extracted flags. -/
def executeSuffix (w : World n) {accounts : List (Ref n)} {count : Usize} {bs : Bytes}
    (flags : FlagReads count bs) (resolved : MetaReads accounts count bs) : Bytes :=
  match flags, resolved with
  | .nil, .nil => []
  | .cons f fs, .cons r rs => (w.addr r.outer.idx).val ++ [f.flag] ++ executeSuffix w fs rs

/-- Both independent meta calls decode the identical byte to the identical value. -/
theorem same_meta (f : MetaFlag count byte) (r : ResolvedMeta accounts count byte) :
    f.value = r.value := by
  have h := f.parsed.symm.trans r.parsed
  simpa only [Aeneas.Std.Result.ok.injEq, core.result.Result.Ok.injEq] using h

/-- Each suffix flags byte is the actual flags call for the invoked metadata. -/
theorem resolved_flags (f : MetaFlag count byte) (r : ResolvedMeta accounts count byte) :
    basalt_core.meta_flags r.value = .ok f.flag := by
  rw [← same_meta f r]
  exact f.flagged

/-- The maximum of 61 CPI account entries used by execute. -/
@[simp] abbrev maxCpiAccounts : Nat := 61
/-- Execute accepts four fixed outer references and up to 60 further accounts. Its CPI limit is 61
entries. -/
@[simp] abbrev maxAccounts : Nat := 3 + maxCpiAccounts

/-- The model’s two account limits equal the extracted CPI bound and the six-bit account index
capacity. -/
theorem execute_limit_constants :
    maxCpiAccounts = MAX_CPI_ACCOUNTS.val ∧ maxAccounts = 2 ^ 6 := by
  simp [MAX_CPI_ACCOUNTS]

/-- An execute request with parsed nonce, expiry, count, metadata and data, together with the parser
bounds. -/
structure ExecuteFields where
  nonce : U64
  expiry : U64
  count : U8
  metas : Slice U8
  data : Bytes
  bounded : count.val ≤ maxCpiAccounts
  length : metas.length = count.val

/-- Resolved addresses paired in call order with the flag bytes used by the signed encoder. -/
def executeEntries (w : World n) {accounts : List (Ref n)} {count : Usize} {bs : Bytes}
    (flags : FlagReads count bs) (resolved : MetaReads accounts count bs) : List (Addr × U8) :=
  match flags, resolved with
  | .nil, .nil => []
  | .cons f fs, .cons r rs => (w.addr r.outer.idx, f.flag) :: executeEntries w fs rs

/-- At equal entry lengths each 32-byte address and its flag are recovered before the call data. -/
private theorem execute_suffix_injective {w : World n} {w' : World n'}
    {accounts : List (Ref n)} {accounts' : List (Ref n')} {count count' : Usize}
    {bs bs' data data' : Bytes}
    (fs : FlagReads count bs) (rs : MetaReads accounts count bs)
    (fs' : FlagReads count' bs') (rs' : MetaReads accounts' count' bs')
    (lengths : bs.length = bs'.length)
    (equal : executeSuffix w fs rs ++ data = executeSuffix w' fs' rs' ++ data') :
    executeEntries w fs rs = executeEntries w' fs' rs' ∧ data = data' := by
  induction fs generalizing bs' with
  | nil =>
    cases rs
    cases fs' with
    | nil => cases rs'; exact ⟨rfl, equal⟩
    | cons => simp at lengths
  | cons f fs ih =>
    cases rs with
    | cons r rs =>
      cases fs' with
      | nil => simp at lengths
      | cons f' fs' =>
        cases rs' with
        | cons r' rs' =>
          simp only [executeSuffix, List.append_assoc, List.singleton_append] at equal
          obtain ⟨addr, rest⟩ := List.append_inj equal (by simp)
          obtain ⟨flag, tail⟩ := List.cons.inj rest
          obtain ⟨entries, bytes⟩ := ih rs fs' rs' (Nat.succ.inj lengths) tail
          exact ⟨by simp only [executeEntries, array_val_injective addr, flag, entries], bytes⟩

/-- Equal complete execute preimages determine the ordered address/flag entries and call data. -/
theorem execute_fields_injective {w : World n} {w' : World n'}
    {accounts : List (Ref n)} {accounts' : List (Ref n')} {outer outer' : Usize}
    {q q' : ExecuteFields} {s s' : Scope} {sp sp' target target' : Addr}
    {header header' : Aeneas.Std.Array U8 225#usize}
    (hx : execute_header s sp q.nonce q.expiry target q.count = .ok header)
    (hy : execute_header s' sp' q'.nonce q'.expiry target' q'.count = .ok header')
    (fs : FlagReads outer q.metas.val) (rs : MetaReads accounts outer q.metas.val)
    (fs' : FlagReads outer' q'.metas.val) (rs' : MetaReads accounts' outer' q'.metas.val)
    (equal : header.val ++ executeSuffix w fs rs ++ q.data =
      header'.val ++ executeSuffix w' fs' rs' ++ q'.data) :
    executeEntries w fs rs = executeEntries w' fs' rs' ∧ q.data = q'.data := by
  obtain ⟨_, _, _, _, _, count, suffix⟩ :=
    execute_preimage_injective hx hy (by simpa only [List.append_assoc] using equal)
  exact execute_suffix_injective fs rs fs' rs'
    (q.length.trans ((congrArg UScalar.val count).trans q'.length.symm)) suffix

/-- Rust 358–367: two words, count byte, count bound, and checked split. -/
def readExecute (fields : Bytes) : Res ExecuteFields := do
  let (nonce, rest) ← word fields
  let (expiry, rest) ← word rest
  match rest with
  | [] => .error .instruction
  | count :: rest => do
    let bounded ← check (count.val ≤ maxCpiAccounts) .instruction
    let enough ← check (count.val ≤ rest.length) .instruction
    let len : (rest.take count.val).length = count.val := List.length_take_of_le enough.down
    let metas := Slice.from (rest.take count.val) (by scalar_tac)
    return ⟨nonce, expiry, count, metas, rest.drop count.val, bounded.down, by simpa only [metas, Slice.length, Slice.from_val] using len⟩

/-- Replacing vault data during store leaves every lamport unchanged. -/
def executeStored (l : Ledger n) (i : Fin n) (bytes : Slice U8) : Ledger n :=
  put l i { l i with data := bytes }

@[simp] theorem executeStored_lamports (l : Ledger n) (i j : Fin n) (bytes : Slice U8) :
    (executeStored l i bytes j).lamports = (l j).lamports := by
  by_cases h : j = i
  · subst j; simp [executeStored]
  · simp [executeStored, put_other, h]

theorem executeStored_total (l : Ledger n) (i : Fin n) (bytes : Slice U8) :
    total (executeStored l i bytes) = total l := by
  apply Finset.sum_congr rfl
  intro j _
  rw [executeStored_lamports]

@[simp] theorem executeStored_owner (l : Ledger n) (i j : Fin n) (bytes : Slice U8) :
    (executeStored l i bytes j).owner = (l j).owner := by
  by_cases h : j = i
  · subst j; simp [executeStored]
  · simp [executeStored, put_other, h]

/-- Decoder outcome follows from the actual successful encode, without another runtime test. -/
theorem execute_decode (loaded : Loaded w l i) (next : Vault) (nonce expiry slot : U64)
    (signature : Bool)
    (coreEq : basalt_core.execute loaded.vault nonce expiry slot signature = .ok (.Ok next))
    (stored : Slice U8) (encoded : basalt_core.encode (l i).data next = .ok (true, stored)) :
    basalt_core.decode stored = .ok (some { loaded.record with
      nonce := next.nonce, extended := next.extended, head := next.head, expiry := next.expiry }) := by
  have facts := Basalt.wallet_execute_success _ _ _ _ _ _ coreEq
  have size : (l i).data.length = if next.extended then 121 else 81 := by
    by_contra h
    have refused := (Basalt.encode_refused_iff (l i).data next).mpr h
    rw [encoded] at refused
    simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq, Bool.true_eq_false, false_and] at refused
  obtain ⟨bytes, enc, dec⟩ := Basalt.vault_roundtrip_written (l i).data next loaded.record
    loaded.decoded size (by intro _; exact ⟨facts.head, facts.expiry⟩)
  have he : bytes = stored := by
    have h := enc.symm.trans encoded
    simpa only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq, true_and] using h
  exact he ▸ dec

/-- Evidence of a successful modeled execute, including the invocation and post-call checks. -/
structure Executed (w : World n) (callee : Callee n) (l : Ledger n) (slot : U64)
    (vault receipt target sponsor : Ref n) (extras : List (Ref n)) (fields : Bytes) where
  request : ExecuteFields
  parsed : readExecute fields = .ok request
  accountCount : Usize
  accountCount_eq : accountCount.val = (vault :: receipt :: target :: sponsor :: extras).length
  uniform : basalt_core.uniform request.metas = .ok true
  writable : vault.writable = true
  sponsorSigner : sponsor.signer = true
  otherProgram : w.addr target.idx ≠ w.program
  loaded : Loaded w l vault.idx
  header : Aeneas.Std.Array U8 225#usize
  header_eq : basalt_core.execute_header loaded.scope (w.addr sponsor.idx) request.nonce request.expiry
    (w.addr target.idx) request.count = .ok header
  flags : FlagReads accountCount request.metas.val
  signedMetas : MetaReads (vault :: receipt :: target :: sponsor :: extras) accountCount request.metas.val
  signedMetas_eq : resolveMetas (vault :: receipt :: target :: sponsor :: extras) accountCount request.metas.val = .ok signedMetas
  signature : Bool
  receipt_eq : signed w (l receipt.idx) loaded.record.key
    (header.val ++ executeSuffix w flags signedMetas ++ request.data) = .ok signature
  next : Vault
  core_eq : basalt_core.execute loaded.vault request.nonce request.expiry slot signature = .ok (.Ok next)
  stored : Slice U8
  store_eq : basalt_core.encode (l vault.idx).data next = .ok (true, stored)
  decoded : basalt_core.decode stored = .ok (some { loaded.record with
    nonce := next.nonce, extended := next.extended, head := next.head, expiry := next.expiry })
  callMetas : MetaReads (vault :: receipt :: target :: sponsor :: extras) accountCount request.metas.val
  callMetas_eq : resolveMetas (vault :: receipt :: target :: sponsor :: extras) accountCount request.metas.val = .ok callMetas
  invoked : Invoked w callee
    ⟨target.idx, vault.idx, loaded.record.domain, loaded.record.key, loaded.record.bump,
      callMetas.entries, request.data⟩ (executeStored l vault.idx stored)
  held_eq : basalt_core.held (l vault.idx).lamports (invoked.ledger vault.idx).lamports = .ok (.Ok ())

variable {n : Nat} {w : World n} {callee : Callee n} {l : Ledger n} {slot : U64}
  {vault receipt target sponsor : Ref n} {extras : List (Ref n)} {fields : Bytes}

/-- The ledger returned after execute has applied its account updates. -/
def Executed.ledger (x : Executed w callee l slot vault receipt target sponsor extras fields) : Ledger n :=
  x.invoked.ledger

/-- The execute certificate records the signed message, ordered invocation and post-call balance. -/
def walletExecute (w : World n) (callee : Callee n) (oracle : Oracle w callee)
    (l : Ledger n) (slot : U64) (vault receipt target sponsor : Ref n)
    (extras : List (Ref n)) (fields : Bytes)
    (dispatchBound : (vault :: receipt :: target :: sponsor :: extras).length ≤ maxAccounts) :
    Res (Executed w callee l slot vault receipt target sponsor extras fields) := do
  let request ← observe (readExecute fields)
  let u ← extracted (basalt_core.uniform request.val.metas)
  let hu ← check (u.val = true) .argument
  let writable ← check (vault.writable = true) .argument
  let other ← check (w.addr target.idx ≠ w.program) .program
  let sponsorSigner ← check (sponsor.signer = true) .signer
  let loaded ← load w l vault.idx
  let header ← extracted (basalt_core.execute_header loaded.scope (w.addr sponsor.idx) request.val.nonce
    request.val.expiry (w.addr target.idx) request.val.count)
  let accounts := vault :: receipt :: target :: sponsor :: extras
  let accountCount := Usize.ofNat accounts.length (dispatchBound.trans (by change 64 ≤ _; scalar_tac))
  have accountCountEq : accountCount.val = accounts.length := by simp [accountCount]
  let flags ← readFlags accountCount request.val.metas.val
  let signedMetas ← observe (resolveMetas accounts accountCount request.val.metas.val)
  let signature ← observe (signed w (l receipt.idx) loaded.record.key
    (header.val.val ++ executeSuffix w flags signedMetas.val ++ request.val.data))
  let next ← decision (basalt_core.execute loaded.vault request.val.nonce request.val.expiry slot signature.val)
  let stored ← store (l vault.idx).data next.val
  let before := executeStored l vault.idx stored.val
  let callMetas ← observe (resolveMetas accounts accountCount request.val.metas.val)
  let invoked ← oracle
    ⟨target.idx, vault.idx, loaded.record.domain, loaded.record.key, loaded.record.bump,
      callMetas.val.entries, request.val.data⟩ before
  let held ← decision (basalt_core.held (before vault.idx).lamports (invoked.ledger vault.idx).lamports)
  return {
    request := request.val, parsed := request.property,
    accountCount, accountCount_eq := accountCountEq,
    uniform := u.property.trans (congrArg Aeneas.Std.Result.ok hu.down),
    writable := writable.down, sponsorSigner := sponsorSigner.down, otherProgram := other.down,
    loaded, header := header.val, header_eq := header.property,
    flags, signedMetas := signedMetas.val, signedMetas_eq := signedMetas.property,
    signature := signature.val, receipt_eq := signature.property,
    next := next.val, core_eq := next.property,
    stored := stored.val, store_eq := stored.property,
    decoded := execute_decode loaded next.val request.val.nonce request.val.expiry slot
      signature.val next.property stored.val stored.property,
    callMetas := callMetas.val, callMetas_eq := callMetas.property,
    invoked, held_eq := by
      have he : held.val = () := Subsingleton.elim _ _
      simpa only [before, executeStored_lamports, he] using held.property
  }

/-- Equality follows from the actual repeated resolver equations, without a repeated guard. -/
theorem Executed.same_resolution (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    x.signedMetas = x.callMetas :=
  Except.ok.inj (x.signedMetas_eq.symm.trans x.callMetas_eq)

/-- A successful execute conserves total ledger lamports. -/
theorem Executed.conservation (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    total x.ledger = total l :=
  x.invoked.permitted.conserved.trans (executeStored_total ..)

/-- This conclusion uses the post-CPI held call, independently of cell ownership. -/
theorem Executed.nondecrease (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    (l vault.idx).lamports.val ≤ (x.ledger vault.idx).lamports.val :=
  (Basalt.held_ok_iff ..).mp x.held_eq

/-- A permitted callee cannot debit any account owned by Basalt. -/
theorem Executed.owned_nondecrease (x : Executed w callee l slot vault receipt target sponsor extras fields)
    (i : Fin n) (owned : (l i).owner = w.program) :
    (l i).lamports.val ≤ (x.ledger i).lamports.val := by
  simpa only [Executed.ledger, executeStored_lamports] using
    (x.invoked.permitted.owned x.otherProgram i ((executeStored_owner ..).trans owned)).2.2

/-- The successful execution certificate satisfies the extracted core execute-success facts. -/
theorem Executed.core_facts (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    Basalt.WalletExecuteFacts x.loaded.vault x.request.nonce x.request.expiry slot x.signature x.next :=
  Basalt.wallet_execute_success _ _ _ _ _ _ x.core_eq

/-- Basalt-owned bytes after store cannot be changed by this distinct target. -/
theorem Executed.basalt_preserved (x : Executed w callee l slot vault receipt target sponsor extras fields)
    (i : Fin n) (owned : (l i).owner = w.program) :
    (x.ledger i).owner = w.program ∧
      (x.ledger i).data = (executeStored l vault.idx x.stored i).data := by
  have h := x.invoked.permitted.owned x.otherProgram i ((executeStored_owner ..).trans owned)
  exact ⟨h.1.trans ((executeStored_owner ..).trans owned), h.2.1⟩

/-- The receipt equation binds the same resolved addresses that are passed to CPI. -/
theorem Executed.signed_invocation (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    signed w (l receipt.idx) x.loaded.record.key
      (x.header.val ++ executeSuffix w x.flags x.callMetas ++ x.request.data) = .ok true := by
  rw [← x.same_resolution]
  exact x.receipt_eq.trans (congrArg Except.ok x.core_facts.authorized)

/-- The successful execute output retains the stored vault bytes despite the permitted CPI. -/
theorem Executed.vault_data (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    (x.ledger vault.idx).data = x.stored := by
  have h := (x.basalt_preserved vault.idx x.loaded.owned).2
  simpa only [executeStored, put_here] using h

/-- The final ledger decodes the advanced nonce and cleared plan, preserving domain/key/bump. -/
theorem Executed.decoder (x : Executed w callee l slot vault receipt target sponsor extras fields) :
    basalt_core.decode (x.ledger vault.idx).data = .ok (some { x.loaded.record with
      nonce := x.next.nonce, extended := x.next.extended,
      head := x.next.head, expiry := x.next.expiry }) := by
  rw [x.vault_data]
  exact x.decoded

/-- During a permitted execute, any other Basalt-owned account retains owner and bytes. -/
theorem Executed.basalt_other (x : Executed w callee l slot vault receipt target sponsor extras fields)
    (i : Fin n) (owned : (l i).owner = w.program) (other : i ≠ vault.idx) :
    (x.ledger i).owner = (l i).owner ∧ (x.ledger i).data = (l i).data := by
  have h := x.basalt_preserved i owned
  exact ⟨h.1.trans owned.symm, by simpa only [executeStored, put_other _ _ _ _ other] using h.2⟩

/-- Unpassed and read-only cells are unchanged by CPI; store affects only the vault. -/
theorem Executed.unchanged (x : Executed w callee l slot vault receipt target sponsor extras fields)
    (i : Fin n) (other : i ≠ vault.idx)
    (unwritten : ¬ (Call.writes
      ⟨target.idx, vault.idx, x.loaded.record.domain, x.loaded.record.key,
        x.loaded.record.bump, x.callMetas.entries, x.request.data⟩ i)) :
    x.ledger i = l i := by
  have h := x.invoked.permitted.untouched i unwritten
  simpa only [Executed.ledger, executeStored, put_other _ _ _ _ other] using h

end Basalt.Shell
