/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.Link
import Solanalib.Runtime

/-! # Accounts and invocation inputs

The views used by `process_instruction` in `program/src/lib.rs` (2d148fe1) come
from a bounded transaction account and an ordered invocation frame. The Shell hash,
PDA search, rent and slot below take their inputs from one runtime environment.
Account rent epochs, instruction-stack metadata and bank fees are outside the cell projection.
-/

open Aeneas.Std Solanalib.Runtime

namespace Basalt.RuntimeBridge

/-- The SDK slice contents as extracted Rust bytes. -/
def shellBytes (bs : Bytes) : Shell.Bytes := bs.map fun b => ⟨b.toBitVec⟩

/-- Reading runtime bytes back through the verifier byte adapter preserves every byte. -/
@[simp] theorem runtime_bytes (bs : Bytes) : Slh.bytes (shellBytes bs) = bs := by
  simp [shellBytes, Slh.bytes, List.map_map, Function.comp_def]

/-- The reverse byte conversion also preserves every byte. -/
@[simp] theorem shell_bytes (bs : Shell.Bytes) : shellBytes (Slh.bytes bs) = bs := by
  simp [shellBytes, Slh.bytes, List.map_map, Function.comp_def]

/-- All 32 bytes of an extracted address, in their original order. -/
def pubkey (a : Shell.Addr) : Pubkey :=
  ⟨Slh.bytes a.val, by simp [Slh.bytes]⟩

/-- The fixed-size address read through the account view. -/
def address (k : Pubkey) : Shell.Addr :=
  Array.from (shellBytes k.bytes) (by simp [shellBytes, k.length_eq])

/-- Decoding and encoding is the identity even for the System program address. -/
@[simp] theorem pubkey_address (k : Pubkey) : pubkey (address k) = k := by
  cases k
  simp [pubkey, address]

/-- Encoding and decoding preserves the extracted address. -/
@[simp] theorem address_pubkey (a : Shell.Addr) : address (pubkey a) = a := by
  apply (Array.eq_iff ..).2
  simp [address, pubkey]

/-- The Shell and loader agree on the zero owner. -/
@[simp] theorem system_pubkey : pubkey Shell.systemId = Ids.systemProgram := by decide

/-- The verifier and the runtime use the same SHA-256 function on concatenated slices. -/
@[instance_reducible] def hashModel (P : Prims) : Slh.HashModel where
  sha256 bs := ⟨(P.sha256 bs).toArray, by simp [P.sha256_length]⟩

/-- The linked verifier, the seeded receipt check and the runtime hash the same bytes. -/
theorem linked_hash (P : Prims) (bs : Shell.Bytes) :
    (pubkey ((@Link.linkedCrypto (hashModel P)).sha256 bs)).bytes = P.sha256 (Slh.bytes bs) := by
  change Slh.bytes (Link.sha256 (hm := hashModel P) bs).val = _
  simp only [Link.sha256, Array.from_val]
  change Slh.bytes (shellBytes _) = _
  rw [runtime_bytes]
  exact List.toList_toArray

/-- Vault PDA seed prefix from the program, before the one-byte bump. -/
def seeds (domain key : Shell.Addr) : List Bytes :=
  [strBytes "quantu-keep-v1", (pubkey domain).bytes, (pubkey key).bytes]

/-- Stored-bump lookup used by the vault loader and by signed invocation. -/
def derivePda (P : Prims) (pid domain key : Shell.Addr) (b : U8) : Option Shell.Addr :=
  ((createProgramAddress P (seeds domain key ++ [[UInt8.ofBitVec b.bv]]) (pubkey pid)).toOption).map
    address

/-- The runtime search result as an extracted key and bump. -/
def findPda (P : Prims) (pid domain key : Shell.Addr) : Option (Shell.Addr × U8) :=
  (findProgramAddress P (seeds domain key) (pubkey pid)).map fun (k, b) =>
    (address k, ⟨BitVec.ofNat 8 b⟩)

/-- The successful descending runtime search identifies its last trial and excludes
every larger candidate it examined. -/
private theorem search_result (P : CryptoPrimitives) (ss : List Bytes) (pid : Bytes)
    {limit bump : Nat} {raw : Bytes}
    (found : findProgramAddressBytes.go P ss pid limit = some (raw, bump)) :
    bump ≤ limit ∧ createProgramAddressBytes P (ss ++ [[UInt8.ofNat bump]]) pid = .ok raw ∧
    ∀ j, bump < j → j ≤ limit →
      (createProgramAddressBytes P (ss ++ [[UInt8.ofNat j]]) pid).toOption = none := by
  induction limit with
  | zero => cases found
  | succ limit ih =>
    unfold findProgramAddressBytes.go at found
    split at found
    · cases found
      exact ⟨Nat.le_refl _, by assumption, fun _ hj h => False.elim (by omega)⟩
    · rename_i e refused
      obtain ⟨hl, ok, above⟩ := ih found
      refine ⟨by omega, ok, fun j lower upper => ?_⟩
      rcases Nat.eq_or_lt_of_le upper with rfl | smaller
      · rw [refused]; rfl
      · exact above j lower (by omega)

/-- A successful search returns the greatest derivable bump, including comparison
with a supplied bump of zero. -/
theorem find_pda_canonical (P : Prims) (pid domain key a : Shell.Addr) (b : U8)
    (found : findPda P pid domain key = some (a, b)) :
    derivePda P pid domain key b = some a ∧
    ∀ b' a', derivePda P pid domain key b' = some a' → b'.val ≤ b.val := by
  unfold findPda findProgramAddress findProgramAddressBytes at found
  generalize he : findProgramAddressBytes.go P.toCryptoPrimitives (seeds domain key)
      (pubkey pid).bytes 255 = result at found
  cases result with
  | none => cases found
  | some pair =>
    rcases pair with ⟨raw, bump⟩
    cases found
    obtain ⟨hb, ok, above⟩ := search_result _ _ _ he
    constructor
    · change ((createProgramAddressBytes _ _ _).map Pubkey.ofBytes).toOption.map address = _
      rw [show UInt8.ofBitVec (BitVec.ofNat 8 bump) = UInt8.ofNat bump from rfl, ok]
      rfl
    · intro other a' success
      have value : (BitVec.ofNat 8 bump).toNat = bump :=
        Nat.mod_eq_of_lt (by omega : bump < 2 ^ 8)
      change other.val ≤ (BitVec.ofNat 8 bump).toNat
      rw [value]
      by_contra later
      have bound : other.val < 256 := other.bv.isLt
      have impossible := above other.val (by omega) (by omega)
      have byteEq : UInt8.ofNat other.val = UInt8.ofBitVec other.bv := by
        apply UInt8.toBitVec_inj.mp
        exact BitVec.ofNat_toNat 8 other.bv
      rw [byteEq] at impossible
      unfold derivePda createProgramAddress at success
      cases h : createProgramAddressBytes P.toCryptoPrimitives
          (seeds domain key ++ [[UInt8.ofBitVec other.bv]]) (pubkey pid).bytes with
      | error e => rw [h] at success; cases success
      | ok x => rw [h] at impossible; cases impossible

/-- The u64 read by the SDK. Equality to the natural-number input requires the width bound. -/
def word64 (v : Nat) : U64 := ⟨BitVec.ofNat 64 v⟩

/-- The SDK conversion is exact for every representable runtime value. -/
theorem word64_val {v : Nat} (fits : v < U64_LIMIT) : (word64 v).val = v :=
  Nat.mod_eq_of_lt fits

/-- The Shell world for the loaded program and transaction's unique address list. -/
def shellWorld (rt : World) (keys : List Pubkey) (unique : keys.Nodup)
    (pid : Pubkey) (program : pid ≠ Ids.systemProgram) : Shell.World keys.length where
  addr i := address (keys.get i)
  distinct := by
    intro i j eq
    exact unique.get_inj_iff.mp (by simpa only [pubkey_address] using congrArg pubkey eq)
  program := address pid
  program_distinct := by
    intro eq
    exact program (by simpa only [pubkey_address, system_pubkey] using congrArg pubkey eq)
  crypto := @Link.linkedCrypto (hashModel rt.prims)
  findPda := findPda rt.prims
  derivePda := derivePda rt.prims
  rent len := word64 (rt.prof.rent.minBalance len)

/-- The Shell canonical-bump condition is a consequence of the runtime search. -/
theorem world_canonical (rt : World) (ks : List Pubkey) (u : ks.Nodup) (pid : Pubkey)
    (p : pid ≠ Ids.systemProgram) : Shell.Canonical (shellWorld rt ks u pid p) :=
  find_pda_canonical rt.prims

/-- The rent profile and the bank's Clock project without u64 wrap at a successful read. -/
theorem rent_clock (rt : World) (ks : List Pubkey) (u : ks.Nodup) (pid : Pubkey)
    (p : pid ≠ Ids.systemProgram) (len : Nat) (wf : rt.WF)
    (rentFits : rt.prof.rent.minBalance len < U64_LIMIT)
    (clockFits : rt.sysvars.clock.slot < U64_LIMIT) :
    ((shellWorld rt ks u pid p).rent len).val = rt.prof.rent.minBalance len ∧
    (word64 rt.sysvars.clock.slot).val = rt.sysvars.clock.slot ∧
    rt.sysvars.rent = rt.prof.rent.toSysvar ∧
    (∃ d, rt.sysvars.data Ids.sysvarClock = some d ∧ rt.sysvars.clock.encode <+: d) ∧
    ∃ d, rt.sysvars.data Ids.sysvarRent = some d ∧ rt.sysvars.rent.bincode <+: d :=
  ⟨word64_val rentFits, word64_val clockFits, wf.rent, wf.sysvars.1, wf.sysvars.2.1⟩

/-- The application fields of one transaction account at a loader boundary. -/
structure CellRep (c : Shell.Cell) (a : Account) : Prop where
  owner : a.owner = pubkey c.owner
  balance : a.lamports = c.lamports.val
  data : a.data = Slh.bytes c.data.val
  executable : a.executable = c.executable

/-- The account table has exactly one runtime key and record per Shell position. -/
structure Represents {n : Nat} (w : Shell.World n) (l : Shell.Ledger n) (s : TxState) : Prop where
  keyCount : s.keys.length = n
  accountCount : s.accts.length = n
  key : ∀ i, s.key i.val = pubkey (w.addr i)
  cell : ∀ i, CellRep (l i) (s.acct i.val)

/-- Decode the logical data slice of a loaded runtime account. -/
def shellCell (a : Account) (h : a.WF) : Shell.Cell where
  owner := address a.owner
  lamports := word64 a.lamports
  data := Slice.from (shellBytes a.data) (by
    simp only [shellBytes, List.length_map]
    exact h.2.1.trans (by change 10485760 ≤ Usize.max; scalar_tac))
  executable := a.executable

/-- Every well-formed runtime account has an exact cell projection. -/
theorem shell_cell_rep (a : Account) (h : a.WF) : CellRep (shellCell a h) a :=
  ⟨(pubkey_address _).symm, (word64_val h.1).symm, by simp [shellCell], rfl⟩

/-- Every in-range account in a well-formed, uniquely keyed table has a represented ledger. -/
theorem represented_entry (rt : World) (s : TxState) (u : s.keys.Nodup)
    (count : s.accts.length = s.keys.length) (wf : ∀ i : Fin s.keys.length, (s.acct i.val).WF)
    (pid : Pubkey) (p : pid ≠ Ids.systemProgram) :
    Represents (shellWorld rt s.keys u pid p) (fun i => shellCell _ (wf i)) s := by
  refine ⟨rfl, count, ?_, fun i => shell_cell_rep _ (wf i)⟩
  intro i
  simp [shellWorld, TxState.key, List.getD_eq_getElem?_getD]

/-- Runtime flags at the same transaction index as an extracted instruction reference. -/
def instrAcct {n : Nat} (r : Shell.Ref n) : InstrAcct := ⟨r.idx.val, r.signer, r.writable⟩

/-- Decode every invocation position, including repeated positions, without a default account. -/
def frameRefs (n : Nat) (f : Frame) (valid : ∀ a ∈ f.accounts, a.txIdx < n) :
    List (Shell.Ref n) :=
  f.accounts.attach.map fun a => ⟨⟨a.val.txIdx, valid _ a.property⟩, a.val.writable, a.val.signer⟩

/-- Re-encoding the references preserves ordered indices and both effective privilege bits. -/
theorem frame_refs (n : Nat) (f : Frame) (v : ∀ a ∈ f.accounts, a.txIdx < n) :
    (frameRefs n f v).map instrAcct = f.accounts := by
  simp [frameRefs, instrAcct, List.map_map, Function.comp_def]

/-- The Shell duplicate check accepts exactly the frames with distinct transaction indices. -/
theorem frame_nodup (n : Nat) (f : Frame) (v : ∀ a ∈ f.accounts, a.txIdx < n) :
    ((frameRefs n f v).map Shell.Ref.idx).Nodup ↔ (f.accounts.map InstrAcct.txIdx).Nodup := by
  have eq := congrArg (List.map InstrAcct.txIdx) (frame_refs n f v)
  rw [← eq, List.map_map]
  exact (List.nodup_map_iff (f := Fin.val) Fin.val_injective).symm.trans
    (by rw [List.map_map]; rfl)

/-- At the instruction boundary, the current program, payload, ordered references and
all accounts come from a single frame and transaction. -/
theorem represented_invocation (rt : World) (s : TxState) (f : Frame)
    (u : s.keys.Nodup) (count : s.accts.length = s.keys.length)
    (wf : ∀ i : Fin s.keys.length, (s.acct i.val).WF)
    (programIdx : f.programIdx < s.keys.length)
    (p : s.key f.programIdx ≠ Ids.systemProgram)
    (valid : ∀ a ∈ f.accounts, a.txIdx < s.keys.length) :
    let w := shellWorld rt s.keys u (s.key f.programIdx) p
    Represents w (fun i => shellCell _ (wf i)) s ∧
    pubkey w.program = s.keys[f.programIdx] ∧
    (frameRefs _ f valid).map instrAcct = f.accounts ∧ Slh.bytes (shellBytes f.data) = f.data := by
  refine ⟨represented_entry rt s u count wf _ p, ?_, frame_refs _ _ valid, runtime_bytes _⟩
  simp [shellWorld, TxState.key, List.getD_eq_getElem?_getD, programIdx]

/-- A missing ordinary account projects to the empty, nonexecutable System account. -/
theorem Fixtures.missing_cell_witness :
    CellRep ⟨Shell.systemId, 0#u64, Shell.emptyReceiptData, false⟩ Account.missing := by
  exact ⟨system_pubkey.symm, rfl, rfl, rfl⟩

/-- Two ordered views of the same transaction key fail the Shell duplicate check. -/
theorem Fixtures.repeated_frame_witness :
    let a : InstrAcct := ⟨0, false, true⟩
    let f : Frame := ⟨1, [a, a], [7]⟩
    ¬ ((frameRefs 2 f (by simp [f, a])).map Shell.Ref.idx).Nodup := by decide

end Basalt.RuntimeBridge
