import Basalt.ShellBase

open Aeneas Aeneas.Std basalt_core

namespace Basalt.Shell

/-- The owner, executable flag, actual decoder result and stored-bump derivation checked by load. -/
structure Loaded (w : World n) (l : Ledger n) (i : Fin n) where
  record : basalt_core.Record
  owned : (l i).owner = w.program
  nonExecutable : (l i).executable = false
  decoded : basalt_core.decode (l i).data = .ok (some record)
  derived : w.derivePda w.program record.domain record.key record.bump = some (w.addr i)

/-- Correspondence with `program/src/lib.rs`.

| Rust lines | Account model |
| --- | --- |
| 170–173 | Owner then executable flag. |
| 174 | Borrow the data and call the extracted decoder. |
| 175–182 | Derive the address using the stored domain, key and bump, and compare the account address. |
| 183–194 | Combine the record with live lamports. | -/
def load (w : World n) (l : Ledger n) (i : Fin n) : Res (Loaded w l i) := do
  let owned ← check ((l i).owner = w.program) .account
  let nonExecutable ← check ((l i).executable = false) .account
  let decoded ← extracted (basalt_core.decode (l i).data)
  match hr : decoded.val with
  | none => .error .account
  | some record => do
    match hd : w.derivePda w.program record.domain record.key record.bump with
    | none => .error .seeds
    | some address => do
      let same ← check (w.addr i = address) .seeds
      return {
        record
        owned := owned.down
        nonExecutable := nonExecutable.down
        decoded := decoded.property.trans (congrArg Aeneas.Std.Result.ok hr)
        derived := hd.trans (congrArg some same.down.symm)
      }

/-- Lines 183–194: lamports are read from the live ledger cell. -/
def Loaded.vault {w : World n} {l : Ledger n} {i : Fin n}
    (x : Loaded w l i) : basalt_core.Vault := {
  lamports := (l i).lamports
  nonce := x.record.nonce
  extended := x.record.extended
  head := x.record.head
  expiry := x.record.expiry
}

/-- Lines 159–166: exact scope field order. -/
def Loaded.scope {w : World n} {l : Ledger n} {i : Fin n}
    (x : Loaded w l i) : basalt_core.Scope := {
  domain := x.record.domain
  program := w.program
  vault := w.addr i
  key := x.record.key
}

/-- Lines 197–203: call encode once and retain its successful true branch. -/
def store (data : Slice U8) (v : basalt_core.Vault) :
    Res {s : Slice U8 // basalt_core.encode data v = .ok (true, s)} := do
  let encoded ← extracted (basalt_core.encode data v)
  match he : encoded.val with
  | (false, _) => .error .account
  | (true, bytes) =>
    return ⟨bytes, encoded.property.trans (congrArg Aeneas.Std.Result.ok he)⟩

@[simp] theorem Loaded.vault_lamports {w : World n} {l : Ledger n} {i : Fin n}
    (x : Loaded w l i) : x.vault.lamports = (l i).lamports := rfl

/-- The source checks accept every value satisfying the loaded record interface. -/
theorem load_complete {w : World n} {l : Ledger n} {i : Fin n}
    (x : Loaded w l i) : load w l i = .ok x := by
  have hd := x.decoded
  have hx : extracted (basalt_core.decode (l i).data) = .ok ⟨some x.record, hd⟩ := by
    generalize hm : basalt_core.decode (l i).data = m at hd ⊢
    cases hd
    rfl
  simp only [load, check, dite_eq_left x.owned, dite_eq_left x.nonExecutable, hx,
    Bind.bind, Except.bind, pure, Except.pure]
  split
  · rename_i hderive
    have h := x.derived
    rw [hderive] at h
    contradiction
  · rename_i address hderive
    have same := Option.some.inj (hderive.symm.trans x.derived)
    subst address
    rw [dite_eq_left rfl]

/-- The receipt allocation cannot be decoded as a vault. -/
theorem load_refuses_93 (w : World n) (l : Ledger n) (i : Fin n)
    (size : (l i).data.length = 93) : load w l i = .error .account := by
  have hd : basalt_core.decode (l i).data = .ok none := by
    apply Basalt.decode_wrong_length <;>
      simp_all [Slice.len, Slice.length, basalt_core.VAULT_LEN,
        basalt_core.PLAN_VAULT_LEN]
  have hx : extracted (basalt_core.decode (l i).data) = .ok ⟨none, hd⟩ := by
    generalize hm : basalt_core.decode (l i).data = m at hd ⊢
    cases hd
    rfl
  by_cases ho : (l i).owner = w.program <;>
    by_cases he : (l i).executable = false <;>
    simp [load, check, ho, he, hx, Bind.bind, Except.bind]

/-- Every stored result carries the equation of the encode call, without another encode. -/
theorem store_success {data : Slice U8} {v : basalt_core.Vault}
    {out : {s : Slice U8 // basalt_core.encode data v = .ok (true, s)}}
    (_h : store data v = .ok out) : basalt_core.encode data v = .ok (true, out.val) :=
  out.property

end Basalt.Shell
