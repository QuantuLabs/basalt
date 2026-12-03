import Basalt.Encoding
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result
namespace Basalt
/-- Rust `array` — bounded reads return exactly the selected 32 bytes. The caller supplies the byte
slice. -/
@[step] theorem array_spec (bytes : Slice U8) (offset : Usize)
    (bound : offset.val + 32 ≤ bytes.length)
    (fits : offset.val + 32 ≤ Usize.max) :
    basalt_core.array bytes offset ⦃ a =>
      a.val = bytes.val.extract offset.val (offset.val + 32) ⦄ := by
  unfold basalt_core.array
  step
  step
  step
  step
  simp_all [Slice.len, Slice.length, Array.from_slice, List.slice]
/-- Rust `word` — a bounded eight-byte read is total. The caller supplies the byte slice. -/
@[step] theorem word_spec (bytes : Slice U8) (offset : Usize)
    (bound : offset.val + 8 ≤ bytes.length)
    (fits : offset.val + 8 ≤ Usize.max) :
    basalt_core.word bytes offset ⦃ a => ∃ bs : Array U8 8#usize,
      bs.val = bytes.val.extract offset.val (offset.val + 8) ∧
      a = core.num.U64.from_le_bytes bs ⦄ := by
  unfold basalt_core.word
  step
  step
  step
  step
  refine ⟨_, ?_, rfl⟩
  simp_all [Array.from_slice, List.slice]
/-- Rust `encode` — every input returns normally, including refusal branches. The caller supplies
the byte slice. -/
theorem encode_total (state : Slice U8) (vault : basalt_core.Vault) :
    ∃ result, basalt_core.encode state vault = ok result := by
  have h : basalt_core.encode state vault ⦃ _ => True ⦄ := by
    unfold basalt_core.encode
    simp only [basalt_core.PLAN_VAULT_LEN, basalt_core.VAULT_LEN]
    split <;> (try split) <;> (try split) <;> (try simp_all only)
    all_goals repeat' step
    all_goals simp
  cases he : basalt_core.encode state vault <;> simp_all
/-- Rust `encode` — incompatible extension flags refuse without modifying bytes. The caller
supplies the byte slice. -/
theorem encode_mismatch (state : Slice U8) (vault : basalt_core.Vault)
    (h : vault.extended ≠ decide (Slice.len state = basalt_core.PLAN_VAULT_LEN)) :
    basalt_core.encode state vault = ok (false, state) := by
  simp [basalt_core.encode, h]
/-- Rust `decode` — unsupported lengths are rejected before any field read. The caller supplies the
byte slice. -/
theorem decode_wrong_length (state : Slice U8)
    (base : Slice.len state ≠ basalt_core.VAULT_LEN)
    (plan : Slice.len state ≠ basalt_core.PLAN_VAULT_LEN) :
    basalt_core.decode state = ok none := by
  simp [basalt_core.decode, base, plan]
/-- Rust `decode` — the raw signature length cannot be a wallet record. The caller supplies the
byte slice. -/
theorem decode_signature_exclusion (state : Slice U8)
    (size : state.length = 7856) : basalt_core.decode state = ok none := by
  apply decode_wrong_length <;>
    simp_all [Slice.len, Slice.length, basalt_core.VAULT_LEN,
      basalt_core.PLAN_VAULT_LEN, UScalar.eq_equiv]
/-- The slice comparison in Rust `decode` tests exact byte equality. Length validation is handled
by its caller. -/
@[step] theorem magic_ne_spec (a b : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (basalt_core.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b
      ⦃ r => r ↔ a ≠ b ⦄ := by
  apply core.cmp.PartialEq.ne.trait_default.spec
  apply core.slice.cmp.PartialEqSlice.eq_homo_spec
  intro x y
  simp [core.cmp.PartialEqU8]
/-- Rust `decode`: every slice has a normal result; account identity is external. -/
theorem decode_total (state : Slice U8) :
    ∃ result, basalt_core.decode state = ok result := by
  have h : basalt_core.decode state ⦃ _ => True ⦄ := by
    unfold basalt_core.decode
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice.index]
    simp only [basalt_core.PLAN_VAULT_LEN, basalt_core.VAULT_LEN]
    split <;> (try split)
    all_goals repeat' step
    all_goals simp_all [Slice.len, Slice.length]
    all_goals split
    all_goals repeat' step
    all_goals simp_all [Slice.len, Slice.length]
  cases he : basalt_core.decode state <;> simp_all
end Basalt
