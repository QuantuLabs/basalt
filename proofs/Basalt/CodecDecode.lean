import Basalt.Codec
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result
namespace Basalt
/-- Byte layout of Rust `decode`; account ownership and PDA checks are external. -/
def RecordLayout (state : Slice U8) (r : basalt_core.Record) : Prop :=
  r.domain.val = state.val.extract 8 40 ∧
  r.key.val = state.val.extract 40 72 ∧
  (∃ bs : Array U8 8#usize, bs.val = state.val.extract 72 80 ∧
    r.nonce = core.num.U64.from_le_bytes bs) ∧
  state.val[80]? = some r.bump ∧
  r.extended = decide (state.length = 121) ∧
  (if state.length = 121 then
    r.head.val = state.val.extract 81 113 ∧
    ∃ bs : Array U8 8#usize, bs.val = state.val.extract 113 121 ∧
      r.expiry = core.num.U64.from_le_bytes bs
   else r.head = Array.repeat 32#usize 0#u8 ∧ r.expiry = 0#u64)
/-- Rust `decode` — exact length/magic acceptance and exact field layout. The shell checks account
identity. -/
theorem decode_spec (state : Slice U8) :
    basalt_core.decode state ⦃ result =>
      match result with
      | none => ¬ ((state.length = 81 ∨ state.length = 121) ∧
          state.val.take 8 = basalt_core.MAGIC.val)
      | some r => (state.length = 81 ∨ state.length = 121) ∧
          state.val.take 8 = basalt_core.MAGIC.val ∧ RecordLayout state r ⦄ := by
  unfold basalt_core.decode
  simp only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]
  simp only [basalt_core.PLAN_VAULT_LEN, basalt_core.VAULT_LEN]
  split <;> (try split)
  all_goals repeat' step
  all_goals simp_all [Slice.len, Slice.length, RecordLayout, Slice.eq_iff, Array.to_slice, List.slice]
  all_goals split
  all_goals repeat' step
  all_goals simp_all [Slice.len, Slice.length, RecordLayout, Slice.eq_iff, Array.to_slice, List.slice]
  · have hs : state.length = 121 := by
      have hh : Slice.len state = 121#usize := by assumption
      have hv := congrArg UScalar.val hh
      simpa [Slice.len, Slice.length] using hv
    simp_all [Slice.length]
    constructor
    · exact ⟨_, ‹_›, rfl⟩
    · exact ⟨_, ‹_›, rfl⟩
  · exact ⟨_, ‹_›, rfl⟩
/-- Rust `decode` — exact acceptance is determined solely by length and magic. The shell checks
account identity. -/
theorem decode_accepts_iff (state : Slice U8) :
    (∃ r, basalt_core.decode state = ok (some r)) ↔
      (state.length = 81 ∨ state.length = 121) ∧
        state.val.take 8 = basalt_core.MAGIC.val := by
  have h := decode_spec state
  obtain ⟨result, eq, post⟩ : ∃ result, basalt_core.decode state = ok result ∧
      (match result with
       | none => ¬ ((state.length = 81 ∨ state.length = 121) ∧
           state.val.take 8 = basalt_core.MAGIC.val)
       | some r => (state.length = 81 ∨ state.length = 121) ∧
           state.val.take 8 = basalt_core.MAGIC.val ∧ RecordLayout state r) := by
    cases he : basalt_core.decode state <;> simp_all
  cases result with
  | none => simp_all
  | some r => simp_all
/-- Rust `decode` — every base record has zero plan fields, regardless of earlier inputs. The shell
checks account identity. -/
theorem decode_base_plan_zero (state : Slice U8) (r : basalt_core.Record)
    (size : state.length = 81) (accepted : basalt_core.decode state = ok (some r)) :
    r.extended = false ∧ r.head = Array.repeat 32#usize 0#u8 ∧ r.expiry = 0#u64 := by
  have h := decode_spec state
  rw [accepted] at h
  simp only [WP.spec_ok] at h
  have layout := h.2.2
  simp_all [RecordLayout]
end Basalt
