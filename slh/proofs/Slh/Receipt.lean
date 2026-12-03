import Slh.Public

set_option linter.concreteInstances false
open Aeneas Aeneas.Std Result WP basalt_slh
namespace Slh.Receipt

theorem proves_wrong_length (state : Slice U8) (key binding : Array U8 32#usize)
    (h : state.length ≠ 93) : receipt.proves state key binding = .ok false := by
  unfold receipt.proves
  have hn : Slice.len state ≠ receipt.RECEIPT_LEN := by
    simp only [receipt.RECEIPT_LEN]
    scalar_tac
  simp [hn]

theorem proves_length_81 (state : Slice U8) (key binding : Array U8 32#usize)
    (h : state.length = 81) : receipt.proves state key binding = .ok false :=
  proves_wrong_length state key binding (by omega)

theorem proves_length_121 (state : Slice U8) (key binding : Array U8 32#usize)
    (h : state.length = 121) : receipt.proves state key binding = .ok false :=
  proves_wrong_length state key binding (by omega)

variable [HashModel]

theorem start_wrong_length (state : Slice U8) (key : Array U8 32#usize)
    (ctx msg head : Slice U8) (h : state.length ≠ 93) :
    receipt.start state key ctx msg head = .ok (.Err .State, state) := by
  unfold receipt.start
  have hn : Slice.len state ≠ receipt.RECEIPT_LEN := by
    simp only [receipt.RECEIPT_LEN]
    scalar_tac
  simp [hn]

theorem step_wrong_length (state layers : Slice U8) (h : state.length ≠ 93) :
    receipt.step state layers = .ok (.Err .State, state) := by
  unfold receipt.step
  have hn : Slice.len state ≠ receipt.RECEIPT_LEN := by
    simp only [receipt.RECEIPT_LEN]
    scalar_tac
  simp [hn]

inductive Reachable [HashModel] : Slice U8 → Prop where
  | start (initial : Slice U8) (key : Array U8 32#usize) (ctx msg head out : Slice U8)
      (success : receipt.start initial key ctx msg head = .ok (.Ok (), out)) : Reachable out
  | step (state layers out : Slice U8) (reachable : Reachable state)
      (success : receipt.step state layers = .ok (.Ok (), out)) : Reachable out

omit [HashModel] in
theorem proves_spec (state : Slice U8) (key binding : Array U8 32#usize) :
    receipt.proves state key binding ⦃ r => r ↔ state.length = 93 ∧ state.val[0]! = 8#u8 ∧
      state.val.slice 1 33 = key.val ∧ state.val.slice 33 65 = binding.val ⦄ := by
  by_cases hl : state.length = 93
  · have hn : state.len = receipt.RECEIPT_LEN := by unfold receipt.RECEIPT_LEN; scalar_tac
    have hh : Slice.index_usize state 0#usize = .ok state.val[0]! := by
      have hb : 0 < state.val.length := by change 0 < state.length; omega
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hb]
    have hv : receipt.VERIFIED = .ok 8#u8 := by unfold receipt.VERIFIED LAYERS; rfl
    simp only [receipt.proves, hn, ite_true, hh, hv, bind_ok]
    split
    · step*
    · simp_all
  · rw [proves_wrong_length state key binding hl]
    simp [hl]

omit [HashModel] in
theorem proves_result (state : Slice U8) (key binding : Array U8 32#usize) :
    receipt.proves state key binding = .ok (decide (state.length = 93 ∧ state.val[0]! = 8#u8 ∧
      state.val.slice 1 33 = key.val ∧ state.val.slice 33 65 = binding.val)) := by
  apply Verification.eq_ok_of_spec
  apply spec_mono (proves_spec state key binding)
  intro r hr
  exact Bool.eq_iff_iff.mpr (hr.trans (by simp))

omit [HashModel] in
theorem proves_wrong_stage (state : Slice U8) (key binding : Array U8 32#usize)
    (hs : state.val[0]! ≠ 8#u8) : receipt.proves state key binding = .ok false := by
  rw [proves_result]
  simp only [hs, false_and, and_false, decide_false]

omit [HashModel] in
theorem blank_never_proves (state : Slice U8) (key binding : Array U8 32#usize)
    (blank : state.val = List.replicate 93 0#u8) :
    receipt.proves state key binding = .ok false := by
  rw [proves_result]
  simp [blank]

theorem start_error_unchanged (state out : Slice U8) (key : Array U8 32#usize)
    (ctx msg head : Slice U8) (fault : receipt.Fault)
    (fail : receipt.start state key ctx msg head = .ok (.Err fault, out)) : out = state := by
  have h := Public.start_total state key ctx msg head
  simpa only [fail, spec_ok] using h

theorem step_error_unchanged (state layers out : Slice U8) (fault : receipt.Fault)
    (fail : receipt.step state layers = .ok (.Err fault, out)) : out = state := by
  have h := Public.step_total state layers
  simpa only [fail, spec_ok] using h

theorem reachable_shape (state : Slice U8) (h : Reachable state) :
    state.length = 93 ∧ 1 ≤ state.val[0]!.val ∧ state.val[0]!.val ≤ 8 := by
  cases h with
  | start initial key ctx msg head out ok =>
    simpa only [ok, spec_ok] using Public.start_total initial key ctx msg head
  | step state layers out _ ok =>
    simpa only [ok, spec_ok] using Public.step_total state layers

theorem step_terminal (state layers : Slice U8) (stage : state.val[0]! = 8#u8) :
    receipt.step state layers = .ok (.Err .State, state) := by
  by_cases hl : state.length = 93
  · have hn : state.len = receipt.RECEIPT_LEN := by unfold receipt.RECEIPT_LEN; scalar_tac
    have hh : Slice.index_usize state 0#usize = .ok state.val[0]! := by
      have hb : 0 < state.val.length := by change 0 < state.length; omega
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hb]
    have hv : receipt.VERIFIED = .ok 8#u8 := by unfold receipt.VERIFIED LAYERS; rfl
    simp [receipt.step, hn, hh, hv, stage]
  · exact step_wrong_length state layers hl

end Slh.Receipt
