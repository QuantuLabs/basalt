/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import Basalt.EntryRoute

/-! # Account checks and instruction envelopes

The loader inputs to `program/src/entry.rs::dispatch` select the same account roles and fields as
`Basalt.Shell.route`. Each selected result retains the entire ledger or the refusal class.
The instruction source is pinned at SHA-256 prefix 17235294f2dd.
-/

open Aeneas Aeneas.Std Result Basalt.Shell basalt

namespace Basalt.EntryLedger

set_option autoImplicit false

variable {n : Nat} {w : World n} {c : Callee n} {o : Oracle w c} {l : Ledger n} {slot : U64}

private theorem to_slice_bound {a : Type} {xs : List a} (small : xs.length ≤ maxAccounts) :
    xs.length ≤ Usize.max := by
  have limit : 64 ≤ Usize.max := by scalar_tac
  exact small.trans limit

private theorem tag_cases (tag : U8) :
    tag = 0#u8 ∨ tag = 1#u8 ∨ tag = 2#u8 ∨ tag = 3#u8 ∨ tag = 4#u8 ∨ tag = 5#u8 ∨
      tag = 6#u8 ∨ tag = 7#u8 ∨ 7 < tag.val := by
  simp only [UScalar.eq_equiv]
  change tag.val = 0 ∨ tag.val = 1 ∨ tag.val = 2 ∨ tag.val = 3 ∨ tag.val = 4 ∨
    tag.val = 5 ∨ tag.val = 6 ∨ tag.val = 7 ∨ 7 < tag.val
  omega

private theorem projection {ε α β γ : Type} (m : Except ε α) (build : α → β) (out : β → γ) :
    Except.map out (build <$> m) = Except.map (fun x => out (build x)) m := by
  cases m <;> rfl

private theorem shell_checks (refs : List (Ref n)) (data : Bytes) :
    Shell.dispatch w c o l slot refs data =
      if b : 0 < refs.length ∧ refs.length ≤ maxAccounts then
        if d : (refs.map Ref.idx).Nodup then
          match data with
          | [] => .error .instruction
          | tag :: f => Except.map Success.ledger (Shell.route w c o l slot tag.val f refs d b.2)
        else .error .argument
      else .error .argument := by
  unfold Shell.dispatch Shell.run
  by_cases b : 0 < refs.length ∧ refs.length ≤ maxAccounts
  · by_cases d : (refs.map Ref.idx).Nodup
    · cases data with
      | nil => simp only [check, dite_eq_left b, dite_eq_left d, Bind.bind, Except.bind]
      | cons tag f =>
        simp only [check, dite_eq_left b, dite_eq_left d, Bind.bind, Except.bind]
        cases Shell.route w c o l slot tag.val f refs d b.2 <;> rfl
    · simp only [check, dite_eq_left b, dite_eq_right d, Bind.bind, Except.bind]
  · simp only [check, dite_eq_right b, Bind.bind, Except.bind]

private theorem shell_unknown (refs : List (Ref n)) (f : Bytes) (tag : U8)
    (fresh : (refs.map Ref.idx).Nodup) (bound : refs.length ≤ maxAccounts) (h : 7 < tag.val) :
    Shell.route w c o l slot tag.val f refs fresh bound = .error .instruction := by
  obtain ⟨k, hk⟩ : ∃ k, tag.val = k + 8 := ⟨tag.val - 8, by omega⟩
  rw [hk]
  rfl

/-- The eight ledger equalities used by the dispatcher congruence theorem. -/
structure HandlerResults (w : World n) {c : Callee n} (o : Oracle w c) (l : Ledger n)
    (slot : U64) : Prop where
  init : ∀ (p v s : Ref n) (f : Slice U8), p.idx ≠ v.idx → p.idx ≠ s.idx → v.idx ≠ s.idx →
    outcome true (entry.initialize (runtime w o slot (some p.idx)) l p v s f) =
      Except.map Initialized.ledger (Shell.initialize w l p v s f.val)
  withdraw : ∀ (v r t : Ref n) (f : Slice U8), v.idx ≠ r.idx →
    outcome false (entry.withdraw (runtime w o slot (some v.idx)) l v r t f) =
      Except.map Withdrawn.ledger (walletWithdraw w l slot v r t f.val)
  authorize : ∀ (v t : Ref n) (f : Slice U8),
    outcome false (entry.authorize (runtime w o slot (some v.idx)) l v t f) =
      Except.map Authorized.ledger (walletAuthorize w l slot v t f.val)
  claim : ∀ (v r : Ref n) (f : Slice U8), v.idx ≠ r.idx →
    outcome false (entry.claim (runtime w o slot (some v.idx)) l v r f) =
      Except.map Claimed.ledger (walletClaim w l slot v r f.val)
  execute : ∀ (v r t : Ref n) (xs : List (Ref n)) (f : Slice U8)
    (bound : (v :: r :: t :: xs).length ≤ maxAccounts),
    ((v :: r :: t :: xs).map Ref.idx).Nodup →
    outcome false (entry.execute (runtime w o slot (some v.idx)) l v r t
      (Slice.from (v :: r :: t :: xs) (to_slice_bound bound)) f) =
      Except.map Executed.ledger (walletExecute w c o l slot v r t xs f.val bound)
  beginReceipt : ∀ (s r : Ref n) (f : Slice U8), s.idx ≠ r.idx →
    outcome false (entry.begin (runtime w o slot (some s.idx)) l s r f) =
      Except.map ReceiptChange.ledger (Shell.beginReceipt w l s r f.val)
  advance : ∀ (s r : Ref n) (f : Slice U8), s.idx ≠ r.idx →
    outcome false (entry.advance (runtime w o slot (some s.idx)) l s r f) =
      Except.map ReceiptChange.ledger (advanceReceipt w l s r f.val)
  close : ∀ (s r : Ref n) (f : Slice U8), s.idx ≠ r.idx →
    outcome false (entry.close (runtime w o slot (some s.idx)) l s r f) =
      Except.map ReceiptChange.ledger (closeReceipt w l s r f.val)

private theorem instruction_val (tag : U8) (f : Slice U8) (fits : f.length < Usize.max) :
    (instruction tag f fits).val = tag :: f.val := by simp [instruction]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
set_option linter.unusedSimpArgs false in
private theorem selected {tag : U8} (handlers : HandlerResults w o l slot)
    (refs : List (Ref n)) (fresh : (refs.map Ref.idx).Nodup)
    (bound : refs.length ≤ maxAccounts) (f : Slice U8) (fits : f.length < Usize.max) :
    dispatch w o l slot (Slice.from refs (to_slice_bound bound)) (instruction tag f fits) =
      Except.map Success.ledger (Shell.route w c o l slot tag.val f.val refs fresh bound) := by
  unfold dispatch
  simp only [instruction_val, Slice.from_val, List.head?_cons, Option.some.injEq]
  rcases tag_cases tag with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | unknown
  case inr.inr.inr.inr.inr.inr.inr.inr =>
    rw [dispatch_unknown _ _ _ _ unknown, shell_unknown _ _ _ _ _ unknown]
    rfl
  all_goals
    rcases refs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨g, xs⟩⟩⟩⟩
  all_goals try
    first
    | rw [dispatch_initialize]
    | rw [dispatch_withdraw]
    | rw [dispatch_authorize]
    | rw [dispatch_claim]
    | rw [dispatch_execute]
    | rw [dispatch_begin]
    | rw [dispatch_advance]
    | rw [dispatch_close]
  all_goals
    have original := fresh
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, List.nodup_nil, not_false_eq_true, not_or,
      true_and, and_true] at fresh
  all_goals try first
    | refine (handlers.init a b d f (by tauto) (by tauto) (by tauto)).trans ?_
    | refine (handlers.withdraw a b d f (by tauto)).trans ?_
    | refine (handlers.authorize a b f).trans ?_
    | refine (handlers.claim a b f (by tauto)).trans ?_
    | refine (handlers.execute a b d [] f bound original).trans ?_
    | refine (handlers.execute a b d (g :: xs) f bound original).trans ?_
    | refine (handlers.beginReceipt a b f (by tauto)).trans ?_
    | refine (handlers.advance a b f (by tauto)).trans ?_
    | refine (handlers.close a b f (by tauto)).trans ?_
  all_goals first
    | (solve | simp only [Shell.route, projection, Success.ledger])
    | (simp [entry.dispatch, instruction, Slice.index_usize, Shell.route,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.drop, projection]; rfl)

/-- Equalities for individual handlers extend to every raw instruction and account slice. -/
theorem raw_congr (handlers : HandlerResults w o l slot)
    (accounts : Slice (Ref n)) (data : Slice U8) :
    raw w o l slot accounts data = Shell.dispatch w c o l slot accounts.val data.val := by
  rw [raw_checks, shell_checks]
  by_cases b : 0 < accounts.length ∧ accounts.length ≤ 64
  · have shellBound : 0 < accounts.val.length ∧ accounts.val.length ≤ maxAccounts := b
    rw [ite_eq_left b, dite_eq_left shellBound]
    by_cases fresh : (accounts.val.map Ref.idx).Nodup
    · rw [ite_eq_left fresh, dite_eq_left fresh]
      cases hd : data.val with
      | nil =>
        have empty : data = Slice.from [] (by scalar_tac) := Slice.ext _ _ (by simpa using hd)
        rw [empty]
        simp only [dispatch, dispatch_empty, outcome_err, errorClass]
      | cons tag bs =>
        have fit : bs.length < Usize.max := by
          have limited := data.length_ineq
          rw [hd, List.length_cons] at limited
          omega
        let fields := Slice.from bs (Nat.le_of_lt fit)
        have fits : fields.length < Usize.max := by simpa [fields] using fit
        have packed : data = instruction tag fields fits := by
          apply Slice.ext
          simpa only [instruction_val, fields, Slice.from_val] using hd
        have h := selected (tag := tag) handlers accounts.val fresh b.2 fields fits
        rw [Slice.val_from] at h
        rw [packed]
        simpa only [fields, Slice.from_val] using h
    · rw [ite_eq_right fresh, dite_eq_right fresh]
  · have shellBound : ¬(0 < accounts.val.length ∧ accounts.val.length ≤ maxAccounts) := b
    rw [ite_eq_right b, dite_eq_right shellBound]

end Basalt.EntryLedger
