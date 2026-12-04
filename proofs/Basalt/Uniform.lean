/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
import BasaltCore

/-! # Invocation metadata uniformity

Characterizes metadata uniformity as equality of complete metadata bytes whenever their low six
account-index bits agree, and proves totality and exact true and false results for the extracted
byte predicate.
-/

open Aeneas Aeneas.Std Result WP basalt_core
namespace Basalt
/-- Rust `uniform`: pairwise equality when low six index bits agree; no account resolution. -/
def Uniform (s : Slice U8) : Prop :=
  ∀ i j : Nat, ∀ hi : i < s.length, ∀ hj : j < s.length,
    s[i] &&& 63#u8 = s[j] &&& 63#u8 → s[i] = s[j]
private def Row (s : Slice U8) (i : Nat) (hi : i < s.length) (start : Nat) : Prop :=
  ∀ j : Nat, ∀ hj : j < s.length, start ≤ j →
    s[i] &&& 63#u8 = s[j] &&& 63#u8 → s[i] = s[j]
/-- The inner loop of Rust `uniform_suffix` checks every remaining pair for a fixed index. Its
caller supplies the index and bounds. -/
private theorem suffix_spec (s : Slice U8) (i start : Usize) (hi : i.val < s.length)
    (hs : start.val ≤ s.length) :
    uniform_suffix_loop s i start ⦃ b => (b = true ↔ Row s i.val hi start.val) ⦄ := by
  have one : (1#usize).val = 1 := rfl
  unfold uniform_suffix_loop
  apply loop.spec_decr_nat (fun j => s.length - j.val)
    (fun j => start.val ≤ j.val ∧ j.val ≤ s.length ∧
      ∀ k : Nat, ∀ hk : k < s.length, start.val ≤ k → k < j.val →
        s[i.val] &&& 63#u8 = s[k] &&& 63#u8 → s[i.val] = s[k])
  · intro j inv
    unfold uniform_suffix_loop.body
    by_cases hj : j.val < s.length
    · have hlt : j < Slice.len s := by simpa using hj
      simp only [hlt, ↓reduceIte]
      step
      simp only [lift, bind_ok]
      step
      subst_vars
      split
      · split
        · simp only [spec_ok, Bool.false_eq_true, false_iff]
          intro row
          have eq := row j.val hj inv.1 ‹_›
          simp_all
        · have hb : j.val + (1#usize).val ≤ UScalar.max .Usize := by
            have bound : s.length ≤ UScalar.max .Usize := by
              simpa only [UScalar.max_USize_eq] using s.length_ineq
            omega
          apply spec_bind (UScalar.add_spec hb)
          intro next hn
          simp only [spec_ok]
          refine ⟨by omega, by omega, ?_, by omega⟩
          ·
            intro k hk hstart hend heq
            by_cases hkj : k < j.val
            · exact inv.2.2 k hk hstart hkj heq
            · have : k = j.val := by omega
              subst k
              simp_all
              exact (UScalar.eq_equiv _ _).mpr ‹_›
      · have hb : j.val + (1#usize).val ≤ UScalar.max .Usize := by
          have bound : s.length ≤ UScalar.max .Usize := by
            simpa only [UScalar.max_USize_eq] using s.length_ineq
          omega
        apply spec_bind (UScalar.add_spec hb)
        intro next hn
        simp only [spec_ok]
        refine ⟨by omega, by omega, ?_, by omega⟩
        ·
          intro k hk hstart hend heq
          by_cases hkj : k < j.val
          · exact inv.2.2 k hk hstart hkj heq
          · have : k = j.val := by omega
            subst k
            contradiction
    · have hlt : ¬ j < Slice.len s := by simpa using hj
      simp only [hlt, ↓reduceIte, spec_ok, true_iff]
      intro k hk hstart heq
      exact inv.2.2 k hk hstart (by omega) heq
  · exact ⟨le_rfl, hs, by intros; omega⟩
private def Ordered (s : Slice U8) : Prop :=
  ∀ i : Nat, ∀ hi : i < s.length, Row s i hi (i + 1)
/-- Checking ordered index pairs suffices for Rust `uniform`. The comparison concerns metadata
bytes alone. -/
private theorem ordered_iff (s : Slice U8) : Ordered s ↔ Uniform s := by
  constructor
  · intro h i j hi hj eq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h i hi j hj (by omega) eq
    · subst j; rfl
    · exact (h j hj i hi (by omega) eq.symm).symm
  · intro h i hi j hj _ eq
    exact h i j hi hj eq
/-- Both loops in Rust `uniform` terminate and decide pairwise flag consistency. Resolving
accounts is external. -/
private theorem uniform_spec (s : Slice U8) :
    uniform s ⦃ b => (b = true ↔ Uniform s) ⦄ := by
  have one : (1#usize).val = 1 := rfl
  have bound : s.length ≤ UScalar.max .Usize := by
    simpa only [UScalar.max_USize_eq] using s.length_ineq
  unfold uniform uniform_loop
  apply loop.spec_decr_nat (fun i => s.length - i.val)
    (fun i => i.val ≤ s.length ∧
      ∀ k : Nat, ∀ hk : k < s.length, k < i.val → Row s k hk (k + 1))
  · intro i inv
    unfold uniform_loop.body
    by_cases hi : i.val < s.length
    · have hlt : i < Slice.len s := by simpa using hi
      simp only [hlt, ↓reduceIte]
      have hb : i.val + (1#usize).val ≤ UScalar.max .Usize := by omega
      have hsuffix : uniform_suffix s i ⦃ b => (b = true ↔ Row s i.val hi (i.val + 1)) ⦄ := by
        unfold uniform_suffix
        apply spec_bind (UScalar.add_spec hb)
        intro next hn
        have h := suffix_spec s i next hi (by omega)
        simpa only [hn, one] using h
      apply spec_bind hsuffix
      intro b row
      cases b
      · simp only [Bool.false_eq_true, false_iff] at row
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
        intro all
        apply row
        have r := (ordered_iff s).mpr all i.val hi
        exact r
      · simp only [true_iff] at row
        simp only [↓reduceIte]
        apply spec_bind (UScalar.add_spec hb)
        intro next' hn'
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk hki
        by_cases h : k < i.val
        · exact inv.2 k hk h
        · have : k = i.val := by omega
          subst k
          exact row
    · have hlt : ¬ i < Slice.len s := by simpa using hi
      simp only [hlt, ↓reduceIte, spec_ok, true_iff]
      apply (ordered_iff s).mp
      intro k hk
      exact inv.2 k hk (by omega)
  · exact ⟨by simp, by intro k hk h; simp at h⟩
/-- For every metadata slice, uniform returns a Boolean indicating whether entries with the same
low-six-bit index agree. -/
theorem uniform_total (s : Slice U8) :
    ∃ b, uniform s = ok b ∧ (b = true ↔ Uniform s) := by
  have h := uniform_spec s
  cases e : uniform s <;> simp_all
/-- Uniform returns true exactly when metadata entries sharing a low-six-bit index agree. -/
theorem uniform_true_iff (s : Slice U8) : uniform s = ok true ↔ Uniform s := by
  obtain ⟨b, hb, hp⟩ := uniform_total s
  cases b <;> simp_all
/-- Uniform returns false exactly when some metadata entries sharing a low-six-bit index disagree.
-/
theorem uniform_false_iff (s : Slice U8) : uniform s = ok false ↔ ¬ Uniform s := by
  obtain ⟨b, hb, hp⟩ := uniform_total s
  cases b <;> simp_all

end Basalt
