/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Range

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- A tournament on the other labels is given by positive triples at the pivot.
The four cofactor signs are χijk, -χpjk, χpik and -χpij. -/
def Balanced (E : Finset ℕ) (p : ℕ → ℕ → Bool) (q : ℕ → ℕ → ℕ → Bool) : Prop :=
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → p i j = !p j i) ∧
  ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, i ≠ j → i ≠ k → j ≠ k →
    (q i j k).toNat + (!p j k).toNat + (p i k).toNat + (!p i j).toNat = 2

/-- Prepend the pivot to the strict order L. -/
def PositiveOrder (E : Finset ℕ) (p : ℕ → ℕ → Bool) (q : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∃ L : ℕ → ℕ → Bool, (∀ i ∈ E, L i i = false) ∧
    (∀ i ∈ E, ∀ j ∈ E, i ≠ j → L i j = !L j i) ∧
    (∀ i ∈ E, ∀ j ∈ E, L i j → p i j) ∧
    ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, L i j → L j k → L i k = true ∧ q i j k = true

theorem rank_three (E : Finset ℕ) (p : ℕ → ℕ → Bool) (q : ℕ → ℕ → ℕ → Bool)
    (h : Balanced E p q) : PositiveOrder E p q := by
  refine ⟨fun i j => decide (i ≠ j) && p i j,by simp,?_,?_,?_⟩
  · intro i hi j hj ne
    simp [ne,ne.symm,h.1 i hi j hj ne]
  · intro i _ j _; simp
  intro i hi j hj k hk ij jk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ij jk
  have ik : i ≠ k := by
    rintro rfl
    have := h.1 i hi j hj ij.1
    simp [ij.2,jk.2] at this
  have test := h.2 i hi j hj k hk ij.1 ik jk.1
  rw [ij.2,jk.2] at test
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  cases a : p i k <;> cases b : q i j k <;> simp [a,b,ik] at test ⊢

end RoudneffConjectureDim
