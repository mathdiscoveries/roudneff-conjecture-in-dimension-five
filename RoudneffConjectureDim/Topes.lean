/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Example
public import RoudneffConjectureDim.Circuits

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Compare the signs on an increasing support with its basis cofactors.
After removing each basis sign, a forbidden restriction alternates. -/
def polarity (r : ℕ) (χ : Finset ℕ → ZMod 2) (x : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  let bit := runIndex x (f i) % 2
  if χ (((range (r+1)).erase i).image f) = 0 then bit else 1-bit

open Classical in
noncomputable def topes (r n : ℕ) (χ : Finset ℕ → ZMod 2) : Finset (Finset ℕ) :=
  (range (n-1)).powerset.filter fun x =>
    ¬ ∃ f : ℕ → ℕ, (∀ i ≤ r, f i < n) ∧ (∀ i < r, f i < f (i+1)) ∧
      ∀ i < r, polarity r χ x f i ≠ polarity r χ x f (i+1)

lemma forces_prefix {r : ℕ} {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1)) :
    (∀ j < r, f j < r) ↔ (∀ j < r, f j = j) := by
  constructor
  · intro h j hj
    have lower (i : ℕ) (hi : i ≤ r) : i ≤ f i := by
      induction i with
      | zero => omega
      | succ i ih => have := ih (by omega); have := inc i (by omega); omega
    have := lower j (by omega)
    have len (i : ℕ) (lo : j ≤ i) (hi : i < r) : f j + (i-j) ≤ f i := by
      induction i with
      | zero => obtain rfl : j = 0 := (by omega); simp
      | succ i ih =>
        by_cases e : j = i+1
        · subst j; simp
        have := ih (by omega) (by omega)
        have := inc i (by omega)
        omega
    have := len (r-1) (by omega) (by omega)
    have := h (r-1) (by omega)
    omega
  intro h i hi; rwa [h i hi]

lemma prefix_bit {r : ℕ} {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1))
    (x : Finset ℕ) (i : ℕ) (hi : i ≤ r) :
    polarity r (singleFlip r) x f i =
    if i = r ∧ (∀ j < r, f j = j) then 1-runIndex x (f i) % 2 else runIndex x (f i) % 2 := by
  classical
  have h : ((range (r+1)).erase i).image f ⊆ range r ↔ i = r ∧ (∀ j < r, f j = j) := by
    rw [← forces_prefix inc]
    simp only [image_subset_iff,mem_erase,mem_range]
    have lower (j : ℕ) (hj : j ≤ r) : j ≤ f j := by
      induction j with
      | zero => omega
      | succ j ih => have := ih (by omega); have := inc j (by omega); omega
    have := lower r le_rfl
    constructor
    · intro g
      have e : i = r := by by_contra ne; have := g r (by omega); omega
      exact ⟨e,fun j hj => g j (by omega)⟩
    rintro ⟨rfl,g⟩ j hj; exact g _ (by omega)
  simp only [polarity,singleFlip,h]; split <;> simp

lemma at_prefix {r : ℕ} (hr : 3 ≤ r) {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1))
    (pref : ∀ i < r, f i = i) (x : Finset ℕ) :
    (∀ i < r, polarity r (singleFlip r) x f i ≠ polarity r (singleFlip r) x f (i+1)) ↔
      (∀ i < r-1, runIndex x i % 2 ≠ runIndex x (i+1) % 2) ∧
      runIndex x (f r) % 2 = runIndex x (r-1) % 2 := by
  have early (i) (hi : i < r) : polarity r (singleFlip r) x f i = runIndex x i % 2 := by
    rw [prefix_bit inc _ _ hi.le,ite_eq_right (by omega),pref i hi]
  have last : polarity r (singleFlip r) x f r = 1 - runIndex x (f r) % 2 := by
    rw [prefix_bit inc _ _ le_rfl,ite_eq_left ⟨rfl,pref⟩]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi; rw [← early i (by omega),← early (i+1) (by omega)]; exact h i (by omega)
    have := h (r-1) (by omega)
    rw [early _ (by omega),show r-1+1=r by omega,last] at this
    omega
  rintro ⟨h,e⟩ i hi
  rw [early i hi]
  by_cases hl : i+1 = r
  · rw [hl,last,e,show i = r-1 by omega]; omega
  rw [early _ (by omega)]
  exact h i (by omega)

theorem changed_topes (r n : ℕ) (hr : 3 ≤ r) (hn : r < n) :
    topes r n (singleFlip r) = mutated r n := by
  classical
  ext x
  simp only [topes,mem_filter,mem_powerset]
  by_cases sub : x ⊆ range (n-1)
  · rw [mutation_circuits r n x hr hn sub,and_iff_right sub,← not_or]
    apply not_congr
    constructor
    · rintro ⟨f,h,inc,test⟩
      by_cases p : ∀ i < r, f i = i
      · right
        obtain ⟨e,g⟩ := (at_prefix hr inc p x).mp test
        have := inc (r-1) (by omega)
        rw [p _ (by omega),show r-1+1=r by omega] at this
        exact ⟨e,f r,by omega,h r le_rfl,g⟩
      left
      refine ⟨f,h,inc,?_,p⟩
      intro i hi
      have := test i hi
      simpa only [prefix_bit inc x i hi.le,prefix_bit inc x (i+1) hi,p,and_false,ite_false] using this
    rintro (⟨f,h,inc,test,p⟩ | ⟨e,j,lo,up,g⟩)
    · refine ⟨f,h,inc,?_⟩
      intro i hi
      simpa only [prefix_bit inc x i hi.le,prefix_bit inc x (i+1) hi,p,and_false,ite_false] using test i hi
    let f := fun i => if i < r then i else j
    have inc : ∀ i < r, f i < f (i+1) := by intro i hi; unfold f; split_ifs <;> omega
    refine ⟨f,?_,inc,(at_prefix hr inc (fun i h => ite_eq_left h) x).mpr ⟨e,?_⟩⟩
    · intro i hi; unfold f; split <;> omega
    simpa [f] using g
  simp only [sub,false_and,false_iff,mutated,mem_insert,mem_erase,mem_words]
  rintro (rfl|⟨_,s,_⟩)
  · exact sub (range_mono (by omega))

noncomputable def number (r n : ℕ) (χ : Finset ℕ → ZMod 2) :=
  (cells n (topes r n χ)).card

end RoudneffConjectureDim
