/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Pivot

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

def projectWord (r : ℕ) (f : ℕ → ℕ) (x : Finset ℕ) : Finset ℕ :=
  (range (r-1)).filter fun i => letter x (f i) ≠ letter x (f (i+1))

lemma at_selected {r : ℕ} {f : ℕ → ℕ} (inc : StrictMonoOn f ↑(range r))
    (y : Finset ℕ) (sub : y ⊆ range (r-1)) (i : ℕ) (hi : i < r) :
    letter (y.image f) (f i) = letter y i := by
  have hs : y ⊆ range r := sub.trans (range_mono (by omega))
  have eq : y.image f ∩ range (f i) = (y ∩ range i).image f := by
    ext k
    constructor
    · intro h
      obtain ⟨h,m⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j,mem_inter.mpr ⟨hj,mem_range.mpr
        ((inc.lt_iff_lt (hs hj) (mem_range.mpr hi)).mp (mem_range.mp m))⟩,rfl⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨h,m⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_image_of_mem f h,mem_range.mpr
      (inc (hs h) (mem_range.mpr hi) (mem_range.mp m))⟩
  unfold letter runIndex
  rw [eq,card_image_of_injOn (fun _ ha _ hb => inc.injOn (hs (mem_inter.mp ha).1)
    (hs (mem_inter.mp hb).1))]

lemma project_flip_at {r n : ℕ} {f : ℕ → ℕ} (inc : StrictMonoOn f ↑(range r))
    (bounds : ∀ j < r, f j < n) (y : Finset ℕ) (j : ℕ) (hj : j < r) :
    projectWord r f (y ∆ mask n (f j)) = projectWord r f y ∆ mask r j := by
  ext i
  unfold projectWord
  rw [mem_symmDiff,mem_filter,mem_filter]
  simp only [show i ∈ mask r j ↔ i < r-1 ∧ (i = j ∨ i+1 = j) by simp [mask],mem_range]
  by_cases hi : i < r-1
  · have a := bounds i (by omega)
    have b := bounds (i+1) (by omega)
    have c : f i = f j ↔ i = j := inc.injOn.eq_iff (mem_range.mpr (by omega)) (mem_range.mpr hj)
    have d : f (i+1) = f j ↔ i+1 = j :=
      inc.injOn.eq_iff (mem_range.mpr (by omega)) (mem_range.mpr hj)
    rw [letter_flip _ _ _ _ a,letter_flip _ _ _ _ b]
    have eq : ∀ x y : ZMod 2, x + 1 = y ↔ x ≠ y := by decide
    have eq' : ∀ x y : ZMod 2, x = y + 1 ↔ x ≠ y := by decide
    simp only [c,d,hi,true_and]
    split_ifs <;> simp [eq,eq'] <;> grind
  simp [hi]

theorem projection (r n : ℕ) (f : ℕ → ℕ) (inc : StrictMonoOn f ↑(range r))
    (bounds : ∀ j < r, f j < n) :
    (∀ y ⊆ range (r-1), projectWord r f (y.image f) = y) ∧
    (∀ y, ∀ w ∈ ball r (projectWord r f y), ∃ z ∈ ball n y, projectWord r f z = w) := by
  constructor
  · intro y sub
    ext i
    simp only [projectWord,mem_filter,mem_range]
    by_cases hi : i < r-1
    · rw [at_selected inc _ sub i (by omega),at_selected inc _ sub (i+1) (by omega),
        and_iff_right hi,← run_change]
      unfold letter
      split_ifs <;> (simp; omega)
    exact iff_of_false (fun h => hi h.1) (fun h => hi (mem_range.mp (sub h)))
  intro y w hw
  rcases mem_insert.mp hw with e|h
  · exact ⟨y,center ..,e.symm⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact ⟨_,neighbor y (bounds j (mem_range.mp hj)),project_flip_at inc bounds y j (mem_range.mp hj)⟩

end RoudneffConjectureDim
