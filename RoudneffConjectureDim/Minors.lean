/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Short

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

/-- Append a last letter with the specified change bit. -/
def extend (n : ℕ) (b : Bool) (x : Finset ℕ) : Finset ℕ :=
  if b then insert (n-1) x else x

/-- Fiber over the last change bit. Union gives deletion and intersection
gives the common restrictions of the two lifts. -/
def side (n : ℕ) (b : Bool) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (range (n-1)).powerset.filter fun x => extend n b x ∈ T

variable {n i : ℕ} {x : Finset ℕ} {T : Finset (Finset ℕ)}

lemma mem_side {b : Bool} :
    x ∈ side n b T ↔ x ⊆ range (n-1) ∧ extend n b x ∈ T := by simp [side]

lemma extend_flip (hn : 1 ≤ n) (hi : i < n) (hx : x ⊆ range (n-1)) (b : Bool) :
    extend n b x ∆ mask (n+1) i =
      extend n (if i = n-1 then !b else b) (x ∆ mask n i) := by
  ext j
  have a (h : j ∈ x) := mem_range.mp (hx h)
  cases b <;> by_cases e : i = n-1 <;>
    simp [e, extend, mask, mem_symmDiff] <;> grind

lemma project_flip (hn : 1 ≤ n) (hi : i < n) (b : Bool)
    (h : x ∈ side n b (cells (n+1) T)) :
    x ∆ mask n i ∈ side n (if i = n-1 then !b else b) T := by
  obtain ⟨hx,hc⟩ := mem_side.mp h
  apply mem_side.mpr
  refine ⟨symmDiff_subset_union.trans (union_subset hx (filter_subset ..)), ?_⟩
  rw [← extend_flip hn hi hx]
  exact mem_cells.mp hc (neighbor _ (by omega))

lemma restrict_center (b : Bool) (h : x ∈ side n b (cells (n+1) T)) :
    x ∈ side n b T := by
  obtain ⟨hx,hc⟩ := mem_side.mp h
  exact mem_side.mpr ⟨hx, mem_cells.mp hc (center ..)⟩

/-- Counting cells by their restrictions away from the last label. -/
lemma split_cells (n : ℕ) (T : Finset (Finset ℕ)) (hn : 1 ≤ n)
    (ht : T ⊆ (range n).powerset) :
    (cells (n+1) T).card ≤
      (side n false (cells (n+1) T) ∪ side n true (cells (n+1) T)).card +
      (side n false (cells (n+1) T) ∩ side n true (cells (n+1) T)).card := by
  let A := side n false (cells (n+1) T)
  let B := side n true (cells (n+1) T)
  have cover : cells (n+1) T ⊆ A ∪ B.image (extend n true) := by
    intro y hy
    have sub := mem_powerset.mp (ht (mem_filter.mp hy).1)
    by_cases e : n-1 ∈ y
    · apply mem_union_right
      refine mem_image.mpr ⟨y.erase (n-1),mem_side.mpr ⟨?_,?_⟩,?_⟩
      · intro j hj
        have := mem_range.mp (sub (mem_erase.mp hj).2)
        have := (mem_erase.mp hj).1
        exact mem_range.mpr (by omega)
      · simpa [extend, insert_erase e] using hy
      · simp [extend, insert_erase e]
    apply mem_union_left
    refine mem_side.mpr ⟨?_,hy⟩
    intro j hj
    have := mem_range.mp (sub hj)
    have h : j ≠ n-1 := fun eq => e (eq ▸ hj)
    exact mem_range.mpr (by omega)
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ A.card + B.card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    _ = _ := (card_union_add_card_inter A B).symm

/-- A word with both lifts complete is complete among the common restrictions. -/
lemma joint_cells (n : ℕ) (T : Finset (Finset ℕ)) (hn : 1 ≤ n) :
    side n false (cells (n+1) T) ∩ side n true (cells (n+1) T) ⊆
      cells n (side n false T ∩ side n true T) := by
  intro y hy
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  apply mem_cells.mpr
  intro z hz
  rcases mem_insert.mp hz with rfl | hm
  · exact mem_inter.mpr ⟨restrict_center false ha,restrict_center true hb⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have h := project_flip hn (mem_range.mp hj) false ha
  have k := project_flip hn (mem_range.mp hj) true hb
  by_cases e : j = n-1
  · rw [ite_eq_left e] at h k
    exact mem_inter.mpr ⟨k,h⟩
  rw [ite_eq_right e] at h k
  exact mem_inter.mpr ⟨h,k⟩

theorem deletion_contraction (n : ℕ) (T : Finset (Finset ℕ)) (hn : 1 ≤ n)
    (ht : T ⊆ (range n).powerset) :
    (cells (n+1) T).card ≤
      (cells n (side n false T ∪ side n true T)).card +
      (cells n (side n false T ∩ side n true T)).card := by
  let A := side n false (cells (n+1) T)
  let B := side n true (cells (n+1) T)
  have del : A ∪ B ⊆ cells n (side n false T ∪ side n true T) := by
    intro y hy
    apply mem_cells.mpr
    intro z hz
    rcases mem_insert.mp hz with rfl | hm
    · exact mem_union.mpr ((mem_union.mp hy).imp (restrict_center false) (restrict_center true))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    rcases mem_union.mp hy with ha | hb
    · have h := project_flip hn (mem_range.mp hj) false ha
      split at h
      · exact mem_union_right _ h
      exact mem_union_left _ h
    have h := project_flip hn (mem_range.mp hj) true hb
    split at h
    · exact mem_union_left _ h
    exact mem_union_right _ h
  exact (split_cells n T hn ht).trans
    (Nat.add_le_add (card_le_card del) (card_le_card (joint_cells n T hn)))

end RoudneffConjectureDim
