/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Words
public import Mathlib.Tactic.Choose

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Run index at position i. Its parity is the sign relative to letter zero. -/
def runIndex (x : Finset ℕ) (i : ℕ) := (x ∩ range i).card

/-- An alternating restriction on a support missing a member of the prefix. -/
def OldBlock (r n : ℕ) (x : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ≤ r, f i < n) ∧ (∀ i < r, f i < f (i+1)) ∧
    (∀ i < r, runIndex x (f i) % 2 ≠ runIndex x (f (i+1)) % 2) ∧
    ¬ (∀ i < r, f i = i)

/-- On a support consisting of the prefix and j the cofactor at j is
reversed. The forbidden test now ends with two matching signs. -/
def NewBlock (r n : ℕ) (x : Finset ℕ) : Prop :=
  (∀ i < r-1, runIndex x i % 2 ≠ runIndex x (i+1) % 2) ∧
  ∃ j, r ≤ j ∧ j < n ∧ runIndex x j % 2 = runIndex x (r-1) % 2

variable {r n : ℕ} {x : Finset ℕ}

lemma run_mono (x : Finset ℕ) : Monotone (runIndex x) :=
  fun _ _ h => card_le_card (inter_subset_inter (Subset.refl _) (range_mono h))

lemma run_step (x : Finset ℕ) (i : ℕ) :
    runIndex x (i+1) = runIndex x i + if i ∈ x then 1 else 0 := by
  unfold runIndex
  by_cases h : i ∈ x
  · have e : x ∩ range (i+1) = insert i (x ∩ range i) := by
      ext j; simp only [mem_inter,mem_range,mem_insert]; grind
    rw [e,card_insert_of_notMem (by simp),ite_eq_left h]
  have e : x ∩ range (i+1) = x ∩ range i := by
    ext j; simp only [mem_inter,mem_range]; grind
  rw [e,ite_eq_right h,Nat.add_zero]

lemma run_change (x : Finset ℕ) (i : ℕ) :
    runIndex x i % 2 ≠ runIndex x (i+1) % 2 ↔ i ∈ x := by
  rw [run_step]; split <;> simp_all; omega

lemma run_reach (x : Finset ℕ) (i j : ℕ) (h : j ≤ runIndex x i) :
    ∃ k ≤ i, runIndex x k = j := by
  induction i with
  | zero =>
    have hz : runIndex x 0 = 0 := by simp [runIndex]
    exact ⟨0,le_rfl,by omega⟩
  | succ i ih =>
    by_cases e : j ≤ runIndex x i
    · obtain ⟨k,hk,eq⟩ := ih e
      exact ⟨k,by omega,eq⟩
    exact ⟨i+1,le_rfl,by have := run_step x i; split at this <;> omega⟩

lemma old_large (h : OldBlock r n x) : r ≤ x.card := by
  obtain ⟨f,_,hi,ht,_⟩ := h
  have h' (j : ℕ) (hj : j ≤ r) : j ≤ runIndex x (f j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := ih (by omega)
      have := run_mono x (hi j hj).le
      have := ht j hj
      omega
  exact (h' r le_rfl).trans (card_le_card inter_subset_left)

lemma old_if_missing (hr : 3 ≤ r) (hn : r < n) (hx : x ⊆ range (n-1))
    (hc : r ≤ x.card) (hm : ¬ range (r-1) ⊆ x) : OldBlock r n x := by
  have reach (j : ℕ) : ∃ k ≤ n-1, runIndex x k = min j r :=
    run_reach x (n-1) _ (by unfold runIndex; rw [inter_eq_left.mpr hx]; omega)
  choose f hf he using reach
  have h (i) (hi : i ≤ r) : runIndex x (f i) = i := by rw [he,min_eq_left hi]
  refine ⟨f,fun i _ => by have := hf i; omega,?_,?_,?_⟩
  · intro i hi
    by_contra! e
    have := run_mono x e
    rw [h (i+1) hi,h i (by omega)] at this
    omega
  · intro i hi
    rw [h i (by omega),h (i+1) hi]; omega
  intro eq
  apply hm
  intro i hi
  rw [mem_range] at hi
  have a := h i (by omega)
  have b := h (i+1) (by omega)
  rw [eq i (by omega)] at a
  rw [eq (i+1) (by omega)] at b
  exact (run_change x i).mp (by omega)

lemma gained_safe (r n : ℕ) : ¬ OldBlock r n (range r) := by
  rintro ⟨f,_,hi,ht,hne⟩
  have bound (j : ℕ) (hj : j ≤ r) : runIndex (range r) (f j) ≤ j := by
    induction hj using Nat.decreasingInduction with
    | self => exact (card_le_card inter_subset_left).trans (by rw [card_range])
    | of_succ j hj ih =>
      have := run_mono (range r) (hi j hj).le
      have := ht j hj
      omega
  apply hne
  intro i hi'
  have low (j : ℕ) (hj : j ≤ r) : j ≤ f j := by
    induction j with
    | zero => omega
    | succ j ih => have := ih (by omega); have := hi j hj; omega
  have := low i (by omega)
  have b := bound i (by omega)
  unfold runIndex at b
  by_cases h : f i ≤ r
  · rw [inter_eq_right.mpr (range_mono h),card_range] at b; omega
  rw [inter_eq_left.mpr (range_mono (by omega)),card_range] at b
  omega

lemma new_iff (hr : 3 ≤ r) (hn : r < n) (hx : x ⊆ range (n-1)) :
    NewBlock r n x ↔ range (r-1) ⊆ x ∧ x ≠ range r := by
  unfold NewBlock
  simp only [run_change]
  constructor
  · rintro ⟨h,j,hj,_,eq⟩
    refine ⟨fun i hi => h i (mem_range.mp hi),?_⟩
    rintro rfl
    unfold runIndex at eq
    rw [inter_eq_left.mpr (range_mono hj),inter_eq_right.mpr (range_mono (by omega)),
      card_range,card_range] at eq
    omega
  rintro ⟨sub,ne⟩
  refine ⟨fun i hi => sub (mem_range.mpr hi),?_⟩
  by_contra! bad
  apply ne
  ext i
  rw [mem_range]
  constructor
  · intro hi
    by_contra! e
    have := mem_range.mp (hx hi)
    have := bad i e (by omega)
    have := bad (i+1) (by omega) (by omega)
    have := (run_change x i).mpr hi
    omega
  intro hi
  by_cases e : i < r-1
  · exact sub (mem_range.mpr e)
  obtain rfl : i = r-1 := by omega
  apply (run_change x _).mp
  rw [show r-1+1 = r by omega]
  exact Ne.symm (bad r le_rfl hn)

theorem mutation_circuits (r n : ℕ) (x : Finset ℕ) (hr : 3 ≤ r) (hn : r < n)
    (hx : x ⊆ range (n-1)) :
    x ∈ mutated r n ↔ ¬ OldBlock r n x ∧ ¬ NewBlock r n x := by
  rw [new_iff hr hn hx]
  simp only [mutated,mem_insert,mem_erase,mem_words]
  constructor
  · rintro (rfl | ⟨ne,_,hc⟩)
    · exact ⟨gained_safe r n,by simp⟩
    refine ⟨fun h => by have := old_large h; omega,?_⟩
    rintro ⟨sub,_⟩
    exact ne (eq_of_subset_of_card_le sub (by rw [card_range]; omega)).symm
  rintro ⟨ho,hb⟩
  by_cases e : x = range r
  · exact Or.inl e
  have hm : ¬ range (r-1) ⊆ x := fun h => hb ⟨h,e⟩
  exact Or.inr ⟨fun eq => hm eq.symm.subset,hx,
    lt_of_not_ge (fun h => ho (old_if_missing hr hn hx h hm))⟩

theorem flattening_circuits (r n : ℕ) (x : Finset ℕ) (hr : 3 ≤ r) (hn : r < n)
    (hx : x ⊆ range (n-1)) :
    x ∈ flattened r n ↔ ¬ OldBlock r n x ∧ ¬ range (r-1) ⊆ x := by
  simp only [flattened,mem_filter,mem_words]
  constructor
  · rintro ⟨⟨_,lt⟩,ns⟩
    exact ⟨fun h => lt.not_ge (old_large h),ns⟩
  rintro ⟨no,ns⟩
  exact ⟨⟨hx,lt_of_not_ge (fun h => no (old_if_missing hr hn hx h ns))⟩,ns⟩

end RoudneffConjectureDim
