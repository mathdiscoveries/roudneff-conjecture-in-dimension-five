/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Gap
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

/-- A projective binary word is recorded by the gaps at which it changes.
Flipping position i toggles exactly the incident gaps. -/
def mask (n i : ℕ) : Finset ℕ :=
  (range (n-1)).filter fun j => j = i ∨ j+1 = i

def ball (n : ℕ) (x : Finset ℕ) : Finset (Finset ℕ) :=
  insert x ((range n).image fun i => x ∆ mask n i)

def words (n k : ℕ) : Finset (Finset ℕ) :=
  (range (n-1)).powerset.filter fun x => x.card < k

def cells (n : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  T.filter fun x => ball n x ⊆ T

/-- The alternating prefix of length r followed by a constant tail
loses its tope. The opposite continuation gains a tope. -/
def mutated (r n : ℕ) : Finset (Finset ℕ) :=
  insert (range r) ((words n r).erase (range (r-1)))

/-- The extra circuit forbids every alternating prefix of length r. -/
def flattened (r n : ℕ) : Finset (Finset ℕ) :=
  (words n r).filter fun x => ¬ range (r-1) ⊆ x

variable {n r i k : ℕ} {x y : Finset ℕ}

lemma mem_words : x ∈ words n k ↔ x ⊆ range (n-1) ∧ x.card < k := by
  simp [words]

lemma center (n : ℕ) (x : Finset ℕ) : x ∈ ball n x := mem_insert_self ..

lemma neighbor (x : Finset ℕ) (hi : i < n) : x ∆ mask n i ∈ ball n x :=
  mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)

lemma ball_symm (h : y ∈ ball n x) : x ∈ ball n y := by
  rcases mem_insert.mp h with rfl | h
  · exact center ..
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  simpa only [symmDiff_symmDiff_cancel_right] using
    neighbor (x ∆ mask n i) (mem_range.mp hi)

lemma mem_cells {T : Finset (Finset ℕ)} : x ∈ cells n T ↔ ball n x ⊆ T := by
  exact mem_filter.trans (and_iff_right_of_imp fun h => h (center ..))

lemma interior (hi : 0 < i) (hn : i+1 < n) :
    mask n i = {i-1,i} := by
  ext j
  simp [mask]
  omega

lemma two (hi : 0 < i) (hn : i+1 < n) : (mask n i).card = 2 := by
  rw [interior hi hn, card_pair (by omega)]

lemma mask_le (n i : ℕ) : (mask n i).card ≤ 2 := by
  have h : mask n i ⊆ {i-1,i} := by
    intro j hj
    simp [mask] at hj ⊢
    omega
  exact (card_le_card h).trans (card_le_two ..)

lemma ball_size (h : y ∈ ball n x) : y.card ≤ x.card + 2 := by
  rcases mem_insert.mp h with rfl | h
  · omega
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (card_le_card symmDiff_subset_union).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (mask_le n i) _))

lemma low_complete (hr : 3 ≤ r) :
    words n (r-2) ⊆ cells n (words n r) := by
  intro x hx
  obtain ⟨b,c⟩ := mem_words.mp hx
  apply mem_cells.mpr
  intro y hy
  have d := ball_size hy
  refine mem_words.mpr ⟨?_, by omega⟩
  rcases mem_insert.mp hy with rfl | hy
  · exact b
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact symmDiff_subset_union.trans (union_subset b (filter_subset ..))

lemma fresh_flip (h : x.card * 2 < n) (hn : 2 ≤ n) :
    ∃ y ∈ ball n x, x.card < y.card := by
  obtain ⟨i,hi,hx⟩ := exists_mem_notMem_of_card_lt_card
    (s := x ∪ x.image Nat.succ) (t := range n) (by
      have := card_union_le x (x.image Nat.succ)
      have := card_image_le (s := x) (f := Nat.succ)
      rw [card_range]; omega)
  rw [mem_range] at hi
  refine ⟨_, neighbor x hi, ?_⟩
  have hd : Disjoint x (mask n i) := by
    rw [disjoint_left]
    intro j hj hj'
    rcases (mem_filter.mp hj').2 with rfl | rfl
    · exact hx (mem_union_left _ hj)
    exact hx (mem_union_right _ (mem_image_of_mem _ hj))
  have hpos : (mask n i).Nonempty := by
    by_cases e : i = 0
    · exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl e.symm⟩⟩
    exact ⟨i-1, mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr (by omega)⟩⟩
  rw [Finset.symmDiff_eq_union hd, card_union_of_disjoint hd]
  exact Nat.lt_add_of_pos_right (card_pos.mpr hpos)

theorem alternating_cells (r n : ℕ) (hr : 3 ≤ r) (hn : 2*r-1 ≤ n) :
    cells n (words n r) = words n (r-2) := by
  refine Subset.antisymm ?_ (low_complete hr)
  intro x hx
  have h := mem_cells.mp hx
  obtain ⟨b,c⟩ := mem_words.mp (h (center ..))
  obtain ⟨y,hy,lt⟩ := fresh_flip (x := x) (n := n) (by omega) (by omega)
  have := (mem_words.mp (h hy)).2
  obtain ⟨i,hi,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (s := x ∪ x.image Nat.succ) (t := Ioo 0 (n-1)) (by
      have := card_union_le x (x.image Nat.succ)
      have := card_image_le (s := x) (f := Nat.succ)
      rw [Nat.card_Ioo]; omega)
  rw [mem_Ioo] at hi
  have hd : Disjoint x (mask n i) := by
    rw [disjoint_left]
    intro j hj hj'
    rcases (mem_filter.mp hj').2 with rfl | rfl
    · exact hx' (mem_union_left _ hj)
    exact hx' (mem_union_right _ (mem_image_of_mem _ hj))
  have hi' := (mem_words.mp (h (neighbor x (show i < n by omega)))).2
  rw [Finset.symmDiff_eq_union hd, card_union_of_disjoint hd, two hi.1 (by omega)] at hi'
  exact mem_words.mpr ⟨b,by omega⟩

lemma count_words (n k : ℕ) : (words n k).card = front (n-1) k := by
  induction k with
  | zero => simp [words,front]
  | succ k ih =>
    have e : words n (k+1) = words n k ∪ powersetCard k (range (n-1)) := by
      ext x
      simp only [mem_words, mem_union, mem_powersetCard]
      grind
    have hd : Disjoint (words n k) (powersetCard k (range (n-1))) := by
      rw [disjoint_left]
      intro x hx hy
      have := (mem_words.mp hx).2
      have := (mem_powersetCard.mp hy).2
      omega
    rw [e, card_union_of_disjoint hd, ih, card_powersetCard, card_range, front]

theorem alternating_count (r n : ℕ) (hr : 3 ≤ r) (hn : 2*r-1 ≤ n) :
    ((cells n (words n r)).card : ℤ) = cyclic r n := by
  rw [alternating_cells r n hr hn, count_words, large r n hr hn]

end RoudneffConjectureDim
