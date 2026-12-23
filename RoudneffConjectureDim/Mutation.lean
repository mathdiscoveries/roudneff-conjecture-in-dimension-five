/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Words

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

variable {n r i : ℕ} {x y : Finset ℕ}

lemma toggle_card (x y : Finset ℕ) :
    (x ∆ y).card + 2 * (x ∩ y).card = x.card + y.card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint (by
    simp only [disjoint_left, mem_sdiff]; grind)]
  have := card_sdiff_add_card_inter x y
  have h := card_sdiff_add_card_inter y x
  rw [inter_comm] at h
  omega

lemma shorter (h : (x ∆ mask n i).card < x.card) : mask n i ⊆ x := by
  have := toggle_card x (mask n i)
  have := mask_le n i
  have hsub : x ∩ mask n i ⊆ mask n i := inter_subset_right
  have e := eq_of_subset_of_card_le hsub (by omega)
  exact e ▸ (inter_subset_left : x ∩ mask n i ⊆ x)

lemma no_gain (hr : 4 ≤ r) (hn : r+3 ≤ n) (hx : x ∈ cells n (mutated r n)) :
    range r ∉ ball n x := by
  intro hg
  have h := mem_cells.mp hx
  have hsize := ball_size hg
  rw [card_range] at hsize
  have hs : x ⊆ range r := by
    rcases mem_insert.mp (h (center ..)) with e | he
    · exact e.subset
    have hc := (mem_words.mp (mem_erase.mp he).2).2
    rcases mem_insert.mp (ball_symm hg) with e | hh
    · exact e.subset
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    have sub := shorter (x := range r) (n := n) (i := j) (by rwa [card_range])
    exact symmDiff_subset_union.trans (union_subset (Subset.refl _) sub)
  have hd : Disjoint x (mask n (r+1)) := by
    rw [disjoint_left]
    intro j hj hj'
    have := mem_range.mp (hs hj)
    simp only [mask, mem_filter] at hj'
    omega
  have z := h (neighbor x (show r+1 < n by omega))
  have hz : r ∈ x ∆ mask n (r+1) :=
    mem_symmDiff.mpr (Or.inr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr rfl⟩,
      fun a => (Nat.lt_irrefl r) (mem_range.mp (hs a))⟩)
  rcases mem_insert.mp z with e | he
  · rw [e] at hz; exact (Nat.lt_irrefl r) (mem_range.mp hz)
  have hc := (mem_words.mp (mem_erase.mp he).2).2
  rw [Finset.symmDiff_eq_union hd, card_union_of_disjoint hd, two (by omega) (by omega)] at hc
  omega

theorem changed_cells (r n : ℕ) (hr : 4 ≤ r) (hn : r+3 ≤ n) :
    cells n (mutated r n) = cells n (words n r) \ ball n (range (r-1)) ∧
    cells n (flattened r n) = cells n (mutated r n) := by
  have e : cells n (mutated r n) = cells n (words n r) \ ball n (range (r-1)) := by
    ext x
    rw [mem_sdiff, mem_cells (T := words n r)]
    constructor
    · intro hx
      have ht (y) (hy : y ∈ ball n x) : y ∈ (words n r).erase (range (r-1)) :=
        (mem_insert.mp (mem_cells.mp hx hy)).resolve_left
          (fun e => no_gain hr hn hx (e ▸ hy))
      exact ⟨fun y hy => (mem_erase.mp (ht y hy)).2,
        fun h => (mem_erase.mp (ht _ (ball_symm h))).1 rfl⟩
    rintro ⟨h,hb⟩
    apply mem_cells.mpr
    intro y hy
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hb (ball_symm (e ▸ hy)),h hy⟩)
  refine ⟨e, ?_⟩
  rw [e]
  ext x
  rw [mem_sdiff, mem_cells, mem_cells]
  constructor
  · intro h
    exact ⟨fun y hy => (mem_filter.mp (h hy)).1,
      fun hy => (mem_filter.mp (h (ball_symm hy))).2 (Subset.refl _)⟩
  rintro ⟨h,hb⟩ y hy
  refine mem_filter.mpr ⟨h hy, fun sub => ?_⟩
  have hc := (mem_words.mp (h hy)).2
  have eq := eq_of_subset_of_card_le sub (by rw [card_range]; omega)
  exact hb (ball_symm (eq.symm ▸ hy))

lemma loss_set (hr : 4 ≤ r) (hn : r+3 ≤ n) :
    words n (r-2) ∩ ball n (range (r-1)) =
      (Ioo 0 (r-1)).image (fun i => range (r-1) ∆ mask n i) := by
  ext x
  rw [mem_inter, mem_words, mem_image]
  constructor
  · rintro ⟨⟨_,hc⟩,hb⟩
    rcases mem_insert.mp hb with rfl | hh
    · rw [card_range] at hc; omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    have hsub := shorter (x := range (r-1)) (n := n) (i := j) (by rw [card_range]; omega)
    refine ⟨j,mem_Ioo.mpr ?_,rfl⟩
    have ht := toggle_card (range (r-1)) (mask n j)
    rw [card_range, inter_eq_right.mpr hsub] at ht
    have h : ∃ a ∈ mask n j, a ≠ j-1 := by
      by_contra! hh'
      have hu : mask n j ⊆ {j-1} := fun a ha => mem_singleton.mpr (hh' a ha)
      have := card_le_card hu
      rw [card_singleton] at this
      omega
    obtain ⟨a,ha,he⟩ := h
    have := mem_range.mp (hsub ha)
    have := (mem_filter.mp ha).2
    omega
  · rintro ⟨j,hj,rfl⟩
    rw [mem_Ioo] at hj
    have sub : mask n j ⊆ range (r-1) := by
      intro a ha
      have := (mem_filter.mp ha).2
      exact mem_range.mpr (by omega)
    have ht := toggle_card (range (r-1)) (mask n j)
    rw [card_range, inter_eq_right.mpr sub, two hj.1 (by omega)] at ht
    exact ⟨⟨symmDiff_subset_union.trans (union_subset
      (range_mono (by omega)) (filter_subset ..)), by omega⟩, neighbor _ (by omega)⟩

lemma loss_card (hr : 4 ≤ r) (hn : r+3 ≤ n) :
    (words n (r-2) ∩ ball n (range (r-1))).card = r-2 := by
  rw [loss_set hr hn, card_image_of_injOn, Nat.card_Ioo]
  · omega
  intro i hi j hj e
  rw [mem_coe, mem_Ioo] at hi hj
  have eq := congrArg (fun z => range (r-1) ∆ z) e
  simp only [symmDiff_symmDiff_cancel_left] at eq
  have h₁ : i ∈ mask n j := eq ▸ (by simp [mask]; omega : i ∈ mask n i)
  have h₂ : j ∈ mask n i := eq.symm ▸ (by simp [mask]; omega : j ∈ mask n j)
  have := (mem_filter.mp h₁).2
  have := (mem_filter.mp h₂).2
  omega

theorem mutation_bound (r n : ℕ) (hr : 4 ≤ r) (hn : r+3 ≤ n) :
    (cells n (mutated r n)).card + (r-2) ≤ (cells n (words n r)).card := by
  rw [(changed_cells r n hr hn).1, ← loss_card hr hn]
  have h := card_le_card (inter_subset_inter
    (low_complete (n := n) (r := r) (by omega)) (Subset.refl (ball n (range (r-1)))))
  have := card_sdiff_add_card_inter (cells n (words n r)) (ball n (range (r-1)))
  omega

theorem exact_losses (r n : ℕ) (hr : 4 ≤ r) (hn : 2*r-1 ≤ n) :
    ((cells n (mutated r n)).card : ℤ) = cyclic r n - ((r:ℤ)-2) ∧
    ((cells n (flattened r n)).card : ℤ) = cyclic r n - ((r:ℤ)-2) := by
  obtain ⟨e,h⟩ := changed_cells r n hr (by omega)
  have hc := alternating_count r n (by omega) hn
  rw [h,e,alternating_cells r n (by omega) hn]
  rw [alternating_cells r n (by omega) hn] at hc
  have hs := card_sdiff_add_card_inter (words n (r-2)) (ball n (range (r-1)))
  rw [loss_card hr (by omega)] at hs
  omega

end RoudneffConjectureDim
