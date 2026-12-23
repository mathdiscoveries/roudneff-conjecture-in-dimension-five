/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Mutation

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

variable {r i j : ℕ} {x : Finset ℕ}

lemma mask_pos (hr : 3 ≤ r) (hi : i < r) : (mask r i).Nonempty := by
  by_cases e : i = 0
  · exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl e.symm⟩⟩
  exact ⟨i-1, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (by omega)⟩⟩

lemma distinguish (hr : 3 ≤ r) (hi : i < r) (hj : j < r)
    (e : x ∆ mask r i = x ∆ mask r j) : i = j := by
  have h := congrArg (fun z => x ∆ z) e
  simp only [symmDiff_symmDiff_cancel_left] at h
  have a : ∀ k < r-1, (k = i ∨ k+1 = i) ↔ (k = j ∨ k+1 = j) := by
    intro k hk
    have he : k ∈ mask r i ↔ k ∈ mask r j := by rw [h]
    simpa [mask,hk] using he
  have := a 0 (by omega)
  have := a 1 (by omega)
  have := a (i-1) (by omega)
  have := a (j-1) (by omega)
  omega

lemma count_flips (hr : 3 ≤ r) (hx : x ⊆ range (r-1)) (s : Finset ℕ)
    (hs : s ⊆ range r) (good : ∀ i ∈ s, (x ∆ mask r i).card < r-2) :
    s.card + (if x.card < r-2 then 1 else 0) ≤ (words r (r-2) ∩ ball r x).card := by
  let t := s.image fun i => x ∆ mask r i
  have he : t.card = s.card := card_image_of_injOn fun i hi j hj e =>
    distinguish hr (mem_range.mp (hs hi)) (mem_range.mp (hs hj)) e
  have ht : t ⊆ words r (r-2) ∩ ball r x := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_inter.mpr ⟨mem_words.mpr ⟨symmDiff_subset_union.trans
      (union_subset hx (filter_subset ..)), good i hi⟩, neighbor _ (mem_range.mp (hs hi))⟩
  split
  next h =>
    have hnot : x ∉ t := by
      intro h'
      obtain ⟨i,hi,e⟩ := mem_image.mp h'
      obtain ⟨a,ha⟩ := mask_pos hr (mem_range.mp (hs hi))
      have b : a ∈ x ∆ mask r i ↔ a ∈ x := by rw [e]
      rw [mem_symmDiff] at b
      tauto
    have := card_le_card (insert_subset (mem_inter.mpr
      ⟨mem_words.mpr ⟨hx,h⟩,center ..⟩) ht)
    rwa [card_insert_of_notMem hnot, he] at this
  next => simpa [he] using card_le_card ht

/-- Any forbidden pattern on r positions destroys at least r-2 low-variation
projective words in its closed one-coordinate neighborhood. -/
theorem short_ball (r : ℕ) (x : Finset ℕ) (hr : 3 ≤ r) (hx : x ⊆ range (r-1)) :
    r-2 ≤ (words r (r-2) ∩ ball r x).card := by
  have hc := card_le_card hx
  rw [card_range] at hc
  have hx' : x ⊆ range r := hx.trans (range_mono (by omega))
  by_cases full : x.card = r-1
  · refine le_trans ?_ (count_flips hr hx (Ioo 0 (r-1)) ?_ ?_)
    · rw [Nat.card_Ioo]; omega
    · intro i hi
      rw [mem_Ioo] at hi
      exact mem_range.mpr (by omega)
    intro i hi
    rw [mem_Ioo] at hi
    have ex := eq_of_subset_of_card_le hx (by rw [card_range,full])
    have ht := toggle_card x (mask r i)
    have sub : mask r i ⊆ x := by rw [ex]; exact filter_subset ..
    rw [inter_eq_right.mpr sub,two hi.1 (by omega)] at ht
    omega
  by_cases high : r-2 ≤ x.card
  · let missing := range (r-1) \ x
    have hm : missing.card = r-1-x.card := by
      unfold missing; rw [card_sdiff_of_subset hx, card_range]
    let bad := missing ∪ missing.image Nat.succ
    have hb : bad.card ≤ 2 := by
      have h := card_union_le missing (missing.image Nat.succ)
      have := card_image_le (s := missing) (f := Nat.succ)
      unfold bad; omega
    refine le_trans ?_ (count_flips hr hx (range r \ bad) sdiff_subset ?_)
    · have := le_card_sdiff bad (range r)
      rw [card_range] at this
      omega
    intro i hi
    obtain ⟨hi,hb'⟩ := mem_sdiff.mp hi
    have hi' := mem_range.mp hi
    have sub : mask r i ⊆ x := by
      intro j hj
      by_contra h
      have hm' : j ∈ missing := mem_sdiff.mpr ⟨(mem_filter.mp hj).1,h⟩
      rcases (mem_filter.mp hj).2 with rfl | rfl
      · exact hb' (mem_union_left _ hm')
      exact hb' (mem_union_right _ (mem_image_of_mem _ hm'))
    have ht := toggle_card x (mask r i)
    rw [inter_eq_right.mpr sub] at ht
    have := card_pos.mpr (mask_pos hr hi')
    omega
  have good (i) (hi : i ∈ x) : (x ∆ mask r i).card < r-2 := by
    have hmem : i ∈ x ∩ mask r i :=
      mem_inter.mpr ⟨hi,mem_filter.mpr ⟨hx hi,Or.inl rfl⟩⟩
    have := card_pos.mpr (show (x ∩ mask r i).Nonempty from ⟨_,hmem⟩)
    have := mask_le r i
    have := toggle_card x (mask r i)
    omega
  by_cases e : x.card = r-3
  · have := count_flips hr hx x hx' good
    rw [ite_eq_left (by omega)] at this; omega
  by_cases e' : x.card = r-4
  · have hnot : r-1 ∉ x := fun h => (Nat.lt_irrefl _) (mem_range.mp (hx h))
    refine le_trans ?_ (count_flips hr hx (insert (r-1) x)
      (insert_subset (mem_range.mpr (by omega)) hx') ?_)
    · rw [card_insert_of_notMem hnot,ite_eq_left (by omega)]; omega
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · have hm : mask r (r-1) = {r-2} := by ext; simp [mask]; omega
      rw [hm]
      have := card_le_card (symmDiff_subset_union (s := x) (t := {r-2}))
      have h := card_union_le x {r-2}
      rw [card_singleton] at h
      omega
    exact good i h
  refine le_trans ?_ (count_flips hr hx (range r) (Subset.refl _) ?_)
  · rw [card_range]; omega
  intro i hi
  have := ball_size (neighbor x (mem_range.mp hi))
  omega

end RoudneffConjectureDim
