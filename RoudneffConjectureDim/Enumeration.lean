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

/-- Independent `k`-sets in the path on the `m` consecutive vertices from `a` on. -/
def spaced (a m k : ℕ) : Finset (Finset ℕ) :=
  (powersetCard k (Ico a (a+m))).filter fun y => ∀ j ∈ y, j+1 ∉ y

lemma mem_spaced {a m k : ℕ} {y : Finset ℕ} :
    y ∈ spaced a m k ↔ (∀ j ∈ y, a ≤ j ∧ j < a+m) ∧
      y.card = k ∧ ∀ j ∈ y, j+1 ∉ y := by
  simp [spaced,subset_iff, and_assoc]

lemma spaced_step (a m k : ℕ) :
    (spaced a (m+2) (k+1)).card =
      (spaced (a+2) m k).card + (spaced (a+1) (m+1) (k+1)).card := by
  let S := spaced (a+2) m k
  let U := spaced (a+1) (m+1) (k+1)
  have no (x) (h : x ∈ S) : a ∉ x := by
    intro ha
    have := (mem_spaced.mp h).1 a ha
    omega
  have e : spaced a (m+2) (k+1) = S.image (insert a) ∪ U := by
    ext y
    rw [mem_union,mem_image,mem_spaced]
    constructor
    · rintro ⟨hy,hc,hs⟩
      by_cases h : a ∈ y
      · left
        refine ⟨y.erase a,mem_spaced.mpr ⟨?_,?_,?_⟩,insert_erase h⟩
        · intro j hj
          obtain ⟨ne,hj⟩ := mem_erase.mp hj
          have := hy j hj
          have hn := hs a h
          have : j ≠ a+1 := by rintro rfl; contradiction
          omega
        · rw [card_erase_of_mem h,hc]; omega
        · exact fun j hj hj' => hs j (mem_erase.mp hj).2 (mem_erase.mp hj').2
      right
      refine mem_spaced.mpr ⟨?_,hc,hs⟩
      intro j hj
      have := hy j hj
      have : j ≠ a := fun e => h (e ▸ hj)
      omega
    rintro (⟨x,hx,rfl⟩ | h)
    · obtain ⟨hb,hc,hs⟩ := mem_spaced.mp hx
      rw [card_insert_of_notMem (no x hx)]
      simp only [mem_insert]
      grind
    obtain ⟨hb,hc,hs⟩ := mem_spaced.mp h
    exact ⟨fun j hj => by have := hb j hj; omega,hc,hs⟩
  have hd : Disjoint (S.image (insert a)) U := by
    rw [disjoint_left]
    intro y hy hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    have := (mem_spaced.mp hu).1 a (mem_insert_self ..)
    omega
  rw [e,card_union_of_disjoint hd,card_image_of_injOn]
  intro x hx y hy eq
  have h := congrArg (fun z : Finset ℕ => z.erase a) eq
  simpa [no x hx,no y hy] using h

theorem spaced_count (a m k : ℕ) :
    (spaced a m k).card = (m+1-k).choose k := by
  induction m using Nat.strong_induction_on generalizing a k with
  | h m ih =>
    by_cases big : m < k
    · have h : spaced a m k = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨sub,hc⟩ := mem_powersetCard.mp (mem_filter.mp hx).1
        have := card_le_card sub
        rw [Nat.card_Ico] at this
        omega
      rw [h,card_empty,Nat.choose_eq_zero_of_lt (by omega)]
    cases k with
    | zero => simp [spaced,filter_singleton]
    | succ k =>
      match m with
      | 0 => omega
      | 1 =>
        obtain rfl : k = 0 := by omega
        have h : spaced a 1 (0+1) = {{a}} := by
          ext x
          rw [mem_spaced,mem_singleton]
          constructor
          · rintro ⟨b,hc,_⟩
            obtain ⟨j,rfl⟩ := card_eq_one.mp hc
            have := b j (mem_singleton_self _)
            rw [show j = a by omega]
          rintro rfl; simp
        rw [h,card_singleton]; decide
      | m+2 =>
        rw [spaced_step,ih m (by omega), ih (m+1) (by omega)]
        rw [show m+2+1-(k+1) = m+1-k+1 by omega, Nat.choose_succ_succ',
          show m+1+1-(k+1) = m+1-k by omega]

variable {r n : ℕ} {x : Finset ℕ}

lemma separated (hr : 3 ≤ r) (hn : r ≤ n) (hx : x ⊆ range (n-1))
    (hc : r-2 ≤ x.card) (hu : x.card < r) :
    x ∈ cells n (words n r) ↔
      (∀ j ∈ range (n-1) \ x, j+1 ∉ range (n-1) \ x) ∧
      (x.card = r-1 → 0 ∈ x ∧ n-2 ∈ x) := by
  rw [mem_cells]
  constructor
  · intro h
    have test (i : ℕ) (hi : i < n) (hd : Disjoint x (mask n i)) :
        x.card + (mask n i).card < r := by
      have hb := (mem_words.mp (h (neighbor x hi))).2
      rwa [Finset.symmDiff_eq_union hd,card_union_of_disjoint hd] at hb
    constructor
    · intro j hj hk
      simp only [mem_sdiff,mem_range] at hj hk
      have hh : j+1+1 < n := by omega
      have hd : Disjoint x (mask n (j+1)) := by
        rw [interior (by omega) hh,disjoint_left]
        simp only [mem_insert,mem_singleton,Nat.add_sub_cancel]
        grind
      have ht := test (j+1) (by omega) hd
      rw [two (by omega) hh] at ht
      omega
    intro e
    constructor
    · by_contra h0
      have ht := test 0 (by omega) (by
        rw [disjoint_left]; simp only [mask,mem_filter]; grind)
      have := card_pos.mpr (mask_pos (r := n) (i := 0) (by omega) (by omega))
      omega
    by_contra hlast
    have ht := test (n-1) (by omega) (by
      rw [disjoint_left]; simp only [mask,mem_filter,mem_range]; grind)
    have := card_pos.mpr (mask_pos (r := n) (i := n-1) (by omega) (by omega))
    omega
  rintro ⟨hs,he⟩ y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_words.mpr ⟨hx,hu⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hi
  refine mem_words.mpr ⟨symmDiff_subset_union.trans (union_subset hx (filter_subset ..)),?_⟩
  have ht := toggle_card x (mask n i)
  have hm := mask_le n i
  by_cases hd : (x ∩ mask n i).Nonempty
  · have := card_pos.mpr hd; omega
  have hj (j : ℕ) (h : j ∈ mask n i) : j ∈ range (n-1) \ x :=
    mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hx' => hd ⟨j, mem_inter.mpr ⟨hx',h⟩⟩⟩
  by_cases e : i = 0
  · subst i
    have me : mask n 0 = {0} := by ext; simp only [mask,mem_filter,mem_range,mem_singleton]; omega
    have h := hj 0 (by rw [me]; simp)
    rw [me,card_singleton] at ht
    have := (mem_sdiff.mp h).2
    by_cases h' : x.card = r-1
    · exact (this (he h').1).elim
    rw [me]; omega
  by_cases l : i = n-1
  · have me : mask n i = {n-2} := by ext; simp [mask]; omega
    have h := hj (n-2) (by rw [me]; simp)
    have := (mem_sdiff.mp h).2
    by_cases h' : x.card = r-1
    · exact (this (he h').2).elim
    rw [me,card_singleton] at ht
    rw [me]; omega
  have me := interior (i := i) (n := n) (by omega) (by omega)
  exact (hs (i-1) (hj _ (by rw [me]; simp)) (hj _ (by rw [me]; simp; omega))).elim

lemma layer (r n k a m : ℕ) (hr : 3 ≤ r) (hn : r ≤ n)
    (hk : r-2 ≤ k) (hu : k < r)
    (ha : a = if k = r-1 then 1 else 0)
    (hm : m = n-1-2*a) :
    ((cells n (words n r)).filter fun x => x.card = k).card =
      (spaced a m (n-1-k)).card := by
  let f := fun x : Finset ℕ => range (n-1) \ x
  have eq (x : Finset ℕ) (hx : x ⊆ range (n-1)) : f (f x) = x := by
    ext j
    simp only [f,mem_sdiff]
    exact ⟨fun h => by tauto,fun h => ⟨hx h,by tauto⟩⟩
  have spec (x : Finset ℕ) (hx : x ⊆ range (n-1)) (hc : x.card = k) :
      x ∈ cells n (words n r) ↔ f x ∈ spaced a m (n-1-k) := by
    rw [separated hr hn hx (by omega) (by omega),mem_spaced]
    unfold f
    rw [card_sdiff_of_subset hx,card_range,hc]
    simp only [mem_sdiff,mem_range]
    constructor
    · rintro ⟨hs,he⟩
      refine ⟨?_,trivial,hs⟩
      rintro j ⟨hj,hx'⟩
      split at ha
      next h =>
        obtain ⟨h0,hl⟩ := he h
        have h1 : j ≠ 0 := by rintro rfl; contradiction
        have h2 : j ≠ n-2 := fun e => hx' (e.symm ▸ hl)
        omega
      next => omega
    rintro ⟨hb,_,hs⟩
    refine ⟨hs,?_⟩
    intro e
    rw [ite_eq_left e] at ha
    constructor
    · by_contra hn'
      have := hb 0 ⟨by omega,hn'⟩
      omega
    by_contra hn'
    have := hb (n-2) ⟨by omega,hn'⟩
    omega
  refine card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x h
    obtain ⟨h,hc⟩ := mem_filter.mp h
    exact (spec x (mem_words.mp (mem_filter.mp h).1).1 hc).mp h
  · intro x hx y hy he
    have h := congrArg f he
    change f (f x) = f (f y) at h
    rwa [eq x (mem_words.mp (mem_filter.mp (mem_filter.mp hx).1).1).1,
      eq y (mem_words.mp (mem_filter.mp (mem_filter.mp hy).1).1).1] at h
  intro y hy
  obtain ⟨hb,hc,_⟩ := mem_spaced.mp hy
  have sub : y ⊆ range (n-1) := by
    intro j hj
    have := hb j hj
    rw [mem_range]
    split at ha <;> omega
  have hx : f y ⊆ range (n-1) := sdiff_subset
  have he : (f y).card = k := by
    unfold f
    rw [card_sdiff_of_subset sub,card_range,hc]; omega
  exact ⟨f y,mem_filter.mpr ⟨(spec _ hx he).mpr (by rw [eq y sub]; exact hy), he⟩,eq y sub⟩

theorem cyclic_all_sizes (r n : ℕ) (hr : 3 ≤ r) (hn : r ≤ n) :
    ((cells n (words n r)).card : ℤ) = cyclic r n := by
  let T := cells n (words n r)
  let A := T.filter fun x => x.card = r-2
  let B := T.filter fun x => x.card = r-1
  have e : T = words n (r-2) ∪ A ∪ B := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    constructor
    · intro h
      have hx := mem_words.mp (mem_filter.mp h).1
      rw [mem_words]; grind
    rintro ((h | h) | h)
    · exact low_complete hr h
    · exact h.1
    exact h.1
  have hd : Disjoint (words n (r-2)) A := by
    rw [disjoint_left]
    intro x hx ha
    have := (mem_words.mp hx).2
    have := (mem_filter.mp ha).2
    omega
  have hd' : Disjoint (words n (r-2) ∪ A) B := by
    rw [disjoint_left]
    intro x hx hb
    have := (mem_filter.mp hb).2
    rcases mem_union.mp hx with h | h
    · have := (mem_words.mp h).2; omega
    have := (mem_filter.mp h).2; omega
  have ha : A.card = (r-1).choose (n-r+1) := by
    unfold A T
    rw [layer r n (r-2) 0 (n-1) hr hn le_rfl (by omega)
      (by rw [ite_eq_right (by omega)]) (by omega),spaced_count,
      show n-1-(r-2) = n-r+1 by omega, show n-1+1-(n-r+1) = r-1 by omega]
  have hb : B.card = (r-2).choose (n-r) := by
    unfold B T
    rw [layer r n (r-1) 1 (n-3) hr hn (by omega) (by omega)
      (by rw [ite_eq_left rfl]) (by omega),spaced_count,
      show n-1-(r-1) = n-r by omega, show n-3+1-(n-r) = r-2 by omega]
  change (T.card : ℤ) = _
  rw [e,card_union_of_disjoint hd',card_union_of_disjoint hd,count_words,ha,hb]
  rfl

end RoudneffConjectureDim
