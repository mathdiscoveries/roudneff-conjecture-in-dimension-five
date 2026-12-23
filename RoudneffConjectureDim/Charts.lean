/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Inversions relative to the natural order contribute one sign bit each.
The linear and constant terms are reorientations and global sign. -/
def chart (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c : ZMod 2) (B : Finset ℕ) : ZMod 2 :=
  c + ∑ i ∈ B, (u i + ∑ j ∈ B, if i < j ∧ L j i then (1 : ZMod 2) else 0)

/-- Strict order with fixed origin and direction, and normalized sign at a. -/
def Frame (E : Finset ℕ) (a b d : ℕ) (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) : Prop :=
  (∀ i ∈ E, L i i = false) ∧
  (∀ i ∈ E, ∀ j ∈ E, i ≠ j → L i j = !L j i) ∧
  (∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, L i j → L j k → L i k) ∧
  (∀ i ∈ E, i ≠ a → L a i) ∧ L b d ∧ u a = 0

variable {E B : Finset ℕ} {a b d i j r : ℕ} {L M : ℕ → ℕ → Bool}
  {u v : ℕ → ZMod 2} {c e : ZMod 2}

lemma restrict_frame (h : Frame E a b d L u) (hs : B ⊆ E) : Frame B a b d L u :=
  ⟨fun _ hi => h.1 _ (hs hi), fun _ hi _ hj => h.2.1 _ (hs hi) _ (hs hj),
    fun _ hi _ hj _ hk => h.2.2.1 _ (hs hi) _ (hs hj) _ (hs hk),
    fun _ hi => h.2.2.2.1 _ (hs hi), h.2.2.2.2⟩

def invBit (L : ℕ → ℕ → Bool) (i j : ℕ) : ZMod 2 :=
  if i < j ∧ L j i then 1 else 0

def pairBit (L : ℕ → ℕ → Bool) (i j : ℕ) := invBit L i j + invBit L j i

lemma chart_insert (hi : i ∉ B) :
    chart L u c (insert i B) =
      chart L u c B + u i + ∑ j ∈ B, pairBit L i j := by
  unfold chart pairBit invBit
  rw [sum_insert hi]
  simp only [sum_insert hi, lt_self_iff_false,false_and,ite_false,sum_add_distrib]
  abel

lemma four_terms (hi : i ∉ B) (hj : j ∉ B) (hne : i ≠ j) :
    chart L u c (insert i (insert j B)) =
      chart L u c (insert i B) + chart L u c (insert j B) -
      chart L u c B + pairBit L i j := by
  rw [chart_insert (by simp [hi,hne]),sum_insert hj,chart_insert hi]
  abel

lemma origin_pair (h : Frame E a b d L u) (g : Frame E a b d M v)
    (ha : a ∈ E) (hi : i ∈ E) (ne : i ≠ a) : pairBit L a i = pairBit M a i := by
  have hl := h.2.2.2.1 i hi ne
  have hm := g.2.2.2.1 i hi ne
  simp [pairBit,invBit,h.2.1 i hi a ha ne,g.2.1 i hi a ha ne,hl,hm]

lemma pair_eq (h : Frame E a b d L u) (g : Frame E a b d M v)
    (hi : i ∈ E) (hj : j ∈ E) (ne : i ≠ j) :
    pairBit L i j = pairBit M i j ↔ L i j = M i j := by
  unfold pairBit invBit
  rcases lt_or_gt_of_ne ne with lt | lt
  · simp [lt,not_lt_of_ge lt.le,h.2.1 j hj i hi ne.symm,g.2.1 j hj i hi ne.symm]
    cases L i j <;> cases M i j <;> decide
  simp [lt,not_lt_of_ge lt.le]
  cases L i j <;> cases M i j <;> decide

lemma compare_three (h : Frame E a b d L u) (g : Frame E a b d M v)
    (ha : a ∈ E) (hi : i ∈ E) (hj : j ∈ E) {k : ℕ} (hk : k ∈ E)
    (_ia : i ≠ a) (ja : j ≠ a) (ka : k ≠ a) (ij : i ≠ j) (ik : i ≠ k)
    (hr : 2 ≤ r) (hm : r+2 ≤ E.card)
    (same : ∀ B ⊆ E, B.card = r → chart L u c B = chart M v e B)
    (agree : L i j = M i j) : L i k = M i k := by
  obtain ⟨W,sub,hw⟩ := exists_subset_card_eq (s := E \ {a,i,j,k}) (n := r-2)
    (by have := le_card_sdiff {a,i,j,k} E
        have ht : ({a,i,j,k} : Finset ℕ).card ≤ 4 := by
          have := card_insert_le a {i,j,k}
          have := card_insert_le i {j,k}
          have := card_le_two (a := j) (b := k)
          omega
        omega)
  have sw : W ⊆ E := sub.trans sdiff_subset
  have wa : a ∉ W := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
  have wi : i ∉ W := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
  have wj : j ∉ W := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
  have wk : k ∉ W := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
  have test (x y : ℕ) (hx : x ∈ E) (hy : y ∈ E) (wx : x ∉ W) (wy : y ∉ W) (xy : x ≠ y) :=
    same (insert x (insert y W)) (insert_subset hx (insert_subset hy sw))
      (by rw [card_insert_of_notMem (by simp [wx,xy]),card_insert_of_notMem wy]; omega)
  have p := test i j hi hj wi wj ij
  have q := test i k hi hk wi wk ik
  have s := test a j ha hj wa wj ja.symm
  have t := test a k ha hk wa wk ka.symm
  rw [four_terms wi wj ij, four_terms (L := M) wi wj ij,
    (pair_eq h g hi hj ij).mpr agree] at p
  rw [four_terms wi wk ik, four_terms (L := M) wi wk ik] at q
  rw [four_terms wa wj ja.symm, four_terms (L := M) wa wj ja.symm, origin_pair h g ha hj ja] at s
  rw [four_terms wa wk ka.symm, four_terms (L := M) wa wk ka.symm, origin_pair h g ha hk ka] at t
  apply (pair_eq h g hi hk ik).mp
  grind

lemma chart_congr (h : ∀ i ∈ B, ∀ j ∈ B, L i j = M i j)
    (hu : ∀ i ∈ B, u i = v i) : chart L u c B = chart M v c B := by
  unfold chart
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [hu i hi]
  congr 1
  exact sum_congr rfl fun j hj => by rw [h j hj i hi]

theorem chart_unique (E : Finset ℕ) (r a b d : ℕ)
    (L M : ℕ → ℕ → Bool) (u v : ℕ → ZMod 2) (c e : ZMod 2)
    (h : Frame E a b d L u) (g : Frame E a b d M v)
    (ha : a ∈ E) (hb : b ∈ E) (hd : d ∈ E)
    (ba : b ≠ a) (da : d ≠ a) (bd : b ≠ d)
    (hr : 2 ≤ r) (hm : r+2 ≤ E.card)
    (same : ∀ B ⊆ E, B.card = r → chart L u c B = chart M v e B) :
    (∀ i ∈ E, ∀ j ∈ E, L i j = M i j) ∧ (∀ i ∈ E, u i = v i) ∧ c = e := by
  have flip (i j) (hi : i ∈ E) (hj : j ∈ E) (ne : i ≠ j) (eq : L i j = M i j) :
      L j i = M j i := by rw [h.2.1 j hj i hi ne.symm,g.2.1 j hj i hi ne.symm,eq]
  have first (i) (hi : i ∈ E) (ia : i ≠ a) (ib : i ≠ b) : L b i = M b i :=
    compare_three h g ha hb hd hi ba da ia bd ib.symm hr hm same
      (h.2.2.2.2.1.trans g.2.2.2.2.1.symm)
  have ord (i) (hi : i ∈ E) (j) (hj : j ∈ E) : L i j = M i j := by
    by_cases ij : i = j
    · subst j; rw [h.1 i hi,g.1 i hi]
    by_cases ia : i = a
    · subst i; rw [h.2.2.2.1 j hj (Ne.symm ij),g.2.2.2.1 j hj (Ne.symm ij)]
    by_cases ja : j = a
    · subst j
      exact flip a i ha hi (Ne.symm ia) ((h.2.2.2.1 i hi ia).trans (g.2.2.2.1 i hi ia).symm)
    by_cases ib : i = b
    · subst i; exact first j hj ja (Ne.symm ij)
    exact compare_three h g ha hi hb hj ia ba ja ib ij hr hm same
      (flip b i hb hi (Ne.symm ib) (first i hi ia ib))
  have coeff (i) (hi : i ∈ E) : u i = v i := by
    by_cases ia : i = a
    · subst i; rw [h.2.2.2.2.2,g.2.2.2.2.2]
    obtain ⟨W,sub,hw⟩ := exists_subset_card_eq (s := E \ {a,i}) (n := r-1)
      (by have := le_card_sdiff {a,i} E
          have := card_le_two (a := a) (b := i)
          omega)
    have sw : W ⊆ E := sub.trans sdiff_subset
    have test (j) (hj : j ∈ E) (wj : j ∉ W) :
        chart L u c W + u j = chart L v e W + v j := by
      have s := insert_subset hj sw
      have t := same (insert j W) s (by rw [card_insert_of_notMem wj]; omega)
      rw [chart_congr (L := M) (M := L) (u := v) (v := v)
        (B := insert j W) (fun x hx y hy => (ord x (s hx) y (s hy)).symm)
        (fun _ _ => rfl), chart_insert wj, chart_insert (u := v) wj] at t
      exact add_right_cancel t
    have t := test a ha (fun he => (mem_sdiff.mp (sub he)).2 (by simp))
    rw [h.2.2.2.2.2,g.2.2.2.2.2,add_zero,add_zero] at t
    have z := test i hi (fun he => (mem_sdiff.mp (sub he)).2 (by simp))
    rw [t] at z
    exact add_left_cancel z
  refine ⟨ord,coeff,?_⟩
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq (s := E) (n := r) (by omega)
  have z := same W hw hc
  rw [chart_congr (L := L) (M := M) (u := u) (v := v)
    (fun x hx y hy => ord x (hw hx) y (hw hy)) (fun x hx => coeff x (hw hx))] at z
  exact add_right_cancel z

/-- A normalized alternating description on E for fixed anchors. -/
def Fits (E : Finset ℕ) (r a b d : ℕ) (χ : Finset ℕ → ZMod 2) : Prop :=
  ∃ L u c, Frame E a b d L u ∧ ∀ B ⊆ E, B.card = r → χ B = chart L u c B

theorem glue (E D : Finset ℕ) (r a b d : ℕ) (χ : Finset ℕ → ZMod 2)
    (hr : 2 ≤ r) (hm : r+4 ≤ E.card) (hs : 4 ≤ D.card)
    (ha : a ∈ E \ D) (hb : b ∈ E \ D) (hd : d ∈ E \ D)
    (ba : b ≠ a) (da : d ≠ a) (bd : b ≠ d)
    (h : ∀ i ∈ D, Fits (E.erase i) r a b d χ) :
    ∃ L u c, Frame E a b d L u ∧
      ∀ B ⊆ E, B.card = r → ¬ D ⊆ B → χ B = chart L u c B := by
  unfold Fits at h
  classical
  have pick (i j k : ℕ) : ∃ z : D, i ≠ z.val ∧ j ≠ z.val ∧ k ≠ z.val := by
    obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card
      (s := {i,j,k}) (t := D) (by
        have := card_insert_le i {j,k}
        have := card_le_two (a := j) (b := k)
        omega)
    simp only [mem_insert,mem_singleton] at hne
    exact ⟨⟨z,hz⟩, by grind⟩
  choose p hp using pick
  have hh (z : D) := h z.val z.property
  choose F v g fr val using hh
  have anc {x : ℕ} (hx : x ∈ E \ D) (z : D) : x ≠ z.val :=
    fun eq => (mem_sdiff.mp hx).2 (eq.symm ▸ z.property)
  have over (z w : D) :=
    let A := E \ {z.val,w.val}
    have subz : A ⊆ E.erase z.val := by
      intro i hi; simp [A] at hi; simp; grind
    have subw : A ⊆ E.erase w.val := by
      intro i hi; simp [A] at hi; simp; grind
    have member (x) (hx : x ∈ E \ D) : x ∈ A :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,by simp [anc hx z,anc hx w]⟩
    have size : r+2 ≤ A.card := by
      have := le_card_sdiff {z.val,w.val} E
      have := card_le_two (a := z.val) (b := w.val)
      unfold A; omega
    chart_unique A r a b d (F z) (F w) (v z) (v w) (g z) (g w)
      (restrict_frame (fr z) subz) (restrict_frame (fr w) subw)
      (member _ ha) (member _ hb) (member _ hd) ba da bd hr size
      (fun B s e => (val z B (s.trans subz) e).symm.trans (val w B (s.trans subw) e))
  let L := fun i j => F (p i j a) i j
  let u := fun i => v (p i a a) i
  let c := g (p a a a)
  have same (z : D) (i j) (hi : i ∈ E) (hj : j ∈ E) (iz : i ≠ z.val) (jz : j ≠ z.val) :
      L i j = F z i j :=
    (over (p i j a) z).1 i (mem_sdiff.mpr ⟨hi,by simp [(hp i j a).1,iz]⟩)
      j (mem_sdiff.mpr ⟨hj,by simp [(hp i j a).2.1,jz]⟩)
  have sign (z : D) (i) (hi : i ∈ E) (iz : i ≠ z.val) : u i = v z i :=
    (over (p i a a) z).2.1 i (mem_sdiff.mpr ⟨hi,by simp [(hp i a a).1,iz]⟩)
  refine ⟨L,u,c,⟨?_,?_,?_,?_,(fr (p b d a)).2.2.2.2.1,(fr (p a a a)).2.2.2.2.2⟩,?_⟩
  · exact fun i hi => (fr (p i i a)).1 i (mem_erase.mpr ⟨(hp i i a).1,hi⟩)
  · intro i hi j hj ij
    obtain ⟨iz,jz,_⟩ := hp i j a
    rw [same _ j i hj hi jz iz]
    exact (fr (p i j a)).2.1 i (mem_erase.mpr ⟨iz,hi⟩) j (mem_erase.mpr ⟨jz,hj⟩) ij
  · intro i hi j hj k hk
    obtain ⟨iz,jz,kz⟩ := hp i j k
    rw [same _ i j hi hj iz jz,same _ j k hj hk jz kz,same _ i k hi hk iz kz]
    exact (fr (p i j k)).2.2.1 i (mem_erase.mpr ⟨iz,hi⟩) j (mem_erase.mpr ⟨jz,hj⟩)
      k (mem_erase.mpr ⟨kz,hk⟩)
  · intro i hi ia
    exact (fr (p a i a)).2.2.2.1 i (mem_erase.mpr ⟨(hp a i a).2.1,hi⟩) ia
  intro B hB hc hD
  obtain ⟨z,hz,hout⟩ := not_subset.mp hD
  let w : D := ⟨z,hz⟩
  have ne (i) (hi : i ∈ B) : i ≠ w.val := fun e => hout (show w.val ∈ B from e ▸ hi)
  rw [val w B (fun i hi => mem_erase.mpr ⟨ne i hi,hB hi⟩) hc,(over w (p a a a)).2.2]
  exact (chart_congr (fun i hi j hj => same w i j (hB hi) (hB hj) (ne i hi) (ne j hj))
    (fun i hi => sign w i (hB hi) (ne i hi))).symm

end RoudneffConjectureDim
