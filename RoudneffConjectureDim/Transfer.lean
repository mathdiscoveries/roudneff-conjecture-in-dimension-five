/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Last
public import RoudneffConjectureDim.Projection
public import RoudneffConjectureDim.Topes
public import RoudneffConjectureDim.Dual
public import RoudneffConjectureDim.Seven
public import RoudneffConjectureDim.RankThree
public import RoudneffConjectureDim.Dichotomy
public import RoudneffConjectureDim.Circuits
public import RoudneffConjectureDim.Minors
public import RoudneffConjectureDim.Enumeration

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- A split at size n+1. T is in coordinates with the distinguished
element last. P records attainable projective counts in the two minors. -/
def Splits (P : ℕ → ℕ → ℕ → Prop) (r n c : ℕ) : Prop :=
  ∃ T ⊆ (range n).powerset, (cells (n+1) T).card = c ∧
    P r n (cells n (side n false T ∪ side n true T)).card ∧
    P (r-1) n (cells n (side n false T ∩ side n true T)).card

/-- Some noncyclic uniform sign table of rank r on n labels has c complete cells. -/
def Attains (r n c : ℕ) : Prop :=
  ∃ χ, UniformGP (range n) r χ ∧ Noncyclic (range n) r χ ∧ number r n χ = c

lemma failed_deletion {E : Finset ℕ} {r z : ℕ} {χ : Finset ℕ → ZMod 2}
    (bad : ¬ AltDel E r χ z) : Noncyclic (E.erase z) r χ := by
  intro p q s _ _ _ _ _ _ h
  apply bad
  intro a b d ha hb hd ba da bd
  exact reanchor _ _ p q s a b d χ h ha hb hd ba da bd

lemma two_cases {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 4 ≤ r) (hn : r+4 ≤ n)
    (gp : UniformGP (range n) r χ) (nc : Noncyclic (range n) r χ) :
    IntervalError (range n) r χ ∨
    ∃ z ∈ range n, Noncyclic ((range n).erase z) r χ ∧
      Noncyclic ((range n).erase z) (n-r) (complement (range n) χ) := by
  have nd := dual_nc _ _ _ nc
  have d := dichotomy (range n) r χ _ hr (by rw [card_range]; omega) ⟨gp,nc,nd⟩
  rw [card_range] at d
  rcases d with err | ⟨z,hz,del,con⟩
  · exact Or.inl err
  exact Or.inr ⟨z,hz,failed_deletion del,failed_deletion con⟩

lemma actual_minors {r m : ℕ}
    {η : Finset ℕ → ZMod 2} (hr : 4 ≤ r) (hm : r+4 ≤ m)
    (gp : UniformGP (range m) r η)
    (nd : Noncyclic (range (m-1)) r η)
    (nc : Noncyclic (range (m-1)) (r-1) (contractLast (m-1) η)) :
    ∃ a b, Attains r (m-1) a ∧ Attains (r-1) (m-1) b ∧ number r m η ≤ a+b := by
  obtain _|r := r
  · omega
  obtain _|m := m
  · omega
  obtain ⟨g,h⟩ := last_gp _ _ _ gp
  exact ⟨_,_,⟨η,g,nd,rfl⟩,⟨_,h,nc,rfl⟩,last_bound r m η (by omega)⟩

theorem strict_minor_bound (P : ℕ → ℕ → ℕ → Prop) (r n b c : ℕ)
    (hr : 4 ≤ r) (hb : Starts r b) (hn : b ≤ n)
    (del : ∀ a, P r n a → gap r n ≤ cyclic r n - a)
    (con : ∀ a, P (r-1) n a → gap (r-1) n ≤ cyclic (r-1) n - a)
    (split : Splits P r n c) :
    (r:ℤ)-2 < cyclic r (n+1) - c := by
  obtain ⟨T,ht,he,hd,hk⟩ := split
  have := ((thresholds r hr).2 b hb).2.1
  have := deletion_contraction n T (by omega) ht
  have := strict_split r n b hr hb hn
  have := del _ hd
  have := con _ hk
  omega

/-- Embedding a short forbidden pattern into a longer word by repeating
letters moves its change positions along an injection of gaps. -/
theorem short_obstruction (r n : ℕ) (x : Finset ℕ) (f : ℕ → ℕ)
    (T : Finset (Finset ℕ)) (hr : 3 ≤ r) (hx : x ⊆ range (r-1))
    (hf : Set.InjOn f ↑(range (r-1))) (hmap : ∀ i < r-1, f i < n-1)
    (hT : T ⊆ words n r)
    (π : Finset ℕ → Finset ℕ)
    (extendBack : ∀ y ⊆ range (r-1), π (y.image f) = y)
    (lift : ∀ y, ∀ w ∈ ball r (π y), ∃ z ∈ ball n y, π z = w)
    (absent : ∀ y ∈ T, π y ≠ x) :
    (cells n T).card + (r-2) ≤ (cells n (words n r)).card := by
  let S := words r (r-2) ∩ ball r x
  let U := S.image (fun y => y.image f)
  have inj : U.card = S.card := by
    apply card_image_of_injOn
    intro y hy z hz eq
    change y.image f = z.image f at eq
    have a := (mem_words.mp (mem_inter.mp hy).1).1
    have b := (mem_words.mp (mem_inter.mp hz).1).1
    ext i
    constructor
    · intro h
      have hi := mem_image_of_mem f h
      rw [eq] at hi
      obtain ⟨j,hj,e⟩ := mem_image.mp hi
      rwa [← hf (b hj) (a h) e]
    intro h
    have hi := mem_image_of_mem f h
    rw [← eq] at hi
    obtain ⟨j,hj,e⟩ := mem_image.mp hi
    rwa [← hf (a hj) (b h) e]
  have sub : U ⊆ cells n (words n r) \ cells n T := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hw,hb⟩ := mem_inter.mp hz
    obtain ⟨a,b⟩ := mem_words.mp hw
    refine mem_sdiff.mpr ⟨low_complete hr (mem_words.mpr ⟨?_,lt_of_le_of_lt card_image_le b⟩),
      ?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hmap _ (mem_range.mp (a hi)))
    intro complete
    have close : x ∈ ball r (π (z.image f)) := by rw [extendBack _ a]; exact ball_symm hb
    obtain ⟨w,hw,eq⟩ := lift _ _ close
    exact absent _ (mem_cells.mp complete hw) eq
  have mono : cells n T ⊆ cells n (words n r) :=
    fun _ h => mem_cells.mpr ((mem_cells.mp h).trans hT)
  have h := card_le_card sub
  rw [inj] at h
  have hb : r-2 ≤ S.card := short_ball r x hr hx
  have := card_sdiff_add_card_eq_card mono
  omega


end RoudneffConjectureDim
