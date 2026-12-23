/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Normalize
public import RoudneffConjectureDim.Dichotomy

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- The shuffle factor of an oriented dual is ignored up to reorientation. -/
def complement (E : Finset ℕ) (χ : Finset ℕ → ZMod 2) (B : Finset ℕ) := χ (E \ B)

lemma dual_chart (E : Finset ℕ) (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c : ZMod 2)
    (B : Finset ℕ) (sub : B ⊆ E) :
    chart L u c (E \ B) =
      chart L (fun i => -u i - ∑ j ∈ E, pairBit L i j) (chart L u c E) B := by
  induction B using Finset.induction_on with
  | empty => simp [chart]
  | @insert i B hi ih =>
    have hiE := sub (mem_insert_self ..)
    have hs := (subset_insert i B).trans sub
    specialize ih hs
    have h : i ∉ E \ insert i B := by simp
    let f := pairBit L i
    have sum : ∑ j ∈ E \ insert i B, pairBit L i j + (∑ j ∈ B, pairBit L i j) =
        ∑ j ∈ E, pairBit L i j := by
      have e := sum_sdiff sub (f := f)
      rw [sum_insert hi,show f i = 0 by simp [f,pairBit,invBit],zero_add] at e
      exact e
    rw [show E \ B = insert i (E \ insert i B) by ext; simp; grind,chart_insert h] at ih
    rw [chart_insert hi]
    grind

lemma dual_nc (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2)
    (nc : Noncyclic E r χ) : Noncyclic E (E.card-r) (complement E χ) := by
  rintro a b d ha hb hd ba da bd ⟨L,u,c,h,eq⟩
  apply nc a b d ha hb hd ba da bd
  let v := fun i => -u i - ∑ j ∈ E, pairBit L i j
  let w := fun i => v i - v a
  refine ⟨L,w,chart L u c E + r * v a,⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,sub_self _⟩,?_⟩
  intro B sub sz
  have e := eq (E \ B) sdiff_subset (by rw [card_sdiff_of_subset sub,sz])
  rw [complement,_root_.sdiff_sdiff_eq_self sub,dual_chart E L u c B sub] at e
  rw [e]
  simp only [chart,w,v,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sz]
  ring

theorem dual_ncyclic (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) (hr : r ≤ E.card) :
    Noncyclic E r χ ↔ Noncyclic E (E.card-r) (complement E χ) := by
  refine ⟨dual_nc E r χ,?_⟩
  intro h
  have nc := dual_nc _ _ _ h
  rw [Nat.sub_sub_self hr] at nc
  rintro a b d ha hb hd ba da bd ⟨L,u,c,g,e⟩
  apply nc a b d ha hb hd ba da bd
  refine ⟨L,u,c,g,?_⟩
  intro B hs sz
  rw [complement,complement,_root_.sdiff_sdiff_eq_self hs,e B hs sz]

end RoudneffConjectureDim
