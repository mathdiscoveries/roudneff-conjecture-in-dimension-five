/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import RoudneffConjectureDim.Charts
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace RoudneffConjectureDim
open Finset

variable {E B : Finset ℕ} {a b d p q s i j r : ℕ} {L M : ℕ → ℕ → Bool}
  {u : ℕ → ZMod 2} {c : ZMod 2}

def rotateOrder (L : ℕ → ℕ → Bool) (a i j : ℕ) : Bool := L i j ^^ L i a ^^ L j a

lemma rotated (h : Frame E p q s L u) (ha : a ∈ E)
    (dir : rotateOrder L a b d) :
    Frame E a b d (rotateOrder L a) (fun _ => 0) := by
  refine ⟨?_,?_,?_,?_,dir,rfl⟩
  · intro i hi; simp [rotateOrder,h.1 i hi]
  · intro i hi j hj ne
    unfold rotateOrder
    rw [h.2.1 i hi j hj ne]
    cases L j i <;> cases L i a <;> cases L j a <;> decide
  · intro i hi j hj k hk
    have cut (x y) (hx : x ∈ E) (hy : y ∈ E) := h.2.2.1 x hx y hy a ha
    have across (x y) (hx : x ∈ E) (hy : y ∈ E) (e : L x a = true) (g : L y a = false) :
        L x y = true := by
      have ne : x ≠ y := by rintro rfl; grind
      rw [h.2.1 x hx y hy ne]
      have := cut y x hy hx
      grind
    have := across i j hi hj
    have := across j k hj hk
    have := across i k hi hk
    have := cut i j hi hj
    have := cut i k hi hk
    have := cut j k hj hk
    have := h.2.2.1 i hi j hj k hk
    cases hi' : L i a <;> cases hj' : L j a <;> cases hk' : L k a <;>
      simp [rotateOrder,hi',hj',hk'] <;> grind
  intro i hi ne
  simp [rotateOrder,h.1 a ha,h.2.1 a ha i hi ne.symm]

lemma pair_delta {w : ℕ → ZMod 2} {z : ZMod 2}
    (delta : ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      pairBit M i j = pairBit L i j + w i + w j + z)
    (hs : B ⊆ E) :
    chart M u c B = chart L u c B + ((B.card-1 : ℕ) : ZMod 2) * (∑ i ∈ B, w i) +
      (B.card.choose 2 : ZMod 2) * z := by
  induction B using Finset.induction_on with
  | empty => simp [chart]
  | @insert i B hi ih =>
    have e : ∑ j ∈ B, pairBit M i j = ∑ j ∈ B, (pairBit L i j + w i + w j + z) :=
      sum_congr rfl fun j hj => delta i (hs (mem_insert_self ..)) j
        (hs (mem_insert_of_mem hj)) (by rintro rfl; contradiction)
    rw [chart_insert hi,chart_insert hi,ih ((subset_insert ..).trans hs),e,
      sum_insert hi,card_insert_of_notMem hi,Nat.choose_succ_succ]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.choose_one_right,Nat.cast_add,Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos B.card with hb|hb
    · have := card_eq_zero.mp hb
      subst B; simp
    rw [Nat.cast_sub hb,Nat.cast_one]
    ring

lemma absorb (h : Frame E a b d M (fun _ => 0)) (w : ℕ → ZMod 2) (z : ZMod 2)
    (r : ℕ) (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c : ZMod 2)
    (delta : ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      pairBit M i j = pairBit L i j + w i + w j + z) :
    Fits E r a b d (chart L u c) := by
  let K : ZMod 2 := ↑(r-1 : ℕ)
  let t := u a - K * w a
  let v := fun i => u i - K * w i - t
  let e := c - (r.choose 2 : ZMod 2) * z + r * t
  refine ⟨M,v,e,⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,sub_self _⟩,?_⟩
  intro B sub sz
  rw [pair_delta delta sub,sz]
  simp only [chart,e,v,sub_add_eq_add_sub,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul,sz]
  unfold K
  ring

def back (L : ℕ → ℕ → Bool) (a i j : ℕ) : Bool :=
  if i = a ∨ j = a then L i j else L j i

lemma back_frame (h : Frame E a d b L u) (ha : a ∈ E) (hb : b ≠ a) (hd : d ≠ a) :
    Frame E a b d (back L a) (fun _ => 0) := by
  have last (i) (hi : i ∈ E) (ne : i ≠ a) : L i a = false := by
    simp [h.2.1 i hi a ha ne,h.2.2.2.1 i hi ne]
  refine ⟨?_,?_,?_,?_,by simp [back,hb,hd,h.2.2.2.2.1],rfl⟩
  · intro i hi; simp [back,h.1 i hi]
  · intro i hi j hj ne
    by_cases e : i = a ∨ j = a
    · simp [back,e,or_comm.mp e,h.2.1 i hi j hj ne]
    simp [back,e,mt or_comm.mp e,h.2.1 j hj i hi ne.symm]
  · intro i hi j hj k hk
    by_cases e : i = a
    · subst i; by_cases e : k = a
      · subst k; by_cases g : j = a
        · subst j; simp [back,h.1 a hi]
        simp [back,last _ hj g]
      simp [back,h.2.2.2.1 k hk e]
    by_cases f : j = a
    · subst j; simp [back,last _ hi e]
    by_cases g : k = a
    · subst k; simp [back,last _ hj f]
    simp only [back,e,f,g,or_self,ite_false]
    exact fun ij jk => h.2.2.1 k hk j hj i hi jk ij
  intro i hi ne; simp [back,h.2.2.2.1 i hi ne]

lemma rotate_delta (L : ℕ → ℕ → Bool) (a i j : ℕ) (ne : i ≠ j) :
    pairBit (rotateOrder L a) i j = pairBit L i j +
      (if L i a then 1 else 0) + (if L j a then 1 else 0) + 0 := by
  rcases lt_or_gt_of_ne ne with e|e <;>
    simp only [pairBit,invBit,rotateOrder,e,not_lt_of_ge e.le,true_and,false_and,ite_false] <;>
    cases L i a <;> cases L j a <;> cases L i j <;> cases L j i <;> decide

lemma back_delta (h : Frame E a d b L u) (hi : i ∈ E) (hj : j ∈ E) (ne : i ≠ j) :
    pairBit (back L a) i j = pairBit L i j +
      (if i = a then 1 else 0) + (if j = a then 1 else 0) + 1 := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases e : i = a
  · subst i; simp [pairBit,invBit,back,ne.symm,add_assoc,two]
  by_cases f : j = a
  · subst j; simp [pairBit,invBit,back,ne,add_assoc,two]
  rcases lt_or_gt_of_ne ne with g|g <;>
    simp only [pairBit,invBit,back,g,not_lt_of_ge g.le,true_and,false_and,ite_false,
      e,f,or_self,h.2.1 i hi j hj ne] <;> cases L j i <;> decide

theorem reanchor (E : Finset ℕ) (r p q s a b d : ℕ) (χ : Finset ℕ → ZMod 2)
    (h : Fits E r p q s χ) (ha : a ∈ E) (hb : b ∈ E) (hd : d ∈ E)
    (ba : b ≠ a) (da : d ≠ a) (bd : b ≠ d) : Fits E r a b d χ := by
  obtain ⟨L,u,c,frame,eq⟩ := h
  let R := rotateOrder L a
  let w := fun i => if L i a then (1 : ZMod 2) else 0
  suffices Fits E r a b d (chart L u c) by
    obtain ⟨M,v,e,f,t⟩ := this
    exact ⟨M,v,e,f,fun B hs sz => (eq B hs sz).trans (t B hs sz)⟩
  by_cases g : R b d = true
  · exact absorb (rotated frame ha g) w 0 r L u c
      (fun i _ j _ ne => rotate_delta L a i j ne)
  have rev : R d b = true := by
    unfold R rotateOrder at *
    rw [frame.2.1 d hd b hb bd.symm]
    cases e : L b d <;> cases e' : L b a <;> cases e'' : L d a <;> simp_all
  have f := rotated frame ha rev
  refine absorb (back_frame f ha ba da) (fun i => w i + if i = a then 1 else 0) 1 r L u c ?_
  intro i hi j hj ne
  rw [back_delta f hi hj ne,rotate_delta L a i j ne]
  unfold w
  abel

end RoudneffConjectureDim
