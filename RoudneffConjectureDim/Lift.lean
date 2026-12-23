/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Check
public import RoudneffConjectureDim.Reduce

/-! # Moving a table onto a listed minor

A table whose last deletion or contraction is equivalent to a given table is
itself equivalent to one that extends the given table exactly. This lets a
search start from one representative of each class. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

lemma chart_const (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c d : ZMod 2) (B : Finset ℕ) :
    chart L u (c+d) B = chart L u c B + d := by
  unfold chart; ring

/-- Extend a relabelling of the first `m` elements by fixing the last one. -/
theorem lift {m r : ℕ} (χ : Finset ℕ → ZMod 2) {σ : ℕ → ℕ} (u : ℕ → ZMod 2)
    (hb : Set.BijOn σ ↑(range m) ↑(range m)) (e t : ZMod 2) :
    ∃ η, Sim (range (m+1)) (range (m+1)) r χ η ∧
      ∀ B ⊆ range m,
        η B = χ (B.image σ) + chart (fun i j => decide (σ i < σ j)) u e B ∧
        η (insert m B) = contractLast m χ (B.image σ) +
          chart (fun i j => decide (σ i < σ j)) u (e+t) B := by
  let ρ := fun i => if i < m then σ i else i
  let v := fun i => if i < m then u i else t
  let L := fun i j => decide (ρ i < ρ j)
  have low (i) (hi : i < m) : ρ i = σ i := ite_eq_left hi
  have top : ρ m = m := ite_eq_right (lt_irrefl m)
  have into (i) (hi : i < m) : σ i < m := by simpa using hb.mapsTo (by simpa using hi)
  have whole : Set.BijOn ρ ↑(range (m+1)) ↑(range (m+1)) := by
    refine ⟨fun i hi => ?_,fun i hi j hj h => ?_,fun i hi => ?_⟩
    · have hi : i < m+1 := by simpa using hi
      by_cases g : i < m
      · have := into i g
        simp [low i g]; omega
      · have : i = m := by omega
        subst this; simp [top]
    · have hi : i < m+1 := by simpa using hi
      have hj : j < m+1 := by simpa using hj
      by_cases g : i < m <;> by_cases k : j < m
      · rw [low i g,low j k] at h
        exact hb.injOn (by simpa using g) (by simpa using k) h
      · have : j = m := by omega
        subst this
        rw [low i g,top] at h
        have := into i g; omega
      · have : i = m := by omega
        subst this
        rw [low j k,top] at h
        have := into j k; omega
      · omega
    · have hi : i < m+1 := by simpa using hi
      by_cases g : i < m
      · obtain ⟨j,hj,h⟩ := hb.surjOn (by simpa using g : i ∈ (↑(range m) : Set ℕ))
        have hj : j < m := by simpa using hj
        exact ⟨j,by simp; omega,by rw [low j hj,h]⟩
      · have : i = m := by omega
        subst this
        exact ⟨i,by simp,top⟩
  refine ⟨fun B => χ (B.image ρ) + chart L v e B,⟨ρ,v,e,whole,fun _ _ _ => rfl⟩,?_⟩
  intro B hB
  have mem (i) (hi : i ∈ B) : i < m := mem_range.mp (hB hi)
  have im : B.image ρ = B.image σ := image_congr fun i hi => low i (mem i hi)
  have ch (c) : chart L v c B = chart (fun i j => decide (σ i < σ j)) u c B :=
    chart_congr (fun i hi j hj => by simp only [L,low i (mem i hi),low j (mem j hj)])
      fun i hi => ite_eq_left (mem i hi)
  have out : m ∉ B := fun h => lt_irrefl _ (mem m h)
  have vm : v m = t := ite_eq_right (lt_irrefl m)
  have flat : ∑ j ∈ B, pairBit L m j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj := mem j hj
    have := into j hj
    have g : L m j = false := by simp only [L,top,low j hj]; simp; omega
    simp [pairBit,invBit,g,not_lt_of_ge hj.le]
  refine ⟨by beta_reduce; rw [im,ch],?_⟩
  beta_reduce
  rw [image_insert,top,im,chart_insert out,vm,flat,add_zero,ch,chart_const,contractLast]

/-- Realize a class of contractions exactly, with one chosen basis positive. -/
theorem lift_con {m q : ℕ} {χ θ : Finset ℕ → ZMod 2}
    (h : Sim (range m) (range m) q (contractLast m χ) θ) {D : Finset ℕ} (hD : D ⊆ range m) :
    ∃ η, Sim (range (m+1)) (range (m+1)) (q+1) χ η ∧ η D = 0 ∧
      ∀ B ⊆ range m, B.card = q → η (insert m B) = θ B := by
  obtain ⟨σ,u,c,hb,eq⟩ := h
  let e := χ (D.image σ) + chart (fun i j => decide (σ i < σ j)) u 0 D
  obtain ⟨η,s,h⟩ := lift (r := q+1) χ u hb e (e+c)
  refine ⟨η,s,?_,fun B hB sz => ?_⟩
  · rw [(h D hD).1,← zero_add e,chart_const]
    change _ + (_ + (_ + _)) = _
    rw [← add_assoc]; exact two_zero _
  rw [(h B hB).2,← add_assoc,two_zero,zero_add,eq B hB sz]

/-- Realize a class of deletions exactly, with one chosen basis positive. -/
theorem lift_del {m r : ℕ} {χ θ : Finset ℕ → ZMod 2}
    (h : Sim (range m) (range m) r χ θ) {D : Finset ℕ} (hD : D ⊆ range m) :
    ∃ η, Sim (range (m+1)) (range (m+1)) r χ η ∧ η (insert m D) = 0 ∧
      (∀ B ⊆ range m, B.card = r → η B = θ B) ∧
      ∀ q, Sim (range m) (range m) q (contractLast m χ) (contractLast m η) := by
  obtain ⟨σ,u,c,hb,eq⟩ := h
  obtain ⟨η,s,h⟩ := lift (r := r) χ u hb c
    (contractLast m χ (D.image σ) + chart (fun i j => decide (σ i < σ j)) u c D)
  refine ⟨η,s,?_,fun B hB sz => ?_,fun q => ⟨σ,u,_,hb,fun B hB _ => (h B hB).2⟩⟩
  · rw [(h D hD).2,chart_const,← add_assoc]
    rw [add_comm (_ + _) (_ + _),add_assoc]
    generalize contractLast m χ (D.image σ) = x
    generalize chart _ u c D = y
    revert x y; decide
  rw [(h B hB).1,eq B hB sz]

/-- Move an element with a noncyclic contraction to the last place. -/
theorem exchange_last {s m : ℕ} {χ : Finset ℕ → ZMod 2} (hs : 1 ≤ s) (hm : s ≤ m)
    (z : ℕ) (hz : z ∈ range m)
    (con : Noncyclic ((range m).erase z) (m-s) (complement (range m) χ)) :
    ∃ η, Sim (range m) (range m) s χ η ∧
      Noncyclic (range (m-1)) (s-1) (contractLast (m-1) η) := by
  let σ := Equiv.swap z (m-1)
  let L := fun i j => decide (σ i < σ j)
  let η := fun B : Finset ℕ => χ (B.image σ) + chart L (fun _ => 0) 0 B
  have hz' := mem_range.mp hz
  have last : σ (m-1) = z := Equiv.swap_apply_right ..
  have maps (i : ℕ) (hi : i < m) : σ i < m := by
    simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega
  have invol (i : ℕ) : σ (σ i) = i := Equiv.swap_apply_self ..
  have whole : Set.BijOn σ ↑(range m) ↑(range m) := by
    refine ⟨fun i hi => ?_,σ.injective.injOn,fun i hi => ⟨σ i,?_,invol i⟩⟩ <;>
      simpa using maps i (by simpa using hi)
  have part : Set.BijOn σ ↑(range (m-1)) ↑((range m).erase z) := by
    refine ⟨fun i hi => ?_,σ.injective.injOn,fun i hi => ⟨σ i,?_,invol i⟩⟩
    · have hi : i < m-1 := by simpa using hi
      have ne : σ i ≠ z := fun e => by
        have := σ.injective (e.trans last.symm); omega
      simpa [ne] using maps i (by omega)
    have hi : i ≠ z ∧ i < m := by simpa [and_comm] using hi
    have ne : σ i ≠ m-1 := fun e => hi.1 (by rw [← invol i,e,last])
    have := maps i hi.2
    simp; omega
  have simc : Sim ((range m).erase z) (range (m-1)) (s-1) (fun C => χ (insert z C))
      (contractLast (m-1) η) := by
    refine ⟨σ,fun i => 0 + pairBit L (m-1) i,0,part,?_⟩
    intro B hB _
    have out : m-1 ∉ B := fun h => by simpa using hB h
    simp only [contractLast,η]
    rw [image_insert,last,chart_insert out,chart_add]
    ring
  refine ⟨η,⟨σ,_,0,whole,fun _ _ _ => rfl⟩,simc.nc ?_⟩
  have h := dual_nc _ _ _ con
  rw [card_erase_of_mem hz,card_range,show m-1-(m-s) = s-1 by omega] at h
  refine nc_congr (fun B hB _ => ?_) h
  simp only [complement]
  congr 1
  ext i
  have : i ∈ B → i ≠ z ∧ i ∈ range m := fun h => mem_erase.mp (hB h)
  simp only [mem_sdiff,mem_erase,mem_insert]
  grind

/-- A noncyclic table of corank three and rank at least four has a noncyclic
contraction, which can be taken by the last element. -/
theorem con_last {r : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 4 ≤ r)
    (nc : Noncyclic (range (r+3)) r χ) :
    ∃ η, Sim (range (r+3)) (range (r+3)) r χ η ∧
      Noncyclic (range (r+2)) (r-1) (contractLast (r+2) η) := by
  have nd := dual_nc _ _ _ nc
  rw [card_range,Nat.add_sub_cancel_left] at nd
  obtain ⟨z,hz,con⟩ : ∃ z ∈ range (r+3),
      Noncyclic ((range (r+3)).erase z) 3 (complement (range (r+3)) χ) := by
    by_contra! bad
    have m (i : ℕ) (hi : i < 3) : i ∈ range (r+3) \ ({3,4,5,6} : Finset ℕ) := by
      simp only [mem_sdiff,mem_range,mem_insert,mem_singleton]; omega
    obtain ⟨L,u,c,f,e⟩ := glue (range (r+3)) {3,4,5,6} 3 0 1 2 (complement (range (r+3)) χ)
      (by decide) (by rw [card_range]; omega) (by decide)
      (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide))
      (by decide) (by decide) (by decide) fun i hi => by
        have hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simpa using hi
        have b := bad i (mem_range.mpr (by omega))
        unfold Noncyclic at b
        push Not at b
        obtain ⟨p,q,s,_,_,_,_,_,_,g⟩ := b
        have k (j : ℕ) (hj : j < 3) : j ∈ (range (r+3)).erase i :=
          mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
        exact reanchor _ _ _ _ _ _ _ _ _ g (k 0 (by decide)) (k 1 (by decide))
          (k 2 (by decide)) (by decide) (by decide) (by decide)
    refine nd 0 1 2 (mem_sdiff.mp (m 0 (by decide))).1 (mem_sdiff.mp (m 1 (by decide))).1
      (mem_sdiff.mp (m 2 (by decide))).1 (by decide) (by decide) (by decide)
      ⟨L,u,c,f,fun B hB sz => e B hB sz fun h => ?_⟩
    have := card_le_card h
    rw [sz] at this
    exact absurd this (by decide)
  exact exchange_last (by omega) (by omega) z hz (by rwa [Nat.add_sub_cancel_left])

end RoudneffConjectureDim
