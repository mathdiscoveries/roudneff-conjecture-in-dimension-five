/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Certificates
public import RoudneffConjectureDim.Lift
public import RoudneffConjectureDim.Uniform

/-! # Noncyclic tables of corank three

The checked searches classify the noncyclic uniform tables of ranks three, four
and five on six, seven and eight elements. They bound the complete cells of the
noncyclic uniform tables of rank five on eight elements and of rank six on nine
elements, and of one family of rank six on ten elements. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

variable {χ : Finset ℕ → ZMod 2}

lemma tab_zero : tab 0 = fun _ => 0 := by
  funext B
  simp [tab,bit]

lemma not_alternating {r n : ℕ} (hn : 3 ≤ n) (nc : Noncyclic (range n) r χ) :
    ¬ Sim (range n) (range n) r χ (tab 0) := by
  rw [tab_zero]
  exact fun h => (noncyclic_iff hn).mp nc h.symm

lemma Goal.pull {r n K : ℕ} {R : List ℕ} {η : Finset ℕ → ZMod 2}
    (s : Sim (range n) (range n) r χ η) (g : Goal r n K R η) : Goal r n K R χ := by
  rcases g with g | ⟨V,hV,g⟩
  · exact Or.inl (by rwa [s.number])
  · exact Or.inr ⟨V,hV,s.trans g⟩

lemma Goal.listed {r n K : ℕ} {R : List ℕ} (hn : 3 ≤ n) (nc : Noncyclic (range n) r χ)
    (g : Goal r n K (0 :: R) χ) :
    number r n χ < K ∨ ∃ V ∈ R, Sim (range n) (range n) r χ (tab V) := by
  refine g.imp_right ?_
  rintro ⟨V,hV,s⟩
  rcases List.mem_cons.mp hV with rfl | hV
  · exact absurd s (not_alternating hn nc)
  · exact ⟨V,hV,s⟩

/-- Run the search over all extensions of a class of contractions. -/
theorem con_step {q h K T z V : ℕ} {R : List ℕ} (hn : h+2 ≤ 10) (hq : q+1 ≤ h+1)
    (ok : ∃ s, conOk q h K T R z V s = true) (gp : UniformGP (range (h+2)) (q+1) χ)
    (con : Sim (range (h+1)) (range (h+1)) q (contractLast (h+1) χ) (tab V))
    (hz : ∀ m, z.testBit m = true → m = code (range (q+1))) :
    Goal (q+1) (h+2) K R χ := by
  obtain ⟨s,ok⟩ := ok
  have sub : range (q+1) ⊆ range (h+1) := range_subset_range.mpr hq
  obtain ⟨η,sim,zero,ext⟩ := lift_con con sub
  refine Goal.pull sim (con_sound hn ok (sim.gp gp) ext fun m g => ?_)
  rw [hz m g,dec_code (sub.trans (range_subset_range.mpr (by omega)))]
  refine ⟨?_,zero⟩
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_code,decide_eq_false_iff_not]
  exact fun h => by have := mem_range.mp (sub h); omega

lemma con_count {q h K T z V : ℕ} {R : List ℕ} (ok : ∃ s, conOk q h K T R z V s = true) :
    count q (h+1) V ≤ T := by
  obtain ⟨s,ok⟩ := ok
  simp only [conOk,force_eq,both_iff] at ok
  exact ble_iff.mp ok.1

lemma Sim.count_le {r n V : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 10)
    (s : Sim (range n) (range n) r χ (tab V)) :
    RoudneffConjectureDim.number r n χ ≤ count r n V :=
  s.number.trans_le (count_sound h1 hn)

lemma pow_bit {k m : ℕ} (h : (Nat.pow 2 k).testBit m = true) : m = k := by
  have h : (2^k).testBit m = true := h
  rw [testBit_pow,decide_eq_true_eq] at h
  exact h.symm

/-- Every noncyclic uniform table of rank three on six elements is equivalent to one
listed in `three`. -/
theorem class_three (gp : UniformGP (range 6) 3 χ) (nc : Noncyclic (range 6) 3 χ) :
    ∃ V ∈ three, Sim (range 6) (range 6) 3 χ (tab V) := by
  have g := (last_gp 2 5 χ gp).2
  obtain ⟨a,b,d,f⟩ := rank_two le_rfl g
  have mem (i : ℕ) (hi : i < 3) : i ∈ range 5 := mem_range.mpr (by omega)
  have con : Sim (range 5) (range 5) 2 (contractLast 5 χ) (tab 0) := by
    by_contra h
    rw [tab_zero] at h
    refine (noncyclic_iff (by decide)).mpr (fun k => h k.symm) 0 1 2
      (mem 0 (by decide)) (mem 1 (by decide)) (mem 2 (by decide))
      (by decide) (by decide) (by decide) (reanchor _ _ _ _ _ _ _ _ _ f
        (mem 0 (by decide)) (mem 1 (by decide)) (mem 2 (by decide))
        (by decide) (by decide) (by decide))
  have goal := con_step (by decide) (by decide) run_three gp con (by simp)
  exact (goal.listed (by decide) nc).resolve_left (by omega)

/-- Every noncyclic uniform table of rank four on seven elements is equivalent to one
listed in `four`. -/
theorem class_four (gp : UniformGP (range 7) 4 χ) (nc : Noncyclic (range 7) 4 χ) :
    ∃ V ∈ four, Sim (range 7) (range 7) 4 χ (tab V) := by
  obtain ⟨η,sim,con⟩ := con_last (r := 4) le_rfl nc
  have g := sim.gp gp
  obtain ⟨V,hV,s⟩ := class_three (last_gp 3 6 η g).2 con
  have goal := con_step (by decide) (by decide) (run_four V hV) g s fun m h => by
    rw [pow_bit h]; decide
  exact ((goal.pull sim).listed (by decide) nc).resolve_left (by omega)

/-- Every noncyclic uniform table of rank five on eight elements is equivalent to one
listed in `five`. -/
theorem class_five (gp : UniformGP (range 8) 5 χ) (nc : Noncyclic (range 8) 5 χ) :
    ∃ V ∈ five, Sim (range 8) (range 8) 5 χ (tab V) := by
  obtain ⟨η,sim,con⟩ := con_last (r := 5) (by decide) nc
  have g := sim.gp gp
  obtain ⟨V,hV,s⟩ := class_four (last_gp 4 7 η g).2 con
  have goal := con_step (by decide) (by decide) (run_five V hV) g s fun m h => by
    rw [pow_bit h]; decide
  exact ((goal.pull sim).listed (by decide) nc).resolve_left (by omega)

/-- Noncyclic uniform tables of rank six on nine elements have fewer than 98 complete
cells or are equivalent to a table listed in `six`. -/
theorem class_six (gp : UniformGP (range 9) 6 χ) (nc : Noncyclic (range 9) 6 χ) :
    number 6 9 χ < 98 ∨ ∃ V ∈ six, Sim (range 9) (range 9) 6 χ (tab V) := by
  obtain ⟨η,sim,con⟩ := con_last (r := 6) (by decide) nc
  have g := sim.gp gp
  obtain ⟨V,hV,s⟩ := class_five (last_gp 5 8 η g).2 con
  have goal := con_step (by decide) (by decide) (run_six V hV) g s fun m h => by
    rw [pow_bit h]; decide
  exact (goal.pull sim).listed (by decide) nc

theorem five_eight (gp : UniformGP (range 8) 5 χ) (nc : Noncyclic (range 8) 5 χ) :
    number 5 8 χ ≤ 28 := by
  obtain ⟨V,hV,s⟩ := class_five gp nc
  exact (s.count_le (by decide) (by decide)).trans (con_count (run_six V hV))

lemma count_six : ∀ V ∈ six, count 6 9 V ≤ 98 := by
  have h : six.all (fun V => Nat.ble (count 6 9 V) 98) = true := by decide +kernel
  intro V hV
  exact ble_iff.mp (List.all_eq_true.mp h V hV)

theorem six_nine (gp : UniformGP (range 9) 6 χ) (nc : Noncyclic (range 9) 6 χ) :
    number 6 9 χ ≤ 98 := by
  rcases class_six gp nc with h | ⟨V,hV,s⟩
  · exact h.le
  · exact (s.count_le (by decide) (by decide)).trans (count_six V hV)

/-- A uniform table of rank six on ten elements has fewer than 132 complete cells if its
last deletion is equivalent to one listed in `six` and its last contraction has at
most 34. -/
theorem six_ten_last (gp : UniformGP (range 10) 6 χ)
    (con : number 5 9 (contractLast 9 χ) ≤ 34)
    (del : ∃ V ∈ six, Sim (range 9) (range 9) 6 χ (tab V)) : number 6 10 χ < 132 := by
  obtain ⟨V,hV,s⟩ := del
  obtain ⟨u,ok⟩ := run_last V hV
  have sub : range 5 ⊆ range 9 := range_subset_range.mpr (by decide)
  obtain ⟨η,sim,zero,ext,sc⟩ := lift_del s sub
  rw [sim.number]
  refine del_sound (q := 5) (h := 8) (by decide) ok (sim.gp gp) ((sc 5).number ▸ con) ext ?_
  intro m g
  have top : insert 9 (range 5) ⊆ range 10 := by decide
  have e : 543 = code (insert 9 (range 5)) := by decide
  rw [pow_bit g,e,dec_code top]
  exact zero

end RoudneffConjectureDim
