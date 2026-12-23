/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Dichotomy
public import Mathlib.Data.Finset.Range

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Sign table with just the initial r-basis negative. Only values on
r-sets enter the chirotope tests. -/
def singleFlip (r : ℕ) (B : Finset ℕ) : ZMod 2 :=
  if B ⊆ range r then 1 else 0

def edge (r : ℕ) (active : Bool) (i j : ℕ) : ZMod 2 :=
  (if active ∧ i < r ∧ j < r then 1 else 0) - if j < i then 1 else 0

/-- On contracting the common basis, the exceptional sign is sorting
in the order with the initial block reversed when the basis lies in it. -/
def key (r : ℕ) (active : Bool) (i : ℕ) : ℤ :=
  if active ∧ i < r then -(i:ℤ) else i

lemma edge_eq (r : ℕ) (active : Bool) (i j : ℕ) (ne : i ≠ j) :
    edge r active i j = if key r active j < key r active i then 1 else 0 := by
  cases active <;> simp only [edge,key,Bool.false_eq_true,false_and,ite_false,true_and]
    <;> split_ifs <;> first | decide | omega

lemma key_inj (r : ℕ) (active : Bool) (i j : ℕ) (ne : i ≠ j) :
    key r active i ≠ key r active j := by
  unfold key
  split_ifs <;> omega

set_option maxHeartbeats 600000 in
lemma bit_test (r i j k l : ℕ) (active : Bool)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    let p := edge r active
    ¬ (p i j + p k l = p i k + p j l + 1 ∧ p i j + p k l = p i l + p j k) := by
  dsimp only
  rw [edge_eq r active i j ij,edge_eq r active k l kl,edge_eq r active i k ik,
    edge_eq r active j l jl,edge_eq r active i l il,edge_eq r active j k jk]
  have := key_inj r active i j ij
  have := key_inj r active i k ik
  have := key_inj r active i l il
  have := key_inj r active j k jk
  have := key_inj r active j l jl
  have := key_inj r active k l kl
  split_ifs <;> first | decide | omega

lemma ordered_pair {E : Finset ℕ} {a b d i j : ℕ} {L : ℕ → ℕ → Bool} {u : ℕ → ZMod 2}
    (h : Frame E a b d L u) (hi : i ∈ E) (hj : j ∈ E) (hij : L i j) :
    pairBit L i j = if j < i then 1 else 0 := by
  have ne : j ≠ i := by rintro rfl; rw [h.1 j hj] at hij; contradiction
  simp [pairBit, invBit, h.2.1 j hj i hi ne, hij]

lemma single_gp (r n : ℕ) : UniformGP (range n) r (singleFlip r) := by
  intro a b d L u c h S _ _ i hi j hj k hk l hl ij jk kl
  obtain ⟨hi,si⟩ := mem_sdiff.mp hi
  obtain ⟨hj,sj⟩ := mem_sdiff.mp hj
  obtain ⟨hk,sk⟩ := mem_sdiff.mp hk
  obtain ⟨hl,sl⟩ := mem_sdiff.mp hl
  have neq (x y) (hx : x ∈ range n) (e : L x y) : x ≠ y := by
    rintro rfl; rw [h.1 x hx] at e; contradiction
  have ik := h.2.2.1 i hi j hj k hk ij jk
  have jl := h.2.2.1 j hj k hk l hl jk kl
  have il := h.2.2.1 i hi k hk l hl ik kl
  have nij := neq i j hi ij
  have nik := neq i k hi ik
  have nil' := neq i l hi il
  have njk := neq j k hj jk
  have njl := neq j l hj jl
  have nkl := neq k l hk kl
  let active := decide (S ⊆ range r)
  have test := bit_test r i j k l active nij nik nil' njk njl nkl
  have val (x y) (hx : x ∈ range n) (hy : y ∈ range n) (xs : x ∉ S) (ys : y ∉ S)
      (e : L x y) :
      singleFlip r (insert x (insert y S)) - chart L u c (insert x (insert y S)) =
      edge r active x y - chart L u c (insert x S) - chart L u c (insert y S) + chart L u c S := by
    rw [four_terms xs ys (neq x y hx e),ordered_pair h hx hy e]
    have single : singleFlip r (insert x (insert y S)) =
        if active ∧ x < r ∧ y < r then 1 else 0 := by
      simp [singleFlip,active,insert_subset_iff,and_comm,and_left_comm]
    rw [single,edge]; abel
  dsimp only
  rw [val i j hi hj si sj ij,val k l hk hl sk sl kl,val i k hi hk si sk ik,
    val j l hj hl sj sl jl,val i l hi hl si sl il,val j k hj hk sj sk jk]
  dsimp only at test
  grind

lemma difference (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c : ZMod 2)
    (B : Finset ℕ) (i j k l : ℕ)
    (hi : i ∉ B) (hj : j ∉ B) (hk : k ∉ B) (hl : l ∉ B)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (jl : j ≠ l) :
    chart L u c (insert i (insert j B)) + chart L u c (insert k (insert l B)) -
    chart L u c (insert i (insert k B)) - chart L u c (insert j (insert l B)) =
    pairBit L i j + pairBit L k l - pairBit L i k - pairBit L j l := by
  rw [four_terms hi hj ij,four_terms hk hl kl,four_terms hi hk ik,four_terms hj hl jl]
  abel

lemma single_nc (r n : ℕ) (hr : 3 ≤ r) (hn : r+3 ≤ n) :
    Noncyclic (range n) r (singleFlip r) := by
  rintro _ _ _ _ _ _ _ _ _ ⟨L,u,c,_,eq⟩
  let i := r-2
  let j := r-1
  let k := r
  let l := r+1
  have same (B : Finset ℕ) (sub : B ⊆ range n) (sz : B.card = r-2)
      (hi : i ∉ B) (hj : j ∉ B) (hk : k ∉ B) (hl : l ∉ B) :
      (if B ⊆ range r then 1 else 0 : ZMod 2) =
      pairBit L i j + pairBit L k l - pairBit L i k - pairBit L j l := by
    have val (x y : ℕ) (hx : x < n) (hy : y < n) (sx : x ∉ B) (sy : y ∉ B) (ne : x ≠ y) :
        chart L u c (insert x (insert y B)) =
        if x < r ∧ y < r ∧ B ⊆ range r then 1 else 0 := by
      rw [← eq _ (insert_subset (mem_range.mpr hx) (insert_subset (mem_range.mpr hy) sub))
        (by rw [card_insert_of_notMem (by simp [ne,sx]),card_insert_of_notMem sy]; omega)]
      simp [singleFlip,insert_subset_iff]
    rw [← difference L u c B i j k l hi hj hk hl (by omega) (by omega) (by omega) (by omega),
      val i j (by omega) (by omega) hi hj (by omega),
      val k l (by omega) (by omega) hk hl (by omega),
      val i k (by omega) (by omega) hi hk (by omega),
      val j l (by omega) (by omega) hj hl (by omega)]
    simp [show i < r by omega,show j < r by omega,k,l]
  have h := same (range i) (range_mono (by omega)) (card_range _)
    (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
  have h' := same (insert (r+2) (range (i-1)))
    (insert_subset (mem_range.mpr (by omega)) (range_mono (by omega)))
    (by rw [card_insert_of_notMem (by simp; omega),card_range]; omega)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  rw [ite_eq_left (range_mono (by omega : i ≤ r))] at h
  rw [ite_eq_right (by simp [insert_subset_iff])] at h'
  exact one_ne_zero (h.trans h'.symm)

lemma natural_frame (E : Finset ℕ) : Frame E 0 1 2 (fun i j => decide (i < j)) (fun _ => 0) := by
  refine ⟨by simp,?_,?_,?_,by decide,rfl⟩
  · intro i _ j _ ne
    by_cases h : i < j
    · simp [h,show ¬ j < i by omega]
    simp [h,show j < i by omega]
  · simp only [decide_eq_true_eq]; intros; omega
  simp only [decide_eq_true_eq]; intros; omega

lemma natural_zero (B : Finset ℕ) :
    chart (fun i j => decide (i < j)) (fun _ => 0) 0 B = 0 := by
  simp [chart,show ∀ i j : ℕ, ¬ (i < j ∧ j < i) by intros; omega]

theorem single_example (r n : ℕ) (hr : 3 ≤ r) (hn : r+3 ≤ n) :
    UniformGP (range n) r (singleFlip r) ∧ Noncyclic (range n) r (singleFlip r) ∧
    IntervalError (range n) r (singleFlip r) := by
  refine ⟨single_gp _ _,single_nc r n hr hn,0,1,2,_,_,0,range r,natural_frame _,
    range_mono (by omega),card_range _,by simp [natural_zero,singleFlip],?_,?_⟩
  · intro W _ sz ne
    have ns : ¬ W ⊆ range r :=
      fun h => ne (eq_of_subset_of_card_le h (by rw [card_range,sz]))
    simp [natural_zero,singleFlip,ns]
  simp only [decide_eq_true_eq,mem_range]
  intros; omega

end RoudneffConjectureDim
