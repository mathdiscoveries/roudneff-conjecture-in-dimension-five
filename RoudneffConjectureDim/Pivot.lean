/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Topes
public import RoudneffConjectureDim.Normalize
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

def letter (x : Finset ℕ) (i : ℕ) : ZMod 2 := if runIndex x i % 2 = 0 then 0 else 1

lemma letter_step (x : Finset ℕ) (i : ℕ) :
    letter x (i+1) = letter x i + if i ∈ x then 1 else 0 := by
  unfold letter
  rw [run_step]
  split_ifs <;> first | decide | omega

lemma letter_flip (x : Finset ℕ) (n j i : ℕ) (hi : i < n) :
    letter (x ∆ mask n j) i = letter x i + (if i = j then 1 else 0) + (if j = 0 then 1 else 0) := by
  induction i with
  | zero =>
    have e (w : Finset ℕ) : letter w 0 = 0 := by simp [letter,runIndex]
    rw [e,e]
    by_cases h : j = 0
    · subst j; decide
    simp [h,Ne.symm h]
  | succ i ih =>
    rw [letter_step,letter_step,ih (by omega)]
    simp only [mask,mem_symmDiff,mem_filter,mem_range,show i < n-1 by omega,true_and]
    by_cases a : i = j <;> by_cases b : i+1 = j <;> by_cases c : i ∈ x <;>
      simp [a,b,c,add_comm,add_left_comm] <;>
      first | omega | grind

lemma polarity_ne (r : ℕ) (χ : Finset ℕ → ZMod 2) (x : Finset ℕ) (f : ℕ → ℕ) (i j : ℕ) :
    polarity r χ x f i ≠ polarity r χ x f j ↔
    letter x (f i) + χ (((range (r+1)).erase i).image f) ≠
    letter x (f j) + χ (((range (r+1)).erase j).image f) := by
  have test : ∀ (a b : ZMod 2) (p q : Fin 2),
    ((if a = 0 then p.val else 1-p.val) ≠ (if b = 0 then q.val else 1-q.val) ↔
      (if p.val = 0 then 0 else 1) + a ≠ (if q.val = 0 then 0 else 1) + b) := by decide
  exact test _ _ ⟨runIndex x (f i) % 2,by omega⟩ ⟨runIndex x (f j) % 2,by omega⟩

def avoids (a b c d : ZMod 2) : Prop := ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ d)

lemma four_ok {χ : Finset ℕ → ZMod 2} {n i j k : ℕ} (hi : 0 < i) (ij : i < j)
    (jk : j < k) (hk : k < n) {x : Finset ℕ} (hx : x ∈ topes 3 n χ) :
    avoids (letter x 0 + χ {i,j,k}) (letter x i + χ {0,j,k})
      (letter x j + χ {0,i,k}) (letter x k + χ {0,i,j}) := by
  classical
  let f := fun t : ℕ => if t = 0 then 0 else if t = 1 then i else if t = 2 then j else k
  have a : (range 4).erase 0 = {1,2,3} := by decide
  have b : (range 4).erase 1 = {0,2,3} := by decide
  have c : (range 4).erase 2 = {0,1,3} := by decide
  have d : (range 4).erase 3 = {0,1,2} := by decide
  rintro ⟨e,g,h⟩
  apply (mem_filter.mp hx).2
  refine ⟨f,?_,?_,?_⟩
  · intro t _; unfold f; split_ifs <;> omega
  · intro t ht; interval_cases t <;> simp [f] <;> omega
  intro t ht
  rw [polarity_ne]
  interval_cases t <;> norm_num [a,b,c,d,f] <;> assumption

def invAt (χ : Finset ℕ → ZMod 2) (x : Finset ℕ) (i j : ℕ) : ZMod 2 :=
  χ {0,i,j} + letter x i + letter x j

lemma pivot_test {χ : Finset ℕ → ZMod 2} {n i j k : ℕ} (hi : 0 < i) (ij : i < j)
    (jk : j < k) (hk : k < n) {x : Finset ℕ} (hx : x ∈ cells n (topes 3 n χ)) :
    χ {i,j,k} = letter x i + letter x j + letter x k +
      invAt χ x i j + invAt χ x i k + invAt χ x j k ∧
    ¬ (invAt χ x i j ≠ invAt χ x i k ∧ invAt χ x i k ≠ invAt χ x j k) := by
  have test : ∀ a b c d : ZMod 2, avoids a b c d → avoids (a+1) b c d →
      avoids a (b+1) c d → avoids a b (c+1) d → avoids a b c (d+1) →
      a = b + c + d ∧ ¬ (d ≠ c ∧ c ≠ b) := by
    have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    intro a b c d
    unfold avoids
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
      rcases bit c with rfl|rfl <;> rcases bit d with rfl|rfl <;> decide
  have ok (t : ℕ) (ht : t < n) := four_ok hi ij jk hk (mem_cells.mp hx (neighbor x ht))
  have a := ok 0 (by omega)
  have b := ok i (by omega)
  have c := ok j (by omega)
  have d := ok k hk
  have first : letter x 0 = 0 := by simp [letter,runIndex]
  simp only [letter_flip x n _ 0 (by omega),letter_flip x n _ i (by omega),
    letter_flip x n _ j (by omega),letter_flip x n _ k hk,first] at a b c d
  have base := four_ok hi ij jk hk (mem_cells.mp hx (center ..))
  rw [first,zero_add] at base
  have nz : i ≠ 0 := by omega
  have nz' : j ≠ 0 := by omega
  have nz'' : k ≠ 0 := by omega
  simp only [nz,nz',nz'',Ne.symm nz,Ne.symm nz',Ne.symm nz'',ij.ne,jk.ne,
    ij.ne',jk.ne',(ij.trans jk).ne,(ij.trans jk).ne',ite_false,ite_true,add_zero,zero_add,
    show (1 : ZMod 2)+1=0 by decide] at a b c d
  have key := test _ _ _ _ base
  unfold invAt
  unfold avoids at a b c d key
  have h : ∀ z : ZMod 2, z+z = 0 := by decide
  have h₁ := h (letter x i)
  have h₂ := h (letter x j)
  have h₃ := h (letter x k)
  have h₄ := h 1
  have k1 : χ {i,j,k} = letter x i + χ {0,j,k} + (letter x j + χ {0,i,k}) +
      (letter x k + χ {0,i,j}) ∧
      ¬ (letter x k + χ {0,i,j} ≠ letter x j + χ {0,i,k} ∧
        letter x j + χ {0,i,k} ≠ letter x i + χ {0,j,k}) := by
    apply key <;> grind
  clear key a b c d ok base
  grind

def before (χ : Finset ℕ → ZMod 2) (x : Finset ℕ) (i j : ℕ) : Bool :=
  decide (i = 0 ∨ invAt χ x i j = 0)

def pivotOrder (χ : Finset ℕ → ZMod 2) (x : Finset ℕ) (i j : ℕ) : Bool :=
  if i < j then before χ x i j else if j < i then !before χ x j i else false

lemma ordered_triple (B : Finset ℕ) (sz : B.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ B = {i,j,k} := by
  obtain ⟨i,j,k,a,b,c,rfl⟩ := card_eq_three.mp sz
  rcases lt_or_gt_of_ne a with a|a <;> rcases lt_or_gt_of_ne b with b|b <;>
    rcases lt_or_gt_of_ne c with c|c
  · exact ⟨i,j,k,a,c,rfl⟩
  · exact ⟨i,k,j,b,c,by ext; simp; tauto⟩
  · omega
  · exact ⟨k,i,j,b,a,by ext; simp; tauto⟩
  · exact ⟨j,i,k,a,b,by ext; simp; tauto⟩
  · omega
  · exact ⟨j,k,i,c,b,by ext; simp; tauto⟩
  exact ⟨k,j,i,c,a,by ext; simp; tauto⟩

lemma trans_sorted {χ : Finset ℕ → ZMod 2} {n : ℕ} {x : Finset ℕ}
    (hx : x ∈ cells n (topes 3 n χ)) (i j k : ℕ) (ij : i < j) (jk : j < k) (hk : k < n) :
    let L := pivotOrder χ x
    L i j = L j k → L i k = L i j := by
  dsimp only
  simp only [pivotOrder,ij,jk,ij.trans jk,ite_true,before]
  by_cases e : i = 0
  · simp [e]
  have h := (pivot_test (by omega : 0 < i) ij jk hk hx).2
  have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have := bit (invAt χ x i j)
  have := bit (invAt χ x i k)
  have := bit (invAt χ x j k)
  grind

lemma pivot_frame {χ : Finset ℕ → ZMod 2} {n : ℕ} {x : Finset ℕ}
    (hx : x ∈ cells n (topes 3 n χ)) :
    Frame (range n) 0 0 1 (pivotOrder χ x) (letter x) := by
  let L := pivotOrder χ x
  have anti (i j : ℕ) (ne : i ≠ j) : L i j = !L j i := by
    rcases lt_or_gt_of_ne ne with g|g <;> simp [L,pivotOrder,g,not_lt_of_ge g.le]
  refine ⟨by simp [pivotOrder],fun i _ j _ => anti i j,?_,?_,by simp [pivotOrder,before],
    by simp [letter,runIndex]⟩
  · intro i hi j hj k hk
    change L i j → L j k → L i k
    have sorted (a b c : ℕ) (ab : a < b) (bc : b < c) (hc : c ∈ range n) :
        L a b = L b c → L a c = L a b := trans_sorted hx a b c ab bc (mem_range.mp hc)
    have refl (a : ℕ) : L a a = false := by simp [L,pivotOrder]
    by_cases a : i = j
    · subst i; simp [refl]
    by_cases b : j = k
    · subst j; simp [refl]
    by_cases c : i = k
    · subst i; rw [anti k j a]; grind
    have := anti i j a
    have := anti j k b
    have := anti i k c
    rcases lt_or_gt_of_ne a with a|a <;> rcases lt_or_gt_of_ne b with b|b <;>
      rcases lt_or_gt_of_ne c with c|c <;>
      first | omega | have := sorted i j k a b hk; grind
            | have := sorted i k j c b hj; grind
            | have := sorted k i j c a hj; grind
            | have := sorted j i k a c hk; grind
            | have := sorted j k i b c hi; grind
            | have := sorted k j i b a hi; grind
  intro i _ ne
  simp [pivotOrder,before,show 0 < i by omega]

lemma inv_of_lt (χ : Finset ℕ → ZMod 2) (x : Finset ℕ) {i j : ℕ} (lt : i < j) :
    pairBit (pivotOrder χ x) i j = if i = 0 then 0 else invAt χ x i j := by
  have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases bit (invAt χ x i j) with e|e <;>
    by_cases h : i = 0 <;> simp [pairBit,invBit,pivotOrder,before,lt,not_lt_of_ge lt.le,e,h]

lemma pivot_fits {χ : Finset ℕ → ZMod 2} {n : ℕ} {x : Finset ℕ}
    (hx : x ∈ cells n (topes 3 n χ)) : Fits (range n) 3 0 0 1 χ := by
  refine ⟨_,_,0,pivot_frame hx,?_⟩
  intro B hs sz
  obtain ⟨i,j,k,ij,jk,rfl⟩ := ordered_triple B sz
  have ik := ij.trans jk
  have hk := mem_range.mp (hs (by simp : k ∈ ({i,j,k} : Finset ℕ)))
  rw [chart_insert (by simp [ij.ne,ik.ne] : i ∉ ({j,k} : Finset ℕ)),
      chart_insert (by simp [jk.ne] : j ∉ ({k} : Finset ℕ))]
  have small : chart (pivotOrder χ x) (letter x) 0 {k} = letter x k := by simp only [chart,sum_singleton,lt_self_iff_false,false_and,ite_false,add_zero,zero_add]
  rw [small,sum_insert (by simp [jk.ne] : j ∉ ({k} : Finset ℕ)),sum_singleton,sum_singleton,
    inv_of_lt _ _ jk,inv_of_lt _ _ ij,inv_of_lt _ _ ik,ite_eq_right (by omega : j ≠ 0)]
  by_cases h : i = 0
  · subst i
    have two : ∀ z : ZMod 2, z+z = 0 := by decide
    have := two (letter x j)
    have := two (letter x k)
    have first : letter x 0 = 0 := by simp [letter,runIndex]
    rw [invAt]
    grind
  rw [ite_eq_right h,ite_eq_right h,(pivot_test (by omega : 0 < i) ij jk hk hx).1]
  abel

theorem no_rank_three (n : ℕ) (χ : Finset ℕ → ZMod 2) (hn : 3 ≤ n)
    (nc : Noncyclic (range n) 3 χ) : cells n (topes 3 n χ) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have ha : 0 ∈ range n := mem_range.mpr (by omega)
  have hb : 1 ∈ range n := mem_range.mpr (by omega)
  have hd : 2 ∈ range n := mem_range.mpr (by omega)
  exact nc 0 1 2 ha hb hd (by decide) (by decide) (by decide)
    (reanchor _ _ _ _ _ _ _ _ _ (pivot_fits hx) ha hb hd (by decide) (by decide) (by decide))

end RoudneffConjectureDim
