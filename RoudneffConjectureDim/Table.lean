/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Oriented
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

open Classical in
/-- The signs of the increasing bases, written on sets of natural numbers. -/
noncomputable def table {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (B : Finset ℕ) : ZMod 2 :=
  if ∃ x : Fin r → Fin n, StrictMono x ∧ (univ.image fun i => (x i : ℕ)) = B ∧ χ x = -1
    then 1 else 0

open Classical in
/-- Projective topes written as sets of change gaps. -/
noncomputable def projTopes {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Finset (Finset ℕ) :=
  (range (n-1)).powerset.filter fun x =>
    Tope χ fun e => if letter x e = 0 then 1 else -1

/-- The sign bit of a nonzero sign. -/
def signBit (s : SignType) : ZMod 2 := if s = -1 then 1 else 0

/-- The sign with a given bit. -/
def unbit (a : ZMod 2) : SignType := if a = 0 then 1 else -1

lemma bit_mul : ∀ {s t : SignType}, s ≠ 0 → t ≠ 0 → signBit (s*t) = signBit s + signBit t := by decide
lemma bit_neg : ∀ {s : SignType}, s ≠ 0 → signBit (-s) = signBit s + 1 := by decide
lemma sign_neg_ne : ∀ {s : SignType}, -s ≠ 0 ↔ s ≠ 0 := by decide
lemma bit_unbit : ∀ a, signBit (unbit a) = a := by decide
lemma unbit_ne : ∀ a, unbit a ≠ 0 := by decide
lemma bit_inj : ∀ {s t : SignType}, s ≠ 0 → t ≠ 0 → (signBit s = signBit t ↔ s = t) := by decide

lemma bit_prod {ι : Type*} (s : Finset ι) (f : ι → SignType) (h : ∀ i, f i ≠ 0) :
    signBit (∏ i ∈ s, f i) = ∑ i ∈ s, signBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; decide
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,bit_mul (h i) (prod_ne_zero_iff.mpr fun j _ => h j),ih]

/-- The support of a tuple, as natural numbers. -/
def vals {r n : ℕ} (x : Fin r → Fin n) : Finset ℕ := univ.image fun i => (x i : ℕ)

/-- The number of inversions of a tuple, modulo two. -/
def turns {r n : ℕ} (x : Fin r → Fin n) : ZMod 2 :=
  ∑ i, ∑ j, if i < j ∧ x j < x i then 1 else 0

lemma turns_comp {r n : ℕ} {y : Fin r → Fin n} (h : StrictMono y) (π : Fin r → Fin r) :
    turns (y ∘ π) = turns π := by
  simp only [turns,Function.comp,h.lt_iff_lt]

lemma vals_card {r n : ℕ} {x : Fin r → Fin n} :
    (vals x).card = r ↔ Function.Injective x := by
  unfold vals
  conv_lhs => rhs; rw [← Fintype.card_fin r,← card_univ]
  rw [card_image_iff,coe_univ,Set.injOn_univ]
  exact Fin.val_injective.of_comp_iff x

lemma vals_sub {r n : ℕ} (x : Fin r → Fin n) : vals x ⊆ range n := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (x j).isLt

lemma vals_unique {r n : ℕ} {x y : Fin r → Fin n} (hx : StrictMono x) (hy : StrictMono y)
    (h : vals x = vals y) : x = y := by
  refine (hx.range_inj_of_wellFoundedLT hy).mp ?_
  ext e
  have := congrArg ((e : ℕ) ∈ ·) h
  simpa [vals,Fin.val_inj] using this

lemma exists_mono {r n : ℕ} {B : Finset ℕ} (hs : B ⊆ range n) (sz : B.card = r) :
    ∃ x : Fin r → Fin n, StrictMono x ∧ vals x = B := by
  refine ⟨fun i => ⟨B.orderEmbOfFin sz i,mem_range.mp (hs (orderEmbOfFin_mem ..))⟩,
    fun i j h => (B.orderEmbOfFin sz).strictMono h,?_⟩
  exact image_orderEmbOfFin_univ B sz

lemma table_mono {r n : ℕ} (χ : (Fin r → Fin n) → SignType) {x : Fin r → Fin n}
    (h : StrictMono x) : table χ (vals x) = signBit (χ x) := by
  classical
  unfold table signBit
  congr 1
  refine propext ⟨?_,fun e => ⟨x,h,rfl,e⟩⟩
  rintro ⟨y,hy,e,s⟩
  rwa [← vals_unique hy h e]

lemma perm_bit {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (alt : ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x) (x : Fin r → Fin n)
    (hx : χ x ≠ 0) (π : Equiv.Perm (Fin r)) :
    χ (x ∘ π) ≠ 0 ∧ signBit (χ (x ∘ π)) = signBit (χ x) + turns π := by
  let s : ℤˣ → ZMod 2 := fun u => if u = 1 then 0 else 1
  have mul : ∀ u v, s (u*v) = s u + s v := by
    intro u v
    rcases Int.units_eq_one_or u with rfl|rfl <;> rcases Int.units_eq_one_or v with rfl|rfl <;>
      decide
  have prod {ι : Type} [DecidableEq ι] (A : Finset ι) (f : ι → ℤˣ) :
      s (∏ i ∈ A, f i) = ∑ i ∈ A, s (f i) := by
    induction A using Finset.induction_on with
    | empty => simp [s]
    | insert i A hi ih => rw [prod_insert hi,sum_insert hi,mul,ih]
  have sgn : s π.sign = turns π := by
    rw [π.sign_eq_prod_prod_Ioi,prod]
    refine sum_congr rfl fun i _ => ?_
    rw [prod,← filter_lt_eq_Ioi,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · have ne : π i ≠ π j := π.injective.ne h.ne
      rcases lt_or_gt_of_ne ne with g|g <;> simp [h,g,not_lt_of_ge g.le,s]
    simp [h]
  rw [← sgn]
  clear sgn
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simpa [s] using hx
  | mul_swap π i j ne ih =>
    have e : x ∘ ⇑(π * Equiv.swap i j) = (x ∘ π) ∘ Equiv.swap i j := rfl
    rw [e,alt _ _ _ ne]
    refine ⟨sign_neg_ne.mpr ih.1,?_⟩
    rw [bit_neg ih.1,ih.2,Equiv.Perm.sign_mul,mul,Equiv.Perm.sign_swap ne,add_assoc]
    rfl

/-- The sign of an injective tuple is the table entry of its support,
corrected by the parity of its inversions. -/
lemma table_inj {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (alt : ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x) (hu : Uniform χ)
    {x : Fin r → Fin n} (h : Function.Injective x) :
    signBit (χ x) = table χ (vals x) + turns x := by
  let π := Tuple.sort x
  have hy : StrictMono (x ∘ π) :=
    (Tuple.monotone_sort x).strictMono_of_injective (h.comp π.injective)
  have e : x = (x ∘ π) ∘ ⇑π⁻¹ := by ext i; simp
  have v : vals x = vals (x ∘ π) := by
    ext i; simp only [vals,mem_image,mem_univ,true_and,Function.comp]
    exact (π.surjective.exists (p := fun k => (x k : ℕ) = i))
  have := (perm_bit alt _ (hu _ hy.injective) π⁻¹).2
  rw [← e] at this
  have t := turns_comp hy ⇑π⁻¹
  rw [← e] at t
  rw [this,v,table_mono χ hy,t]

/-- A tuple with a repeated entry has sign zero. -/
lemma repeat_zero {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (alt : ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x) {x : Fin r → Fin n}
    (h : ¬ Function.Injective x) : χ x = 0 := by
  obtain ⟨i,j,e,ne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
    simpa [Function.Injective] using h
  have := alt x i j ne
  have s : x ∘ Equiv.swap i j = x := by
    ext1 k; simp only [Function.comp,Equiv.swap_apply_def]
    split_ifs with a b
    · rw [a,e]
    · rw [b,e]
    rfl
  rw [s] at this
  generalize χ x = t at this
  revert t; decide

/-- Relabelling and reorientation act on the table by a chart. -/
lemma act_table {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (alt : ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x) (hu : Uniform χ)
    {σ : Equiv.Perm (Fin n)} {u : Fin n → SignType} {c : SignType}
    (u0 : ∀ e, u e ≠ 0) (c0 : c ≠ 0) {τ : ℕ → ℕ} {v : ℕ → ZMod 2}
    (hτ : ∀ e : Fin n, τ e = σ e) (hv : ∀ e : Fin n, v e = signBit (u e))
    {B : Finset ℕ} (hs : B ⊆ range n) (sz : B.card = r) :
    table (act σ u c χ) B =
      table χ (B.image τ) + chart (fun i j => decide (τ i < τ j)) v (signBit c) B := by
  obtain ⟨x,hx,rfl⟩ := exists_mono hs sz
  have inj := σ.injective.comp hx.injective
  have im : (vals x).image τ = vals (σ ∘ x) := by
    simp only [vals,image_image]
    exact image_congr fun i _ => hτ _
  have p : ∏ i, u (x i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => u0 _
  rw [table_mono _ hx,act,bit_mul (mul_ne_zero c0 p) (hu _ inj),bit_mul c0 p,
    bit_prod _ _ (fun _ => u0 _),table_inj alt hu inj,im]
  have add (f : ℕ → ZMod 2) : ∑ i ∈ vals x, f i = ∑ i, f (x i) :=
    sum_image fun i _ j _ e => hx.injective (Fin.val_injective e)
  simp only [chart,add,sum_add_distrib,hv,hτ,turns,Function.comp,decide_eq_true_eq,
    Fin.val_fin_lt,hx.lt_iff_lt]
  abel

theorem Isomorphic.symm {r n : ℕ} {χ η : (Fin r → Fin n) → SignType}
    (h : Isomorphic χ η) : Isomorphic η χ := by
  obtain ⟨σ,u,c,u0,c0,rfl⟩ := h
  refine ⟨σ⁻¹,fun e => u (σ⁻¹ e),c,fun e => u0 _,c0,?_⟩
  ext1 x
  have sq : ∀ c p t : SignType, c ≠ 0 → p ≠ 0 → t = c * p * (c * p * t) := by decide
  have e : σ ∘ (⇑σ⁻¹ ∘ x) = x := by ext i; simp
  rw [act,act,e]
  exact sq _ _ _ c0 (prod_ne_zero_iff.mpr fun i _ => u0 _)

theorem Isomorphic.uniform {r n : ℕ} {χ η : (Fin r → Fin n) → SignType}
    (h : Isomorphic χ η) (k : Uniform χ) : Uniform η := by
  obtain ⟨σ,u,c,u0,c0,rfl⟩ := h
  exact fun x hx => mul_ne_zero (mul_ne_zero c0 (prod_ne_zero_iff.mpr fun i _ => u0 _))
    (k _ (σ.injective.comp hx))

/-- The exchange relation with all signs reversed. -/
lemma exchange_neg {r n : ℕ} {χ : (Fin r → Fin n) → SignType} (h : Chirotope χ)
    (x y : Fin r → Fin n) (p : Fin r)
    (g : ∀ i, χ (Function.update x p (y i)) * χ (Function.update y i (x p)) ≤ 0) :
    χ x * χ y ≤ 0 := by
  have neg : ∀ a b : SignType, a * b ≤ 0 ↔ 0 ≤ -a * b := by decide
  by_cases e : ∃ q, q ≠ p
  · obtain ⟨q,ne⟩ := e
    rw [neg,← h.alternating x p q ne.symm]
    refine h.exchange _ _ q fun i => ?_
    have s : Function.update (x ∘ Equiv.swap p q) q (y i) =
        Function.update x p (y i) ∘ Equiv.swap p q := by
      ext1 k
      simp only [Function.update_apply,Function.comp,Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [s,h.alternating _ _ _ ne.symm,show (x ∘ Equiv.swap p q) q = x p by simp,← neg]
    exact g i
  push Not at e
  have a : Function.update x p (y p) = y := by ext1 i; rw [e i]; simp
  have b : Function.update y p (x p) = x := by ext1 i; rw [e i]; simp
  have := g p
  rwa [a,b,mul_comm] at this

theorem Isomorphic.chirotope {r n : ℕ} {χ η : (Fin r → Fin n) → SignType}
    (h : Isomorphic χ η) (k : Chirotope χ) : Chirotope η := by
  obtain ⟨σ,u,c,u0,c0,rfl⟩ := h
  have p0 (x : Fin r → Fin n) : ∏ i, u (x i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => u0 _
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := k.nonzero
    refine ⟨⇑σ⁻¹ ∘ x,mul_ne_zero (mul_ne_zero c0 (p0 _)) ?_⟩
    rwa [show σ ∘ (⇑σ⁻¹ ∘ x) = x by ext i; simp]
  · intro x i j ne
    have e : ∏ k, u ((x ∘ Equiv.swap i j) k) = ∏ k, u (x k) :=
      Equiv.prod_comp (Equiv.swap i j) fun k => u (x k)
    rw [act,e,← Function.comp_assoc,k.alternating _ _ _ ne,mul_neg]; rfl
  intro x y p g
  have pull (x y : Fin r → Fin n) : act σ u c χ x * act σ u c χ y =
      (∏ i, u (x i)) * (∏ i, u (y i)) * (χ (σ ∘ x) * χ (σ ∘ y)) := by
    have : ∀ c a b s t : SignType, c ≠ 0 → c * a * s * (c * b * t) = a * b * (s * t) := by
      decide
    exact this _ _ _ _ _ c0
  have move (i : Fin r) : (∏ j, u (Function.update x p (y i) j)) *
      (∏ j, u (Function.update y i (x p) j)) = (∏ i, u (x i)) * (∏ i, u (y i)) := by
    have up (z : Fin r → Fin n) (q : Fin r) (a : Fin n) :
        ∏ j, u (Function.update z q a j) = u a * ∏ j ∈ univ.erase q, u (z j) := by
      rw [← mul_prod_erase _ _ (mem_univ q),Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [up,up,← mul_prod_erase _ (fun i => u (x i)) (mem_univ p),
      ← mul_prod_erase _ (fun i => u (y i)) (mem_univ i)]
    simp only [mul_assoc,mul_left_comm]
  simp only [pull,move,Function.comp_update] at g ⊢
  have cases : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
  have flip : ∀ s : SignType, 0 ≤ -1 * s ↔ s ≤ 0 := by decide
  rcases cases _ (mul_ne_zero (p0 x) (p0 y)) with e|e <;> rw [e] at g ⊢
  · simp only [one_mul] at g ⊢
    exact k.exchange _ _ p g
  simp only [flip] at g ⊢
  exact exchange_neg k _ _ p g

/-- Relabelling and reorientation carry topes to topes. -/
theorem tope_act {r n : ℕ} {χ : (Fin r → Fin n) → SignType} {σ : Equiv.Perm (Fin n)}
    {u : Fin n → SignType} {c : SignType} (hu : ∀ e, u e ≠ 0) (hc : c ≠ 0)
    (T : Fin n → SignType) :
    Tope (act σ u c χ) T ↔ Tope χ (fun e => u (σ.symm e) * T (σ.symm e)) := by
  unfold Tope
  refine and_congr ?_ ?_
  · conv_rhs => rw [σ.surjective.forall]
    simp [hu]
  conv_rhs => rw [(σ.surjective.comp_left (α := Fin (r+1))).forall]
  refine forall_congr' fun f => ?_
  let K := c * ∏ j, u (f j)
  have K0 : K ≠ 0 := mul_ne_zero hc (prod_ne_zero_iff.mpr fun i _ => hu _)
  have eq (i) : circuit (act σ u c χ) f i = K * u (f i) * circuit χ (σ ∘ f) i := by
    have : ∀ s c p a t : SignType, a ≠ 0 → s * (c * p * t) = c * (a * p) * a * (s * t) := by
      decide
    simp only [K,Fin.prod_univ_succAbove _ i]
    exact this _ _ _ _ _ (hu _)
  have both (i) : T (f i) * circuit (act σ u c χ) f i =
      K * (u (σ.symm ((σ ∘ f) i)) * T (σ.symm ((σ ∘ f) i)) * circuit χ (σ ∘ f) i) := by
    have : ∀ a t K s : SignType, t * (K * a * s) = K * (a * t * s) := by decide
    rw [eq,Function.comp_apply,σ.symm_apply_apply]; exact this _ _ _ _
  have ne (i) : circuit (act σ u c χ) f i ≠ 0 ↔ circuit χ (σ ∘ f) i ≠ 0 := by
    rw [eq]; simp [K0,hu]
  simp only [both,ne]
  refine imp_congr_right fun _ => ?_
  have cases : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
  have flip : ∀ s : SignType, (-1 * s = 1 ↔ s = -1) ∧ (-1 * s = -1 ↔ s = 1) := by decide
  rcases cases K K0 with e|e <;> rw [e]
  · simp only [one_mul]
  simp only [flip]
  exact and_comm

lemma Isomorphic.cells_le {r n : ℕ} {χ η : (Fin r → Fin n) → SignType}
    (h : Isomorphic χ η) : Nat.card {T // Complete χ T} ≤ Nat.card {T // Complete η T} := by
  obtain ⟨σ,u,c,u0,c0,rfl⟩ := h
  let F : (Fin n → SignType) → Fin n → SignType := fun T e => u e * T (σ e)
  have tope (T) (h : Tope χ T) : Tope (act σ u c χ) (F T) := by
    rw [tope_act u0 c0]
    have sq : ∀ a t : SignType, a ≠ 0 → a * (a * t) = t := by decide
    simpa only [F,sq _ _ (u0 _),Equiv.apply_symm_apply] using h
  have inj : Function.Injective F := fun S T e => by
    ext1 i
    have := congrFun e (σ.symm i)
    simp only [F,Equiv.apply_symm_apply] at this
    exact mul_left_cancel₀ (u0 _) this
  refine Nat.card_le_card_of_injective
    (fun T => (⟨F T.1,tope _ T.2.1,fun e => ?_⟩ : {T // Complete (act σ u c χ) T}))
    fun S T e => Subtype.ext (inj (congrArg Subtype.val e))
  convert tope _ (T.2.2 (σ e)) using 1
  ext1 i
  by_cases h : i = e
  · subst h; simp [F]
  simp [F,h,σ.injective.ne h]

theorem Isomorphic.completeCells {r n : ℕ} {χ η : (Fin r → Fin n) → SignType}
    (h : Isomorphic χ η) : completeCells χ = completeCells η := by
  unfold RoudneffConjectureDim.completeCells
  rw [h.cells_le.antisymm h.symm.cells_le]

/-- A cyclic chirotope is uniform. -/
theorem Cyclic.uniform {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) (k : Cyclic χ) : Uniform χ := by
  obtain ⟨η,iso,pos⟩ := k
  refine iso.symm.uniform fun x hx => ?_
  let π := Tuple.sort x
  have hy : StrictMono (x ∘ π) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp π.injective)
  have := (perm_bit (iso.chirotope h).alternating _ (by rw [pos _ hy]; decide) π⁻¹).1
  rwa [show (x ∘ π) ∘ ⇑π⁻¹ = x by ext i; simp] at this

lemma act_back {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (σ : Equiv.Perm (Fin n))
    {u : Fin n → SignType} {c : SignType} (u0 : ∀ e, u e ≠ 0) (c0 : c ≠ 0) :
    act σ u c (act σ⁻¹ (fun e => u (σ⁻¹ e)) c χ) = χ := by
  ext1 x
  have sq : ∀ c p t : SignType, c ≠ 0 → p ≠ 0 → c * p * (c * p * t) = t := by decide
  have e : ⇑σ⁻¹ ∘ (σ ∘ x) = x := by ext i; simp
  have e' (i) : σ⁻¹ ((σ ∘ x) i) = x i := by simp
  simp only [act,e,e']
  exact sq _ _ _ c0 (prod_ne_zero_iff.mpr fun i _ => u0 _)

/-- Isomorphisms of uniform chirotopes are the similarities of their tables. -/
lemma sim_table {r n : ℕ} {χ : (Fin r → Fin n) → SignType} (h : Chirotope χ)
    (hu : Uniform χ) (θ : Finset ℕ → ZMod 2) :
    Sim (range n) (range n) r θ (table χ) ↔ ∃ η, Isomorphic χ η ∧
      ∀ B ⊆ range n, B.card = r → table η B = θ B := by
  constructor
  · rintro ⟨σ,u,c,bij,eq⟩
    have lt (e : Fin n) : σ e < n := mem_range.mp (bij.mapsTo (mem_range.mpr e.isLt))
    let t : Fin n → Fin n := fun e => ⟨σ e,lt e⟩
    have inj : Function.Injective t := fun a b e =>
      Fin.val_injective (bij.injOn (mem_range.mpr a.isLt) (mem_range.mpr b.isLt)
        (congrArg Fin.val e))
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj)
    let v : Fin n → SignType := fun e => unbit (u e)
    have v0 (e) : v e ≠ 0 := unbit_ne _
    have iso : Isomorphic χ (act π⁻¹ (fun e => v (π⁻¹ e)) (unbit c) χ) :=
      ⟨_,_,_,fun _ => v0 _,unbit_ne _,rfl⟩
    refine ⟨_,iso,fun A hA sz => ?_⟩
    obtain ⟨B,hB,rfl⟩ := subset_image_iff.mp
      (show A ⊆ (range n).image σ from fun a ha => by
        obtain ⟨b,hb,e⟩ := bij.surjOn (hA ha)
        exact mem_image.mpr ⟨b,hb,e⟩)
    rw [card_image_of_injOn (bij.injOn.mono (coe_subset.mpr hB))] at sz
    have key := act_table (iso.chirotope h).alternating (iso.uniform hu) v0 (unbit_ne c)
      (σ := π) (τ := σ) (v := u) (fun _ => rfl) (fun _ => (bit_unbit _).symm) hB sz
    rw [act_back χ π v0 (unbit_ne c),bit_unbit,eq B hB sz] at key
    exact (add_right_cancel key).symm
  rintro ⟨η,iso,eq⟩
  obtain ⟨σ,u,c,u0,c0,e⟩ := iso.symm
  let τ : ℕ → ℕ := fun i => if h : i < n then σ ⟨i,h⟩ else i
  have val (e : Fin n) : τ e = σ e := by simp [τ]
  have maps : Set.MapsTo τ ↑(range n) ↑(range n) := fun i hi => by
    have hi := mem_range.mp hi
    exact mem_range.mpr (by simp [τ,hi])
  have inj : Set.InjOn τ ↑(range n) := fun i hi j hj e => by
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rw [val ⟨i,hi⟩,val ⟨j,hj⟩] at e
    exact congrArg Fin.val (σ.injective (Fin.val_injective e))
  have surj : Set.SurjOn τ ↑(range n) ↑(range n) := fun i hi =>
    ⟨σ.symm ⟨i,mem_range.mp hi⟩,mem_range.mpr (Fin.isLt _),by rw [val]; simp⟩
  refine ⟨τ,fun i => if h : i < n then signBit (u ⟨i,h⟩) else 0,signBit c,⟨maps,inj,surj⟩,?_⟩
  intro B hs sz
  rw [← eq _ (image_subset_iff.mpr fun i hi => maps (hs hi))
    ((card_image_of_injOn (inj.mono (coe_subset.mpr hs))).trans sz),e]
  exact act_table (iso.chirotope h).alternating (iso.uniform hu) u0 c0 val
    (fun e => by simp) hs sz

lemma table_eq_iff {r n : ℕ} {η : (Fin r → Fin n) → SignType} (hu : Uniform η)
    (θ : Finset ℕ → ZMod 2) :
    (∀ B ⊆ range n, B.card = r → table η B = θ B) ↔
      ∀ x, StrictMono x → η x = unbit (θ (vals x)) := by
  have eq {x} (h : StrictMono x) : table η (vals x) = θ (vals x) ↔ η x = unbit (θ (vals x)) := by
    rw [table_mono η h,← bit_inj (hu x h.injective) (unbit_ne _),bit_unbit]
  constructor
  · exact fun h x hx => (eq hx).mp (h _ (vals_sub x) (vals_card.mpr hx.injective))
  intro h B hs sz
  obtain ⟨x,hx,rfl⟩ := exists_mono hs sz
  exact (eq hx).mpr (h x hx)

theorem cyclic_table {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) (hu : Uniform χ) :
    Cyclic χ ↔ Sim (range n) (range n) r (fun _ => 0) (table χ) := by
  rw [sim_table h hu]
  exact exists_congr fun η => and_congr_right fun iso =>
    (table_eq_iff (iso.uniform hu) fun _ => 0).symm

/-- The first `r` elements form the only increasing basis inside them. -/
lemma vals_prefix {r n : ℕ} {x : Fin r → Fin n} (h : StrictMono x) :
    vals x ⊆ range r ↔ ∀ i, (x i : ℕ) = i := by
  constructor
  · intro s i
    have le : r ≤ n := by simpa using Fintype.card_le_of_injective x h.injective
    have m : StrictMono (Fin.castLE le) := Fin.strictMono_castLE le
    have card {y : Fin r → Fin n} (hy : StrictMono y) (s : vals y ⊆ range r) :
        vals y = range r :=
      eq_of_subset_of_card_le s (by rw [card_range,vals_card.mpr hy.injective])
    have t : vals (Fin.castLE le) ⊆ range r := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      simp
    rw [vals_unique h m ((card h s).trans (card m t).symm)]; rfl
  intro s j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  rw [s]; exact mem_range.mpr k.isLt

theorem oneNegative_table {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) (hu : Uniform χ) :
    OneNegative χ ↔ Sim (range n) (range n) r (singleFlip r) (table χ) := by
  classical
  rw [sim_table h hu]
  refine exists_congr fun η => and_congr_right fun iso => ?_
  rw [table_eq_iff (iso.uniform hu)]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have p := vals_prefix hx
  by_cases q : vals x ⊆ range r
  · rw [singleFlip,ite_eq_left q,ite_eq_left (p.mp q)]; rfl
  rw [singleFlip,ite_eq_right q,ite_eq_right (mt p.mpr q)]; rfl

/-- The sign vector with change set `x`, up to a global sign. -/
def spread {n : ℕ} (x : Finset ℕ) (s : SignType) (e : Fin n) : SignType :=
  s * unbit (letter x e)

lemma tope_scale {r n : ℕ} {χ : (Fin r → Fin n) → SignType} (T : Fin n → SignType)
    {s : SignType} (hs : s ≠ 0) : Tope χ (fun e => s * T e) ↔ Tope χ T := by
  have cases : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
  have flip : ∀ s : SignType, (-s = 1 ↔ s = -1) ∧ (-s = -1 ↔ s = 1) := by decide
  rcases cases s hs with rfl|rfl
  · simp only [one_mul]
  simp only [Tope,neg_mul,one_mul,sign_neg_ne,flip]
  exact and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => and_comm

lemma letter_zero (x : Finset ℕ) : letter x 0 = 0 := by simp [letter,runIndex]

lemma mem_proj {r n : ℕ} {χ : (Fin r → Fin n) → SignType} {x : Finset ℕ}
    (hx : x ⊆ range (n-1)) {s : SignType} (hs : s ≠ 0) :
    x ∈ projTopes χ ↔ Tope χ (spread x s) := by
  classical
  unfold spread
  rw [tope_scale _ hs]
  exact mem_filter.trans (and_iff_right (mem_powerset.mpr hx))

lemma complete_spread {r n : ℕ} {χ : (Fin r → Fin n) → SignType} {x : Finset ℕ}
    (hx : x ⊆ range (n-1)) {s : SignType} (hs : s ≠ 0) :
    Complete χ (spread x s) ↔ x ∈ cells n (projTopes χ) := by
  have flip (e : Fin n) : Function.update (spread x s) e (-spread x s e) =
      spread (x ∆ mask n e) (s * unbit (if (e:ℕ) = 0 then 1 else 0)) := by
    have test : ∀ s : SignType, ∀ a z : ZMod 2,
        s * unbit z * unbit (a + 1 + z) = -(s * unbit a) ∧
        s * unbit z * unbit (a + 0 + z) = s * unbit a := by decide
    ext1 i
    unfold spread
    rw [letter_flip x n e i i.isLt]
    by_cases h : i = e
    · subst h; rw [Function.update_self,ite_eq_left rfl,(test _ _ _).1]
    rw [Function.update_of_ne h,ite_eq_right (Fin.val_injective.ne h),(test _ _ _).2]
  have sub (e : ℕ) : x ∆ mask n e ⊆ range (n-1) :=
    symmDiff_subset_union.trans (union_subset hx (filter_subset ..))
  rw [mem_cells,ball,insert_subset_iff,image_subset_iff,Complete,mem_proj hx hs]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    have := h ⟨i,mem_range.mp hi⟩
    rw [flip] at this
    exact (mem_proj (sub i) (mul_ne_zero hs (unbit_ne _))).mpr this
  intro h e
  rw [flip]
  exact (mem_proj (sub e) (mul_ne_zero hs (unbit_ne _))).mp (h e (mem_range.mpr e.isLt))

lemma spread_inj {n : ℕ} (hn : 1 ≤ n) {x y : Finset ℕ} (hx : x ⊆ range (n-1))
    (hy : y ⊆ range (n-1)) {s t : SignType} (hs : s ≠ 0)
    (h : (spread x s : Fin n → SignType) = spread y t) : x = y ∧ s = t := by
  have e := congrFun h ⟨0,hn⟩
  simp only [spread,letter_zero,show unbit 0 = 1 by decide,mul_one] at e
  subst t
  refine ⟨?_,rfl⟩
  have inj : ∀ a b, unbit a = unbit b → a = b := by decide
  have same (i) (hi : i < n) : letter x i = letter y i :=
    inj _ _ (mul_left_cancel₀ hs (congrFun h ⟨i,hi⟩))
  have eq (i) (hi : i < n-1) : i ∈ x ↔ i ∈ y := by
    have a := same (i+1) (by omega)
    rw [letter_step,letter_step,same i (by omega)] at a
    have b := add_left_cancel a
    by_cases p : i ∈ x <;> by_cases q : i ∈ y <;> simp_all
  ext i
  exact ⟨fun h => (eq i (mem_range.mp (hx h))).mp h,fun h => (eq i (mem_range.mp (hy h))).mpr h⟩

lemma spread_surj {n : ℕ} (hn : 1 ≤ n) (T : Fin n → SignType) (h : ∀ e, T e ≠ 0) :
    ∃ x ⊆ range (n-1), ∃ s ≠ 0, spread x s = T := by
  let b : ℕ → ZMod 2 := fun i => if h : i < n then signBit (T ⟨i,h⟩) else 0
  let x := (range (n-1)).filter fun i => b i ≠ b (i+1)
  have key (i) (hi : i < n) : letter x i = b 0 + b i := by
    have test : ∀ z a b : ZMod 2, z + z = 0 ∧
      z + a + (if a ≠ b then 1 else 0) = z + b := by decide
    induction i with
    | zero => rw [letter_zero,(test _ 0 0).1]
    | succ i ih =>
      rw [letter_step,ih (by omega),← (test (b 0) (b i) (b (i+1))).2]
      congr 2
      exact propext (mem_filter.trans (and_iff_right (mem_range.mpr (by omega))))
  refine ⟨x,filter_subset ..,unbit (b 0),unbit_ne _,?_⟩
  ext1 e
  have test : ∀ z : ZMod 2, ∀ t : SignType, t ≠ 0 → unbit z * unbit (z + signBit t) = t := by decide
  rw [spread,key e e.isLt,show b e = signBit (T e) by simp [b]]
  exact test _ _ (h e)

theorem completeCells_eq {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (hn : 1 ≤ n) :
    completeCells χ = (cells n (projTopes χ)).card := by
  classical
  let P := cells n (projTopes χ) ×ˢ ({1,-1} : Finset SignType)
  have sub {x} (h : x ∈ cells n (projTopes χ)) : x ⊆ range (n-1) :=
    mem_powerset.mp (mem_filter.mp (mem_filter.mp h).1).1
  have unit : ∀ s : SignType, s ∈ ({1,-1} : Finset SignType) ↔ s ≠ 0 := by decide
  have mem (p : P) := mem_product.mp p.2
  let F : P → {T // Complete χ T} := fun p =>
    ⟨spread p.1.1 p.1.2,(complete_spread (sub (mem p).1) ((unit _).mp (mem p).2)).mpr (mem p).1⟩
  have bij : Function.Bijective F := by
    constructor
    · intro p q e
      have := spread_inj hn (sub (mem p).1) (sub (mem q).1) ((unit _).mp (mem p).2)
        (congrArg Subtype.val e)
      exact Subtype.ext (Prod.ext this.1 this.2)
    rintro ⟨T,h⟩
    obtain ⟨x,hx,s,hs,rfl⟩ := spread_surj hn T h.1.1
    exact ⟨⟨(x,s),mem_product.mpr ⟨(complete_spread hx hs).mp h,(unit s).mpr hs⟩⟩,rfl⟩
  rw [completeCells,← Nat.card_congr (Equiv.ofBijective F bij),Nat.card_eq_fintype_card,
    Fintype.card_coe,card_product,show ({1,-1} : Finset SignType).card = 2 by decide]
  omega

/-- The locate of an entry within a tuple, earlier copies counted first. -/
def locate {r n : ℕ} (f : Fin r → Fin n) (i : Fin r) : ZMod 2 :=
  ∑ j, if f j < f i ∨ f j = f i ∧ j < i then 1 else 0

lemma turns_drop {r n : ℕ} (f : Fin (r+1) → Fin n) (i : Fin (r+1)) :
    ((i:ℕ) : ZMod 2) + turns (f ∘ i.succAbove) = turns f + locate f i := by
  have idx : ((i:ℕ) : ZMod 2) = ∑ j, if j < i then 1 else 0 := by
    rw [sum_boole,filter_gt_eq_Iio,Fin.card_Iio]
  have full : turns f = turns (f ∘ i.succAbove) +
      ∑ j, ((if j < i ∧ f i < f j then 1 else 0) + if i < j ∧ f j < f i then 1 else 0) := by
    unfold turns
    rw [Fin.sum_univ_succAbove _ i,sum_add_distrib,Fin.sum_univ_succAbove _ i,
      Fin.sum_univ_succAbove (fun j => if j < i ∧ f i < f j then (1 : ZMod 2) else 0) i]
    simp only [Fin.sum_univ_succAbove _ i,sum_add_distrib,lt_self_iff_false,false_and,ite_false,
      zero_add,Function.comp,Fin.succAbove_lt_succAbove_iff]
    abel
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have pt : ∑ j, (if f j < f i ∨ f j = f i ∧ j < i then (1 : ZMod 2) else 0) =
      ∑ j, ((if j < i then 1 else 0) +
        ((if j < i ∧ f i < f j then 1 else 0) + if i < j ∧ f j < f i then 1 else 0)) := by
    refine sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl|ne
    · simp
    have ne' : (j : ℕ) ≠ i := fun e => ne (Fin.ext e)
    simp only [Fin.lt_def,Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  rw [locate,pt,sum_add_distrib,← idx,full]
  linear_combination -two (∑ j, ((if j < i ∧ f i < f j then 1 else 0) +
    if i < j ∧ f j < f i then 1 else 0))

lemma circuit_bit {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (alt : ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x) (hu : Uniform χ)
    {f : Fin (r+1) → Fin n} {i : Fin (r+1)} (h : Function.Injective (f ∘ i.succAbove)) :
    circuit χ f i ≠ 0 ∧
      signBit (circuit χ f i) = table χ (vals (f ∘ i.succAbove)) + turns f + locate f i := by
  have pow (k : ℕ) : (-1 : SignType)^k ≠ 0 ∧ signBit ((-1)^k) = (k : ZMod 2) := by
    induction k with
    | zero => exact ⟨by simp,by simp; rfl⟩
    | succ k ih =>
      have : ∀ s : SignType, s ≠ 0 → s * -1 ≠ 0 ∧ signBit (s * -1) = signBit s + 1 := by decide
      rw [pow_succ,(this _ ih.1).2,ih.2,Nat.cast_succ]
      exact ⟨(this _ ih.1).1,rfl⟩
  refine ⟨mul_ne_zero (pow _).1 (hu _ h),?_⟩
  rw [circuit,bit_mul (pow _).1 (hu _ h),(pow _).2,table_inj alt hu h]
  linear_combination turns_drop f i

/-- The normalized sign of a member of an `(r+1)`-set in its circuit. -/
def trace (χ : Finset ℕ → ZMod 2) (x B : Finset ℕ) (e : ℕ) : ZMod 2 :=
  letter x e + χ (B.erase e) + ((B.filter (· < e)).card : ZMod 2)

/-- A uniform tope is tested on the sets of `r+1` elements. -/
lemma tope_sets {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) (hu : Uniform χ) (x : Finset ℕ) :
    Tope χ (spread x 1) ↔ ∀ B ⊆ range n, B.card = r+1 →
      ∃ a ∈ B, ∃ b ∈ B, trace (table χ) x B a ≠ trace (table χ) x B b := by
  have alt := h.alternating
  have T0 (e : Fin n) : spread x 1 e ≠ 0 := mul_ne_zero one_ne_zero (unbit_ne _)
  have Tb (e : Fin n) : signBit (spread x 1 e) = letter x e := by
    rw [spread,one_mul,bit_unbit]
  have pair : ∀ s t : SignType, s ≠ 0 → t ≠ 0 → signBit s ≠ signBit t →
      s = 1 ∧ t = -1 ∨ s = -1 ∧ t = 1 := by decide
  have both {f : Fin (r+1) → Fin n} {i j} (hi : circuit χ f i ≠ 0) (hj : circuit χ f j ≠ 0)
      (ne : signBit (spread x 1 (f i) * circuit χ f i) ≠ signBit (spread x 1 (f j) * circuit χ f j)) :
      (∃ i, spread x 1 (f i) * circuit χ f i = 1) ∧
        ∃ i, spread x 1 (f i) * circuit χ f i = -1 := by
    rcases pair _ _ (mul_ne_zero (T0 _) hi) (mul_ne_zero (T0 _) hj) ne with e|e
    · exact ⟨⟨_,e.1⟩,⟨_,e.2⟩⟩
    exact ⟨⟨_,e.2⟩,⟨_,e.1⟩⟩
  have good {f : Fin (r+1) → Fin n} (hf : Function.Injective f) (i) :
      circuit χ f i ≠ 0 ∧ signBit (spread x 1 (f i) * circuit χ f i) =
        trace (table χ) x (vals f) (f i) + turns f := by
    have c := circuit_bit alt hu (hf.comp i.succAbove_right_injective)
    refine ⟨c.1,?_⟩
    have v : vals (f ∘ i.succAbove) = (vals f).erase (f i) := by
      ext k
      simp only [vals,mem_erase,mem_image,mem_univ,true_and,Function.comp]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨fun e => i.succAbove_ne j (hf (Fin.val_injective e)),_,rfl⟩
      rintro ⟨ne,j,rfl⟩
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) fun e => ne (by rw [e])
      exact ⟨l,rfl⟩
    have p : locate f i = (((vals f).filter (· < (f i : ℕ))).card : ZMod 2) := by
      rw [vals,filter_image,card_image_of_injective _
        (show Function.Injective fun j => (f j : ℕ) from Fin.val_injective.comp hf),locate,sum_boole]
      congr 2
      ext j
      simp only [mem_filter,mem_univ,true_and,Fin.val_fin_lt]
      exact or_iff_left fun e => e.2.ne (hf e.1)
    rw [bit_mul (T0 _) c.1,Tb,c.2,v,p,trace]
    abel
  constructor
  · intro t B hs sz
    obtain ⟨f,hf,rfl⟩ := exists_mono hs sz
    obtain ⟨⟨i,hi⟩,j,hj⟩ := t.2 f ⟨0,(good hf.injective 0).1⟩
    refine ⟨f i,mem_image_of_mem _ (mem_univ _),f j,mem_image_of_mem _ (mem_univ _),fun e => ?_⟩
    have a := (good hf.injective i).2
    rw [e,← (good hf.injective j).2,hi,hj] at a
    revert a; decide
  intro t
  refine ⟨T0,fun f nz => ?_⟩
  by_cases hf : Function.Injective f
  · obtain ⟨a,ha,b,hb,ne⟩ := t (vals f) (vals_sub f) (vals_card.mpr hf)
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine both (good hf i).1 (good hf j).1 ?_
    rw [(good hf i).2,(good hf j).2]
    exact fun e => ne (add_right_cancel e)
  obtain ⟨i,j,e,lt⟩ : ∃ i j, f i = f j ∧ i < j := by
    simp only [Function.Injective,not_forall] at hf
    obtain ⟨i,j,e,ne⟩ := hf
    rcases lt_or_gt_of_ne ne with g|g
    · exact ⟨i,j,e,g⟩
    exact ⟨j,i,e.symm,g⟩
  have same {i j : Fin (r+1)} (e : f i = f j) (ne : j ≠ i) :
      vals (f ∘ i.succAbove) = vals f := by
    ext k
    simp only [vals,mem_image,mem_univ,true_and,Function.comp]
    constructor
    · rintro ⟨l,rfl⟩; exact ⟨_,rfl⟩
    rintro ⟨l,rfl⟩
    by_cases g : l = i
    · subst g
      obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨m,by rw [e]⟩
    obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq g
    exact ⟨m,rfl⟩
  have vi := same e lt.ne'
  have vj := same e.symm lt.ne
  obtain ⟨k,hk⟩ := nz
  have ik : Function.Injective (f ∘ k.succAbove) := by
    by_contra bad
    exact hk (by rw [circuit,repeat_zero alt bad,mul_zero])
  have only {a b : Fin (r+1)} (g : f a = f b) (ne : a ≠ b) : k = a ∨ k = b := by
    by_contra! bad
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq bad.1.symm
    obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq bad.2.symm
    exact ne (congrArg _ (ik g))
  have sz : (vals f).card = r := by
    rcases only e lt.ne with g|g
    · rw [← vi,← g]; exact vals_card.mpr ik
    rw [← vj,← g]; exact vals_card.mpr ik
  have ci := circuit_bit alt hu (vals_card.mp (vi ▸ sz))
  have cj := circuit_bit alt hu (vals_card.mp (vj ▸ sz))
  refine both ci.1 cj.1 ?_
  rw [bit_mul (T0 _) ci.1,bit_mul (T0 _) cj.1,ci.2,cj.2,vi,vj,e]
  have step : locate f j = locate f i + 1 := by
    have one : (1 : ZMod 2) = ∑ k, if k = i then 1 else 0 := by simp
    rw [locate,locate,one,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have inj : Function.Injective (f ∘ i.succAbove) := vals_card.mp (vi ▸ sz)
    have eq : f k = f j → k = i ∨ k = j := by
      intro g
      by_contra! bad
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq bad.1
      obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq lt.ne'
      exact bad.2 (congrArg _ (inj g))
    rw [e]
    by_cases a : k = i
    · subst a; simp [e,lt]
    by_cases b : k = j
    · subst b; simp [a,not_lt_of_ge lt.le]
    have : f k ≠ f j := fun g => (eq g).elim a b
    simp [a,this]
  rw [step]
  generalize letter x _ + _ = z
  intro w
  have w := add_left_cancel w
  have w := add_left_cancel w
  revert w
  generalize locate f i = z
  revert z; decide

theorem projTopes_uniform {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) (hu : Uniform χ) : projTopes χ = topes r n (table χ) := by
  classical
  ext x
  by_cases hx : x ⊆ range (n-1)
  swap
  · exact iff_of_false (fun h => hx (mem_powerset.mp (mem_filter.mp h).1))
      (fun h => hx (mem_powerset.mp (mem_filter.mp h).1))
  rw [mem_proj hx one_ne_zero,tope_sets h hu,topes,mem_filter,
    and_iff_right (mem_powerset.mpr hx)]
  have bits : ∀ a b k : ZMod 2, a ≠ b ↔ a + k = b + (k + 1) := by decide
  have core {F : ℕ → ℕ} (mono : StrictMonoOn F ↑(range (r+1))) {i : ℕ} (hi : i ≤ r) :
      trace (table χ) x ((range (r+1)).image F) (F i) =
        letter x (F i) + table χ (((range (r+1)).erase i).image F) + i := by
    have mi : i ∈ range (r+1) := mem_range.mpr (by omega)
    have a : ((range (r+1)).image F).erase (F i) = ((range (r+1)).erase i).image F := by
      ext k
      simp only [mem_erase,mem_image]
      constructor
      · rintro ⟨ne,j,hj,rfl⟩; exact ⟨j,⟨fun e => ne (e ▸ rfl),hj⟩,rfl⟩
      rintro ⟨j,⟨ne,hj⟩,rfl⟩
      exact ⟨fun e => ne (mono.injOn hj mi e),j,hj,rfl⟩
    have b : ((range (r+1)).image F).filter (· < F i) = (range i).image F := by
      ext k
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,lt⟩
        exact ⟨j,mem_range.mpr ((mono.lt_iff_lt hj mi).mp lt),rfl⟩
      rintro ⟨j,hj,rfl⟩
      have hj' : j ∈ range (r+1) := mem_range.mpr (by have := mem_range.mp hj; omega)
      exact ⟨⟨j,hj',rfl⟩,mono hj' mi (mem_range.mp hj)⟩
    rw [trace,a,b,card_image_of_injOn (mono.injOn.mono
      (coe_subset.mpr (range_mono (by omega)))),card_range]
  constructor
  · rintro t ⟨F,bound,inc,test⟩
    have mono : StrictMonoOn F ↑(range (r+1)) := by
      intro i _ j hj lt
      have hj := mem_range.mp hj
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases e : i = j
        · subst e; exact inc _ (by omega)
        exact (ih (by simp; omega) (by omega) (by omega)).trans (inc _ (by omega))
    have all (i) (hi : i ≤ r) : trace (table χ) x ((range (r+1)).image F) (F i) =
        trace (table χ) x ((range (r+1)).image F) (F 0) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih (by omega),core mono hi,core mono (by omega : i ≤ r),Nat.cast_succ]
        exact ((bits _ _ _).mp ((polarity_ne ..).mp (test i (by omega)))).symm
    obtain ⟨a,ha,b,hb,ne⟩ := t ((range (r+1)).image F)
      (image_subset_iff.mpr fun i hi => mem_range.mpr
        (bound i (by have := mem_range.mp hi; omega)))
      (by rw [card_image_of_injOn mono.injOn,card_range])
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    exact ne ((all i (by omega)).trans (all j (by omega)).symm)
  intro t B hs sz
  by_contra! same
  apply t
  obtain ⟨f,hf,rfl⟩ := exists_mono hs sz
  let F : ℕ → ℕ := fun i => if h : i < r+1 then f ⟨i,h⟩ else 0
  have val (i) (hi : i < r+1) : F i = f ⟨i,hi⟩ := dite_eq_left hi
  have im : (range (r+1)).image F = vals f := by
    ext k
    simp only [vals,mem_image,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,(val i hi).symm⟩
    rintro ⟨i,rfl⟩; exact ⟨i,i.isLt,val i i.isLt⟩
  have mono : StrictMonoOn F ↑(range (r+1)) := by
    intro i hi j hj lt
    rw [val i (mem_range.mp hi),val j (mem_range.mp hj)]
    exact hf lt
  refine ⟨F,fun i hi => by rw [val i (by omega)]; exact Fin.isLt _,
    fun i hi => mono (by simp; omega) (by simp; omega) (by omega),fun i hi => ?_⟩
  rw [polarity_ne,bits _ _ (i : ZMod 2),← Nat.cast_succ,← core mono hi.le,← core mono hi,im]
  refine same _ ?_ _ ?_ <;> rw [← im] <;> exact mem_image_of_mem _ (mem_range.mpr (by omega))

/-- The three-term relation on tuples with a common tail. -/
lemma three_term {s n : ℕ} {χ : (Fin (s+2) → Fin n) → SignType} (h : Chirotope χ)
    (z : Fin s → Fin n) (i j k l : Fin n) :
    let t := fun a b => χ (Fin.cons a (Fin.cons b z))
    (0 ≤ t k j * t i l → 0 ≤ t l j * t k i → 0 ≤ t i j * t k l) ∧
    (t k j * t i l ≤ 0 → t l j * t k i ≤ 0 → t i j * t k l ≤ 0) := by
  intro t
  have u0 (a b c : Fin n) : Function.update (Fin.cons a (Fin.cons b z)) 0 c =
      (Fin.cons c (Fin.cons b z) : Fin (s+2) → Fin n) := Fin.update_cons_zero ..
  have u1 (a b c : Fin n) : Function.update (Fin.cons a (Fin.cons b z)) 1 c =
      (Fin.cons a (Fin.cons c z) : Fin (s+2) → Fin n) := by
    rw [show (1 : Fin (s+2)) = Fin.succ 0 from rfl,← Fin.cons_update,Fin.update_cons_zero]
  have rep (m : Fin s) (a : Fin n) : χ (Fin.cons (z m) (Fin.cons a z)) = 0 := by
    refine repeat_zero h.alternating fun inj => ?_
    have := @inj 0 m.succ.succ (by simp)
    exact absurd this (Fin.succ_ne_zero _).symm
  have zero : ∀ a : SignType, 0 * a = 0 := by decide
  constructor
  · intro a b
    refine h.exchange (Fin.cons i (Fin.cons j z)) (Fin.cons k (Fin.cons l z)) 0 fun q => ?_
    refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun q => ?_) q) q
    · rw [u0,u0]; exact a
    · rw [u0,show (Fin.succ 0 : Fin (s+2)) = 1 from rfl,u1]; exact b
    rw [u0]; simp only [Fin.cons_succ]; rw [rep,zero]
  intro a b
  refine exchange_neg h (Fin.cons i (Fin.cons j z)) (Fin.cons k (Fin.cons l z)) 0 fun q => ?_
  refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun q => ?_) q) q
  · rw [u0,u0]; exact a
  · rw [u0,show (Fin.succ 0 : Fin (s+2)) = 1 from rfl,u1]; exact b
  rw [u0]; simp only [Fin.cons_succ]; rw [rep,zero]

lemma turns_cons {r n : ℕ} (a : Fin n) (w : Fin r → Fin n) :
    turns (Fin.cons a w : Fin (r+1) → Fin n) = turns w + ∑ m, if w m < a then 1 else 0 := by
  unfold turns
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,false_and,ite_false,
    Fin.succ_pos,true_and,Fin.not_lt_zero,Fin.succ_lt_succ_iff,zero_add]
  exact add_comm _ _

lemma vals_cons {r n : ℕ} (a : Fin n) (w : Fin r → Fin n) :
    vals (Fin.cons a w : Fin (r+1) → Fin n) = insert (a : ℕ) (vals w) := by
  ext k
  simp [vals,Fin.exists_fin_succ,eq_comm]

theorem table_gp {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) (hu : Uniform χ) : UniformGP (range n) r (table χ) := by
  intro a b d L u c fr S hS sz i hi j hj k hk l hl ij jk kl
  obtain ⟨s,rfl⟩ : ∃ s, r = s+2 := ⟨_,sz.symm⟩
  obtain ⟨z,hz,rfl⟩ := exists_mono hS (Nat.add_right_cancel sz)
  have ltr {e} (h : e ∈ range n \ vals z) : e < n := mem_range.mp (mem_sdiff.mp h).1
  have me {e} (h : e ∈ range n \ vals z) : e ∈ range n := (mem_sdiff.mp h).1
  have ik := fr.2.2.1 i (me hi) j (me hj) k (me hk) ij jk
  have jl := fr.2.2.1 j (me hj) k (me hk) l (me hl) jk kl
  have il := fr.2.2.1 i (me hi) j (me hj) l (me hl) ij jl
  have two : ∀ w : ZMod 2, w + w = 0 := by decide
  let t := fun a b => χ (Fin.cons a (Fin.cons b z))
  let q := fun e : ℕ => (∑ m, if (z m : ℕ) < e then (1 : ZMod 2) else 0) + u e +
    ∑ s ∈ vals z, pairBit L e s
  have key {x y} (hx : x ∈ range n \ vals z) (hy : y ∈ range n \ vals z) (xy : L x y = true) :
      t ⟨x,ltr hx⟩ ⟨y,ltr hy⟩ ≠ 0 ∧
      table χ (insert x (insert y (vals z))) - chart L u c (insert x (insert y (vals z))) =
        signBit (t ⟨x,ltr hx⟩ ⟨y,ltr hy⟩) + q x + q y + chart L u c (vals z) := by
    have ne : x ≠ y := by
      rintro rfl; rw [fr.1 x (me hx)] at xy; exact Bool.noConfusion xy
    have yx : L y x = false := by rw [fr.2.1 y (me hy) x (me hx) ne.symm,xy]; rfl
    have ox := (mem_sdiff.mp hx).2
    have oy := (mem_sdiff.mp hy).2
    have ox' : x ∉ insert y (vals z) := by simp [ne,ox]
    have v : vals (Fin.cons ⟨x,ltr hx⟩ (Fin.cons ⟨y,ltr hy⟩ z) : Fin (s+2) → Fin n) =
        insert x (insert y (vals z)) := by rw [vals_cons,vals_cons]
    have inj := vals_card.mp (show (vals (Fin.cons ⟨x,ltr hx⟩
        (Fin.cons ⟨y,ltr hy⟩ z) : Fin (s+2) → Fin n)).card = s+2 by
      rw [v,card_insert_of_notMem ox',card_insert_of_notMem oy,sz])
    refine ⟨hu _ inj,?_⟩
    have b := table_inj h.alternating hu inj
    rw [v,turns_cons,turns_cons,Fin.sum_univ_succ,
      show turns z = 0 by simpa using (turns_comp hz id).trans (by
        exact sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
          ite_eq_right fun e => lt_asymm e.1 e.2)] at b
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.lt_def] at b
    have pb : pairBit L x y = if y < x then 1 else 0 := by simp [pairBit,invBit,xy,yx]
    rw [chart_insert ox',chart_insert oy,sum_insert oy,pb]
    simp only [t,q]
    linear_combination (-1)*b - two (chart L u c (vals z) + u x + u y +
      ∑ s ∈ vals z, pairBit L x s + ∑ s ∈ vals z, pairBit L y s +
      (∑ m, if (z m : ℕ) < x then (1 : ZMod 2) else 0) +
      (∑ m, if (z m : ℕ) < y then (1 : ZMod 2) else 0) + if y < x then 1 else 0)
  have anti (a b) : t b a = -t a b := by
    rw [← h.alternating _ 0 1 (by simp)]
    refine congrArg χ (funext fun m => ?_)
    refine Fin.cases ?_ (fun m => Fin.cases ?_ (fun m => ?_) m) m
    · simp only [Function.comp,Equiv.swap_apply_left]; rfl
    · rw [show (Fin.succ 0 : Fin (s+2)) = 1 from rfl]
      simp only [Function.comp,Equiv.swap_apply_right]; rfl
    rw [Function.comp,Equiv.swap_apply_of_ne_of_ne (a := (0 : Fin (s+2))) (b := 1)
      (x := m.succ.succ) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    rfl
  have test : ∀ A B C : SignType, A ≠ 0 → B ≠ 0 → C ≠ 0 →
      (0 ≤ -C → 0 ≤ B → 0 ≤ A) ∧ (-C ≤ 0 → B ≤ 0 → A ≤ 0) →
      ¬ (signBit A = signBit B + 1 ∧ signBit A = signBit C) := by decide
  have rel := three_term h z ⟨i,ltr hi⟩ ⟨j,ltr hj⟩ ⟨k,ltr hk⟩ ⟨l,ltr hl⟩
  change (0 ≤ t _ _ * t _ _ → 0 ≤ t _ _ * t _ _ → 0 ≤ t _ _ * t _ _) ∧
    (t _ _ * t _ _ ≤ 0 → t _ _ * t _ _ ≤ 0 → t _ _ * t _ _ ≤ 0) at rel
  rw [anti ⟨j,_⟩ ⟨k,_⟩,anti ⟨j,_⟩ ⟨l,_⟩,anti ⟨i,_⟩ ⟨k,_⟩,neg_mul,neg_mul_neg] at rel
  obtain ⟨nij,eij⟩ := key hi hj ij
  obtain ⟨nkl,ekl⟩ := key hk hl kl
  obtain ⟨nik,eik⟩ := key hi hk ik
  obtain ⟨njl,ejl⟩ := key hj hl jl
  obtain ⟨nil,eil⟩ := key hi hl il
  obtain ⟨njk,ejk⟩ := key hj hk jk
  have no := test _ _ _ (mul_ne_zero nij nkl) (mul_ne_zero njl nik) (mul_ne_zero njk nil) rel
  rw [bit_mul nij nkl,bit_mul njl nik,bit_mul njk nil] at no
  intro p
  simp only [p,eij,ekl,eik,ejl,eil,ejk]
  rintro ⟨e,g⟩
  exact no ⟨by linear_combination e,by linear_combination g⟩

end RoudneffConjectureDim
