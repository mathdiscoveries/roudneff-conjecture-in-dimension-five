/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
namespace RoudneffConjectureDim
open Finset Matrix

/-- Rows are the transposed normals at 1 and 1+xᵢ.
The increment in the last coordinate at 1 is (-1)^(k+1) a. -/
def perturbed (k : ℕ) (x : Fin k → ℕ) (a : ℚ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  let v : Fin (k+1) → ℚ := Fin.cons 1 (fun i => (x i : ℚ)+1)
  let M := vandermonde v
  M.updateRow 0 (M 0 + fun j => if j = Fin.last k then (-1)^(k+1)*a else 0)

theorem perturbation_det (k : ℕ) (x : Fin k → ℕ) (a : ℚ) :
    (perturbed k x a).det =
      ((∏ i, (x i : ℚ)) - a) * (vandermonde (fun i => (x i : ℚ)+1)).det := by
  let v : Fin (k+1) → ℚ := Fin.cons 1 (fun i => (x i : ℚ)+1)
  let M := vandermonde v
  let w := fun j : Fin (k+1) => if j = Fin.last k then (-1:ℚ)^(k+1)*a else 0
  have base : M.det = (∏ i, (x i : ℚ)) * (vandermonde (fun i => (x i : ℚ)+1)).det := by
    unfold M
    rw [det_vandermonde,Fin.prod_univ_succ,Fin.prod_Ioi_zero,det_vandermonde]
    simp [v,Fin.prod_Ioi_succ]
  have minor : (M.updateRow 0 w).submatrix Fin.succ (Fin.last k).succAbove =
      vandermonde (fun i => (x i : ℚ)+1) := by
    ext i j
    rw [submatrix_apply,updateRow_ne (Fin.succ_ne_zero _)]
    simp only [M,v,vandermonde_apply,Fin.cons_succ,Fin.succAbove_last_apply,Fin.val_castSucc]
  change (M.updateRow 0 (M 0 + w)).det = _
  rw [det_updateRow_add,updateRow_eq_self,base,det_succ_row_zero,sum_eq_single (Fin.last k)]
  · rw [minor,updateRow_self]
    simp [w,pow_succ]
    have h : (-1 : ℚ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc _ _ a,h]; ring
  · intro i _ hi; simp [w,hi]
  simp


lemma prod_initial (k : ℕ) : (∏ i : Fin k, (i.val+1)) = k.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i => i+1),prod_range_add_one_eq_factorial]

lemma factor_lower {k : ℕ} {x : Fin (k+1) → ℕ} (hx : StrictMono x) (hp : 0 < x 0)
    (i : Fin (k+1)) : i.val+1 ≤ x i := by
  induction i using Fin.induction with
  | zero => exact hp
  | succ i ih =>
    have h := hx (Fin.castSucc_lt_succ : i.castSucc < i.succ)
    simp only [Fin.val_succ,Fin.val_castSucc] at *
    omega

lemma next_prod {k : ℕ} {x : Fin (k+1) → ℕ} (hx : StrictMono x) (hp : 0 < x 0)
    (ne : ¬ ∀ i, x i = i.val+1) : (k+2)*k.factorial ≤ ∏ i, x i := by
  have last : k+2 ≤ x (Fin.last k) := by
    by_contra h
    apply ne
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have := factor_lower hx hp (Fin.last k)
      simp only [Fin.val_last] at *
      omega
    | cast i ih =>
      have := factor_lower hx hp i.castSucc
      have := hx (Fin.castSucc_lt_succ : i.castSucc < i.succ)
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega
  rw [Fin.prod_univ_castSucc,mul_comm,← prod_initial]
  exact Nat.mul_le_mul (prod_le_prod (fun i _ => factor_lower hx hp i.castSucc)) last

theorem moment_positive (k : ℕ) (x : Fin k → ℕ) (hx : StrictMono x) :
    0 < (vandermonde (fun i => (x i : ℚ))).det := by
  rw [det_vandermonde]
  refine prod_pos fun i _ => prod_pos fun j hj => sub_pos.mpr ?_
  exact_mod_cast hx (mem_Ioi.mp hj)

theorem extremal_signs (k : ℕ) (x : Fin (k+1) → ℕ) (hx : StrictMono x) (hp : 0 < x 0) :
    let F : ℚ := (k+1).factorial
    let G : ℚ := F * (1 + 1 / (2 * (k+1 : ℚ)))
    let D := fun a => (perturbed (k+1) x a).det
    ((∀ i, x i = i.val+1) → D F = 0 ∧ D G < 0) ∧
    (¬ (∀ i, x i = i.val+1) → 0 < D F ∧ 0 < D G) := by
  have hV := moment_positive _ _ hx
  have hF : 0 < ((k+1).factorial : ℚ) := by positivity
  have hg : ((k+1).factorial : ℚ) < (k+1).factorial * (1 + 1 / (2 * (k+1 : ℚ))) :=
    lt_mul_of_one_lt_right hF (by simp; positivity)
  dsimp only
  rw [perturbation_det,perturbation_det,det_vandermonde_add]
  constructor
  · intro e
    have p : (∏ i, (x i : ℚ)) = (k+1).factorial := by
      exact_mod_cast (show (∏ i, x i) = (k+1).factorial by simp_rw [e]; exact prod_initial _)
    rw [p,sub_self,zero_mul]
    exact ⟨rfl,mul_neg_of_neg_of_pos (sub_neg.mpr hg) hV⟩
  intro ne
  have q : ((k+1).factorial : ℚ) * (1 + 1 / (2 * (k+1 : ℚ))) < (∏ i, (x i : ℚ)) := by
    refine lt_of_lt_of_le (b := (k+2 : ℚ)*k.factorial) ?_ (by exact_mod_cast next_prod hx hp ne)
    rw [Nat.factorial_succ]
    push_cast
    have : 0 < (k.factorial : ℚ) := by positivity
    field_simp
    nlinarith
  exact ⟨mul_pos (sub_pos.mpr (hg.trans q)) hV,mul_pos (sub_pos.mpr q) hV⟩

end RoudneffConjectureDim
