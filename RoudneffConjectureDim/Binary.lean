/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Finite sets as binary numbers, and a verified population count -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- The bit `i` of `x`, written with operations the kernel evaluates directly. -/
def tb (x i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1

lemma tb_eq (x i : ℕ) : tb x i = x.testBit i := by
  have h : Nat.land (Nat.shiftRight x i) 1 = x / 2^i % 2 := by
    change (x >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
  rw [tb,h,Nat.testBit_eq_decide_div_mod_eq,Bool.eq_iff_iff,Nat.beq_eq,decide_eq_true_eq]

/-- The subset of `range n` marked by the binary digits of `m`. -/
def dec (n m : ℕ) : Finset ℕ := (range n).filter fun i => m.testBit i

/-- The number whose binary digits mark `B`. -/
def code (B : Finset ℕ) : ℕ := ∑ i ∈ B, 2^i

lemma testBit_code (B : Finset ℕ) (i : ℕ) : (code B).testBit i = decide (i ∈ B) := by
  have h : i ∈ (code B).bitIndices ↔ i ∈ B := by
    rw [← List.mem_toFinset,code,toFinset_bitIndices_sum_two_pow]
  rw [Nat.mem_bitIndices] at h
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact h

lemma mem_dec {n m i : ℕ} : i ∈ dec n m ↔ i < n ∧ m.testBit i := by simp [dec]

lemma dec_sub (n m : ℕ) : dec n m ⊆ range n := filter_subset ..

lemma dec_code {n : ℕ} {B : Finset ℕ} (h : B ⊆ range n) : dec n (code B) = B := by
  ext i
  rw [mem_dec,testBit_code,decide_eq_true_eq]
  exact ⟨fun g => g.2,fun g => ⟨mem_range.mp (h g),g⟩⟩

lemma testBit_pow (i j : ℕ) : (2^i).testBit j = decide (i = j) := Nat.testBit_two_pow

lemma code_insert (B : Finset ℕ) (i : ℕ) : code B ||| 2^i = code (insert i B) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,testBit_code,testBit_code,testBit_pow]
  by_cases h : i = j <;> simp [h,eq_comm]

lemma dec_insert {n i : ℕ} (hi : i < n) (m : ℕ) : dec n (m ||| 2^i) = insert i (dec n m) := by
  ext j
  rw [mem_dec,mem_insert,mem_dec,Nat.testBit_or,testBit_pow]
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h,Ne.symm h]

lemma dec_erase {n i m : ℕ} (hi : m.testBit i) : dec n (m ^^^ 2^i) = (dec n m).erase i := by
  ext j
  rw [mem_dec,mem_erase,mem_dec,Nat.testBit_xor,testBit_pow]
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h,Ne.symm h]

/-- `N` blocks of `2*w` digits, the lower half of each block being ones. -/
noncomputable def halfMask (w : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun _ m =>
    Nat.add (Nat.mul m (Nat.pow 2 (Nat.mul 2 w))) (Nat.sub (Nat.pow 2 w) 1)

lemma halfMask_succ (w N : ℕ) :
    halfMask w (N+1) = halfMask w N * 2^(2*w) + (2^w-1) := rfl

/-- Add neighbouring digits of width `w`. -/
def halve (M w X : ℕ) : ℕ := Nat.add (Nat.land X M) (Nat.land (Nat.shiftRight X w) M)

/-- The sum of `N` digits of width `b`. -/
def digits (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N+1, X => X % 2^b + digits b N (X / 2^b)

lemma halve_step (w N X : ℕ) (hw : 1 ≤ w) :
    halve (halfMask w (N+1)) w X % 2^(2*w) = X % 2^w + X / 2^w % 2^w ∧
    halve (halfMask w (N+1)) w X / 2^(2*w) = halve (halfMask w N) w (X / 2^(2*w)) := by
  have small : 2^w - 1 < 2^(2*w) :=
    (Nat.sub_lt (Nat.two_pow_pos w) one_pos).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have low (Y : ℕ) : (Y &&& halfMask w (N+1)) % 2^(2*w) = Y % 2^w := by
    rw [Nat.and_mod_two_pow,halfMask_succ,Nat.mul_add_mod',Nat.mod_eq_of_lt small,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  have high (Y : ℕ) : (Y &&& halfMask w (N+1)) / 2^(2*w) = Y / 2^(2*w) &&& halfMask w N := by
    rw [Nat.and_div_two_pow,halfMask_succ,mul_comm (halfMask w N),
      Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt small,add_zero]
  have eq : halve (halfMask w (N+1)) w X =
      (X &&& halfMask w (N+1)) + (X / 2^w &&& halfMask w (N+1)) := by
    rw [← Nat.shiftRight_eq_div_pow]; rfl
  have eq' : halve (halfMask w N) w (X / 2^(2*w)) =
      (X / 2^(2*w) &&& halfMask w N) + (X / 2^w / 2^(2*w) &&& halfMask w N) := by
    rw [Nat.div_div_eq_div_mul X,mul_comm (2^w),← Nat.div_div_eq_div_mul,
      ← Nat.shiftRight_eq_div_pow _ w]; rfl
  have lt : (X &&& halfMask w (N+1)) % 2^(2*w) + (X / 2^w &&& halfMask w (N+1)) % 2^(2*w) <
      2^(2*w) := by
    rw [low,low]
    have a := Nat.mod_lt X (Nat.two_pow_pos w)
    have b := Nat.mod_lt (X/2^w) (Nat.two_pow_pos w)
    have : 2^w * 2 ≤ 2^(2*w) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
    omega
  rw [eq,eq',Nat.add_mod_of_add_mod_lt lt,low,low,Nat.add_div_eq_of_add_mod_lt lt,high,high]
  exact ⟨rfl,rfl⟩

lemma digits_halve (w N X : ℕ) (hw : 1 ≤ w) :
    digits (2*w) N (halve (halfMask w N) w X) = digits w (2*N) X := by
  induction N generalizing X with
  | zero => rfl
  | succ N ih =>
    obtain ⟨a,b⟩ := halve_step w N X hw
    rw [digits,a,b,ih,show 2*(N+1) = 2*N+1+1 by omega,digits,digits,
      Nat.div_div_eq_div_mul,← pow_add,← two_mul,add_assoc]

/-- The sum of the digits of a number with `2^k` digits of width `w ≥ 1`. For `w = 1`
this is the population count. -/
noncomputable def pop : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ X => X) fun k ih w X =>
    ih (Nat.mul 2 w) (halve (halfMask w (Nat.pow 2 k)) w X)

lemma digits_le_pop (k w X : ℕ) (hw : 1 ≤ w) : digits w (2^k) X ≤ pop k w X := by
  induction k generalizing w X with
  | zero => exact Nat.mod_le ..
  | succ k ih =>
    rw [pow_succ,mul_comm,← digits_halve w _ _ hw]
    exact ih _ _ (by omega)

lemma digits_card (N X : ℕ) : digits 1 N X = ((range N).filter fun i => X.testBit i).card := by
  induction N generalizing X with
  | zero => rfl
  | succ N ih =>
    rw [digits,ih,card_filter,card_filter,sum_range_succ',add_comm,pow_one]
    refine congrArg₂ _ (sum_congr rfl fun i _ => by rw [Nat.testBit_succ]) ?_
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one X with h | h <;> simp [h]

/-- A set of marked positions is at most as large as the population count. -/
theorem card_le_pop {k X : ℕ} (A : Finset ℕ) (h : ∀ m ∈ A, m < 2^k ∧ X.testBit m) :
    A.card ≤ pop k 1 X := by
  refine le_trans ?_ (digits_le_pop k 1 X le_rfl)
  rw [digits_card]
  exact card_le_card fun m hm => mem_filter.mpr ⟨mem_range.mpr (h m hm).1,(h m hm).2⟩

end RoudneffConjectureDim
