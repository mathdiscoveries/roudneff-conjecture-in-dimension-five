/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Search

/-! # Extension checks

`conOk` searches the uniform extensions of a table with a prescribed contraction by
the last element, and `delOk` the uniform extensions with a prescribed deletion. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Let `h+2 ≤ 10`, and let every digit marked in `z` be below `2^(h+1)`, so that it
stands for a set without the last element. A successful check shows that every uniform
table on `h+2` elements of rank `q+1` whose contraction by the last element is `V`, and
which vanishes on the sets in `z`, has fewer than `K` cells or is equivalent to a table
in `R`. It also shows that the contraction has at most `T` cells. -/
noncomputable def conOk (q h K T : ℕ) (R : List ℕ) (z V s : ℕ) : Bool :=
  force (count q (h+1) V) fun t => both (Nat.ble t T)
    (force (Nat.lor (Nat.shiftLeft (sized q (h+1) (Nat.pow 2 (h+1))) (Nat.pow 2 (h+1))) z) fun k =>
      force (Nat.shiftLeft V (Nat.pow 2 (h+1))) fun v =>
        run (q+1) (h+2) K t R 6000 s k v (full (h+1)) Stack.nil)

/-- For `h+2 ≤ 10` a successful check shows that every uniform table on `h+2` elements
of rank `r ≥ 1` whose deletion of the last element is `V`, which vanishes on the bases
in `z` and whose contraction has at most `t` cells, has fewer than `K` cells. -/
noncomputable def delOk (r h K t z V s : ℕ) : Bool :=
  force (Nat.lor (sized r (h+1) (Nat.pow 2 (h+1))) z) fun k =>
    both (sel (Nat.beq (Nat.land V z) 0) true false)
      (run r (h+2) K t [] 6000 s k V (full (h+1)) Stack.nil)

/-- Check a list of tables against a list of certificates. -/
noncomputable def allOk (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true) fun V _ ih =>
    List.rec (motive := fun _ => Bool) false fun s l _ => both (f V s) (ih l)

lemma allOk_sound {f : ℕ → ℕ → Bool} {A B : List ℕ} (h : allOk f A B = true) :
    ∀ V ∈ A, ∃ s, f V s = true := by
  induction A generalizing B with
  | nil => simp
  | cons V A ih =>
    cases B with
    | nil => exact absurd h (by simp [allOk])
    | cons s B =>
      have e : allOk f (V :: A) (s :: B) = both (f V s) (allOk f A B) := rfl
      rw [e,both_iff] at h
      intro W hW
      rcases List.mem_cons.mp hW with rfl | g
      · exact ⟨s,h.1⟩
      · exact ih h.2 W g

/-- The number of cells depends only on the signs of the bases. -/
lemma number_congr {r n : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : ∀ B ⊆ range n, B.card = r → χ B = η B) : number r n χ = number r n η := by
  refine Sim.number ⟨id,fun _ => 0,0,Set.bijOn_id _,fun B hB sz => ?_⟩
  rw [image_id,h B hB sz]
  simp only [id_eq]
  rw [chart_natural,add_zero]

lemma testBit_shift {a i m : ℕ} : (Nat.shiftLeft a i).testBit m = true ↔
    i ≤ m ∧ a.testBit (m-i) = true := by
  change (a <<< i).testBit m = true ↔ _
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]

lemma testBit_lor {a b m : ℕ} : (Nat.lor a b).testBit m = true ↔
    a.testBit m = true ∨ b.testBit m = true := by
  change (a ||| b).testBit m = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true]

theorem con_sound {q h K T z V s : ℕ} {R : List ℕ} {χ : Finset ℕ → ZMod 2} (hn : h+2 ≤ 10)
    (ok : conOk q h K T R z V s = true) (gp : UniformGP (range (h+2)) (q+1) χ)
    (hc : ∀ B ⊆ range (h+1), B.card = q → χ (insert (h+1) B) = tab V B)
    (hz : ∀ m, z.testBit m = true → m < 2^(h+1) ∧ χ (dec (h+2) m) = 0) :
    Goal (q+1) (h+2) K R χ := by
  simp only [conOk,force_eq,both_iff] at ok
  have con : number q (h+1) (contractLast (h+1) χ) ≤ count q (h+1) V :=
    (number_congr hc).trans_le (count_sound (by omega) (by omega))
  refine run_sound hn gp con _ _ _ _ _ _ ok.2 (Or.inl ⟨fun m g => ?_,fun x _ => ?_⟩)
  · rcases testBit_lor.mp g with g | g
    · obtain ⟨le,g⟩ := testBit_shift.mp g
      obtain ⟨lt,sz⟩ := testBit_sized.mp g
      have lt : m - 2^(h+1) < 2^(h+1) := lt
      have le : 2^(h+1) ≤ m := le
      have sz : (dec (h+1) (m-2^(h+1))).card = q := sz
      have d : dec (h+2) m = insert (h+1) (dec (h+1) (m-2^(h+1))) := by
        have e : m = (m-2^(h+1)) ||| 2^(h+1) := by
          have := Nat.two_pow_add_eq_or_of_lt lt 1
          rw [mul_one,Nat.or_comm] at this
          rw [← this]
          omega
        have low : dec (h+2) (m-2^(h+1)) = dec (h+1) (m-2^(h+1)) := by
          rw [dec_succ,Nat.testBit_lt_two_pow lt]; simp
        conv_lhs => rw [e]
        rw [dec_insert (by omega),low]
      rw [d,hc _ (dec_sub ..) sz,tab_dec lt]
      congr 1
      rw [Bool.eq_iff_iff,testBit_shift]
      exact ⟨fun g => ⟨le,g⟩,fun g => g.2⟩
    · obtain ⟨lt,zero⟩ := hz m g
      have : (Nat.shiftLeft V (Nat.pow 2 (h+1))).testBit m = false := by
        rw [← Bool.not_eq_true,testBit_shift]
        exact fun g => absurd g.1 (not_le.mpr lt)
      rw [zero,this]; rfl
  · rw [testBit_full]; exact decide_eq_true (enc_lt (h+2) x)

theorem del_sound {q h K t z V s : ℕ} {χ : Finset ℕ → ZMod 2} (hn : h+2 ≤ 10)
    (ok : delOk (q+1) h K t z V s = true) (gp : UniformGP (range (h+2)) (q+1) χ)
    (con : number q (h+1) (contractLast (h+1) χ) ≤ t)
    (hd : ∀ B ⊆ range (h+1), B.card = q+1 → χ B = tab V B)
    (hz : ∀ m, z.testBit m = true → χ (dec (h+2) m) = 0) : number (q+1) (h+2) χ < K := by
  simp only [delOk,force_eq,both_iff] at ok
  have clear : V &&& z = 0 := by
    rcases sel_iff.mp ok.1 with g | g
    · exact beq_iff.mp g.1
    · cases g.2
  have goal : Goal (q+1) (h+2) K [] χ := by
    refine run_sound hn gp con _ _ _ _ _ _ ok.2 (Or.inl ⟨fun m g => ?_,fun x _ => ?_⟩)
    · rcases testBit_lor.mp g with g | g
      · obtain ⟨lt,sz⟩ := testBit_sized.mp g
        have lt : m < 2^(h+1) := lt
        have low : dec (h+2) m = dec (h+1) m := by
          rw [dec_succ,Nat.testBit_lt_two_pow lt]; simp
        rw [low,hd _ (dec_sub ..) sz,tab_dec lt]
      · have : V.testBit m = false := by
          have := congrArg (fun y => y.testBit m) clear
          simpa [Nat.testBit_and,g] using this
        rw [hz m g,this]; rfl
    · rw [testBit_full]; exact decide_eq_true (enc_lt (h+2) x)
  rcases goal with g | ⟨V,g,_⟩
  · exact g
  · simp at g

end RoudneffConjectureDim
