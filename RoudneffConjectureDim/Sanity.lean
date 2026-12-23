/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim

/-! # Tests of the definitions and examples for the hypotheses

Each definition has a case where it holds and one where it fails, and each
compared theorem has an example meeting its hypotheses. Most use actual
arrangements of eight planes in projective three-space. -/

@[expose] public section
namespace RoudneffConjectureDim.Sanity
open Finset

/-! ### Three arrangements of eight planes -/

/-- The cyclic arrangement. -/
noncomputable abbrev round := signs (normals 4 8 0)
/-- A simple arrangement which is not cyclic. -/
noncomputable abbrev simple := signs (normals 4 8 (1 + 1/(2*(((4:ℕ):ℝ)-1))))
/-- A nonsimple arrangement. -/
noncomputable abbrev flat := signs (normals 4 8 1)

/-- The first four of the eight labels. -/
abbrev first : Fin 4 → Fin 8 := Fin.castLE (by decide)

private theorem first_mono : StrictMono first := Fin.strictMono_castLE (by decide : 4 ≤ 8)

theorem arrangement_yes : Arrangement round := (cyclic_example 4 8 (by decide) (by decide)).1
theorem cyclic_yes : Cyclic round := (cyclic_example 4 8 (by decide) (by decide)).2.1
theorem cells_yes : completeCells round = 8 :=
  (cyclic_count 3 8 (by decide) (by decide) round arrangement_yes cyclic_yes).2.trans
    (by decide +kernel)
theorem simple_arrangement : Arrangement simple := (simple_example 4 8 (by decide) (by decide)).1
theorem uniform_yes : Uniform simple := (simple_example 4 8 (by decide) (by decide)).2.1
theorem cyclic_no : ¬ Cyclic simple :=
  (simple_example 4 8 (by decide) (by decide)).2.2.noncyclic (by decide) (by decide)
    simple_arrangement.toChirotope uniform_yes
theorem flat_arrangement : Arrangement flat := (flat_example 4 8 (by decide) (by decide)).1
theorem uniform_no : ¬ Uniform flat := (flat_example 4 8 (by decide) (by decide)).2
theorem cells_simple : completeCells simple ≤ 6 :=
  finite_bounds.2.1 simple simple_arrangement uniform_yes cyclic_no
theorem cells_no : completeCells simple ≠ 8 := by have := cells_simple; omega
theorem cells_flat : completeCells flat < 8 := by
  have h := theorem_A 3 8 (by decide) (by decide) (by decide) flat flat_arrangement
  have e : cellBound 3 8 = 8 := by decide +kernel
  rw [e] at h
  exact lt_of_le_of_ne h.1 fun k =>
    uniform_no ((h.2.mp k).uniform flat_arrangement.toChirotope)

/-! ### The definitions on small sign maps -/

/-- Two parallel points on a line through the origin. -/
abbrev pair : (Fin 1 → Fin 2) → SignType := fun _ => 1

theorem chirotope_yes : Chirotope pair :=
  ⟨⟨fun _ => 0,by decide⟩,fun _ i j h => (h (Subsingleton.elim i j)).elim,
    fun _ _ _ _ => by change (0:SignType) ≤ 1 * 1; decide⟩
theorem chirotope_no : ¬ Chirotope (fun _ : Fin 2 → Fin 3 => (1:SignType)) := fun h =>
  absurd (h.alternating (fun _ => 0) 0 1 (by decide)) (by decide)
theorem arrangement_no : ¬ Arrangement pair := by
  intro h
  obtain ⟨x,_,⟨a,ha⟩,⟨b,hb⟩⟩ := h.pairs 0 1 (by decide)
  rw [Subsingleton.elim b a,ha] at hb
  exact absurd hb (by decide)
theorem circuit_yes : circuit pair id 1 = -1 := by decide +kernel
theorem circuit_no : circuit pair id 0 ≠ -1 := by decide +kernel
theorem tope_yes : Tope pair (fun _ => 1) := by unfold Tope; decide +kernel
theorem tope_no : ¬ Tope pair (fun e => if e = 0 then 1 else -1) := by
  unfold Tope; decide +kernel
theorem complete_yes : Complete (fun _ : Fin 1 → Fin 1 => (1:SignType)) (fun _ => 1) := by
  unfold Complete Tope; decide +kernel
theorem complete_no : ¬ Complete pair (fun _ => 1) := by
  unfold Complete Tope; decide +kernel
theorem act_yes : act 1 (fun e => if e = 0 then -1 else 1) 1 pair (fun _ => 0) = -1 := by
  decide +kernel
theorem act_no : act 1 (fun e => if e = 0 then -1 else 1) 1 pair (fun _ => 1) ≠ -1 := by
  decide +kernel
theorem isomorphic_yes : Isomorphic pair (fun _ => -1) :=
  ⟨1,fun _ => 1,-1,by decide,by decide,by funext x; simp [act]⟩
theorem isomorphic_no : ¬ Isomorphic round simple := fun h => by
  have := h.completeCells
  rw [cells_yes] at this
  exact cells_no this.symm
theorem signs_yes : signs (normals 4 8 1) first = 0 :=
  (normals_flat 4 8 (by decide) first first_mono).trans (ite_eq_left fun _ => rfl)
theorem signs_no : signs (normals 4 8 0) first ≠ 0 :=
  (cyclic_yes.uniform arrangement_yes.toChirotope) _ first_mono.injective

/-- The sign of the difference of two of three points on a line. -/
abbrev line (x : Fin 2 → Fin 3) : SignType := SignType.sign ((x 1 : ℤ) - (x 0 : ℤ))

theorem deleteLast_yes : deleteLast line ![0,1] = 1 := by decide +kernel
theorem deleteLast_no : deleteLast line ![1,0] ≠ 1 := by decide +kernel
theorem quotientLast_yes : quotientLast line ![0] = 1 := by decide +kernel
theorem quotientLast_no : quotientLast (fun x => -line x) ![0] ≠ 1 := by decide +kernel
theorem minor_yes : minor line 1 1 ![0] = 1 := by decide +kernel
theorem minor_no : minor line 1 1 ![1] ≠ 1 := by decide +kernel

/-- Two independent vectors in the plane. -/
abbrev basis (x : Fin 2 → Fin 2) : SignType := SignType.sign ((x 1 : ℤ) - (x 0 : ℤ))

/-- A loop and a nonzero vector on a line. -/
abbrev loop (x : Fin 1 → Fin 2) : SignType := if x 0 = 0 then 0 else 1

/-! The deletion of an element of `line` has rank two, and that of `basis`, whose
elements are coloops, has rank one. The contraction of an element of `line` and of
the loop of `loop` both have rank one. -/

theorem deletionRank_yes : deletionRank basis 0 = 1 := by decide +kernel
theorem deletionRank_no : deletionRank line 1 ≠ 1 := by decide +kernel
theorem contractionRank_yes : contractionRank line 1 = 1 := by decide +kernel
theorem contractionRank_no : contractionRank loop 0 ≠ 0 := by decide +kernel
theorem deletion_yes : deletion line 1 (fun i => if i.val = 0 then 0 else 1) = 1 := by
  decide +kernel
theorem deletion_no : deletion line 1 (fun i => if i.val = 0 then 1 else 0) ≠ 1 := by
  decide +kernel
theorem deletion_coloop : deletion basis 1 (fun _ => 0) = 1 := by decide +kernel
theorem contraction_yes : contraction line 1 (fun _ => 0) = 1 := by decide +kernel
theorem contraction_no : contraction line 1 (fun _ => 1) ≠ 1 := by decide +kernel
theorem contraction_loop : contraction loop 0 (fun _ => 0) = 1 := by decide +kernel

/-- The sign of the difference of two of four points on a line. -/
abbrev four (x : Fin 2 → Fin 4) : SignType := SignType.sign ((x 1 : ℤ) - (x 0 : ℤ))

theorem inseparable_yes : Inseparable four 0 1 := by unfold Inseparable; decide +kernel
theorem inseparable_no : ¬ Inseparable four 0 2 := by unfold Inseparable; decide +kernel
theorem alternates_yes : Alternates line 1 (fun _ => 1) := by
  unfold Alternates StrictMono; decide +kernel
theorem alternates_no : ¬ Alternates line 1 (fun e => if e = 0 then -1 else 1) := by
  unfold Alternates StrictMono; decide +kernel

private instance {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : DecidablePred (Tope χ) :=
  fun T => by unfold Tope; infer_instance
private instance {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : DecidablePred (Complete χ) :=
  fun T => by unfold Complete; infer_instance

theorem doubleCells_yes : doubleCells basis 0 = 1 := by
  unfold doubleCells
  rw [Nat.card_eq_fintype_card]
  decide +kernel
theorem doubleCells_no : doubleCells pair 0 ≠ 1 := by
  unfold doubleCells
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-! ### The numbers and the bounds -/

theorem cellBound_yes : cellBound 3 8 = 8 := by decide +kernel
theorem cellBound_no : cellBound 5 9 ≠ 1 + 8 + 28 + 56 := by decide +kernel
theorem extremal_yes : Extremal 3 8 8 := fun χ h => by
  have := theorem_A 3 8 (by decide) (by decide) (by decide) χ h
  rwa [cellBound_yes] at this
theorem extremal_no : ¬ Extremal 3 8 9 := fun h => by
  have := (h round arrangement_yes).2.mpr cyclic_yes
  rw [cells_yes] at this
  exact absurd this (by decide)
theorem noncyclicBound_yes : NoncyclicBound 3 8 6 := finite_bounds.2.1
theorem simple_six : completeCells simple = 6 := by
  have hc := simple_arrangement.toChirotope
  have e := ((oneNegative_table hc uniform_yes).mp
    (simple_example 4 8 (by decide) (by decide)).2.2).number
  have k := (sharp_examples 4 8 7 le_rfl first_starts.1 (by decide)).2.2.1
  have c : cyclic 4 8 = 8 := by decide +kernel
  rw [cells_uniform (by decide) hc uniform_yes]
  omega
theorem noncyclicBound_no : ¬ NoncyclicBound 3 8 5 := fun h => by
  have := h simple simple_arrangement uniform_yes cyclic_no
  rw [simple_six] at this
  exact absurd this (by decide)

/-- Eleven hyperplanes in projective five-space with 176 complete cells. -/
theorem dimension_five_attained :
    Arrangement (signs (normals 6 11 0)) ∧ completeCells (signs (normals 6 11 0)) = 176 := by
  obtain ⟨a,b,_⟩ := cyclic_example 6 11 (by decide) (by decide)
  exact ⟨a,(cyclic_count 5 11 (by decide) (by decide) _ a b).2.trans (by decide +kernel)⟩

/-! ### Examples for the hypotheses

The theorems not listed here have no hypotheses. -/

theorem theorem_A_witness :
    ∃ (d : ℕ) (n : ℕ) (_ : 2 ≤ d) (_ : d ≤ 5) (_ : d + 1 ≤ n) (χ : (Fin (d + 1) → Fin n) →
      SignType) (_ : Arrangement χ), True :=
  ⟨3,8,by decide,by decide,by decide,flat,flat_arrangement,trivial⟩

theorem dimension_five_witness :
    ∃ (n : ℕ) (_ : 11 ≤ n) (χ : (Fin 6 → Fin n) → SignType) (_ : Arrangement χ), True :=
  ⟨11,le_rfl,signs (normals 6 11 0),dimension_five_attained.1,trivial⟩

theorem theorem_B_witness :
    ∃ (d : ℕ) (_ : 3 ≤ d) (_ : ∀ m ≥ 2 * d + 1, ∀ (ψ : (Fin (d - 1 + 1) → Fin m) → SignType),
      Arrangement ψ → Uniform ψ → completeCells ψ ≤ cellBound (d - 1) m) (_ : ∀ (ψ : (Fin (d +
      1) → Fin (2 * d + 1)) → SignType), Arrangement ψ → Uniform ψ → completeCells ψ ≤ cellBound
      d (2 * d + 1) ∧ (completeCells ψ = cellBound d (2 * d + 1) → Cyclic ψ)) (n : ℕ) (_ : 2 * d
      + 1 ≤ n) (χ : (Fin (d + 1) → Fin n) → SignType) (_ : Arrangement χ), True :=
  ⟨3,by decide,
    fun m hm ψ h _ => (theorem_A 2 m (by decide) (by decide) (by omega) ψ h).1,
    fun ψ h _ => have t := theorem_A 3 7 (by decide) (by decide) (by decide) ψ h
      ⟨t.1,t.2.mp⟩,
    8,by decide,flat,flat_arrangement,trivial⟩

theorem cyclic_count_witness :
    ∃ (d : ℕ) (n : ℕ) (_ : 2 ≤ d) (_ : d + 1 ≤ n) (χ : (Fin (d + 1) → Fin n) → SignType) (_ :
      Arrangement χ) (_ : Cyclic χ), True :=
  ⟨3,8,by decide,by decide,round,arrangement_yes,cyclic_yes,trivial⟩

theorem cyclic_exists_witness :
    ∃ (d : ℕ) (n : ℕ) (_ : 2 ≤ d) (_ : d + 1 ≤ n), True :=
  ⟨3,8,by decide,by decide,trivial⟩

theorem cyclic_unique_witness :
    ∃ (d : ℕ) (n : ℕ) (χ : (Fin (d + 1) → Fin n) → SignType) (ψ : (Fin (d + 1) → Fin n) →
      SignType) (_ : Arrangement χ) (_ : Arrangement ψ) (_ : Cyclic χ) (_ : Cyclic ψ), True :=
  ⟨3,8,round,round,arrangement_yes,arrangement_yes,cyclic_yes,cyclic_yes,trivial⟩

theorem cellBound_large_witness :
    ∃ (d : ℕ) (n : ℕ) (_ : 1 ≤ d) (_ : 2 * d + 1 ≤ n), True :=
  ⟨3,8,by decide,by decide,trivial⟩

theorem cellBound_pascal_witness :
    ∃ (d : ℕ) (k : ℕ) (_ : 3 ≤ d), True :=
  ⟨3,0,by decide,trivial⟩

theorem minors_chirotope_witness :
    ∃ (r : ℕ) (n : ℕ) (χ : (Fin r → Fin (n + 1)) → SignType) (_ : Chirotope χ) (e : Fin (n + 1)),
      True :=
  ⟨4,7,simple,simple_arrangement.toChirotope,0,trivial⟩

theorem recursion_witness :
    ∃ (r : ℕ) (n : ℕ) (_ : 1 ≤ n) (χ : (Fin r → Fin (n + 1)) → SignType) (_ : Chirotope χ)
      (_ : Uniform χ) (h : Fin (n + 1)), True :=
  ⟨4,7,by decide,simple,simple_arrangement.toChirotope,uniform_yes,0,trivial⟩

/-- The cyclic arrangement after a reorientation that makes it alternating. -/
private theorem alternating_example : ∃ χ : (Fin 4 → Fin 8) → SignType,
    Chirotope χ ∧ Uniform χ ∧ ∀ x, StrictMono x → χ x = 1 := by
  obtain ⟨χ,i,pos⟩ := cyclic_yes
  have h := i.chirotope arrangement_yes.toChirotope
  exact ⟨χ,h,positive_uniform h pos,pos⟩

theorem cyclic_order_witness :
    ∃ (r : ℕ) (n : ℕ) (χ : (Fin r → Fin (n + 1)) → SignType) (_ : 2 ≤ r) (_ : r + 2 ≤ n + 1) (_ :
      Chirotope χ) (ρ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → SignType) (_ : Alternates χ
      ρ w), True := by
  obtain ⟨ρ,w,alt⟩ := cyclic_alternates.mp cyclic_yes
  exact ⟨4,7,round,by decide,by decide,arrangement_yes.toChirotope,ρ,w,alt,trivial⟩

theorem glue_deletions_witness :
    ∃ (r : ℕ) (n : ℕ) (χ : (Fin r → Fin (n + 1)) → SignType) (_ : r + 4 ≤ n + 1) (_ : Chirotope χ)
      (_ : Uniform χ) (_ : ∀ (e : Fin (n + 1)), Cyclic (deletion χ e)), True := by
  obtain ⟨χ,h,u,pos⟩ := alternating_example
  refine ⟨4,7,χ,by decide,h,u,fun e => ?_,trivial⟩
  have up (x : Fin 4 → Fin 7) (hx : StrictMono x) : χ (e.succAbove ∘ x) = 1 :=
    pos _ ((Fin.strictMono_succAbove e).comp hx)
  refine deletion_cases (P := fun _ η => Cyclic η) (fun _ => ?_) fun _ _ z => ?_
  · refine ⟨_,⟨1,fun _ => 1,1,by decide,by decide,rfl⟩,fun x hx => ?_⟩
    simpa [act,minor_self] using up x hx
  · have := up _ (Fin.strictMono_castLE (by decide : 4 ≤ 7))
    rw [z] at this
    exact absurd this (by decide)

theorem glue_contractions_witness :
    ∃ (r : ℕ) (n : ℕ) (χ : (Fin r → Fin (n + 1)) → SignType) (_ : 4 ≤ r) (_ : Chirotope χ) (_ :
      Uniform χ) (_ : ∀ (e : Fin (n + 1)), Cyclic (contraction χ e)), True := by
  have h := cyclic_example 4 6 (by decide) (by decide)
  have c := h.1.toChirotope
  have u := h.2.1.uniform c
  refine ⟨4,5,signs (normals 4 6 0),le_rfl,c,u,fun e => ?_,trivial⟩
  refine low_corank_cyclic _ _ ?_ _ (contraction_chirotope c e) (contraction_uniform u e)
  unfold contractionRank
  split_ifs <;> decide

theorem noncyclic_step_witness :
    ∃ (d : ℕ) (n : ℕ) (_ : 3 ≤ d) (_ : d + 4 ≤ n) (χ : (Fin (d + 1) → Fin (n + 1)) → SignType)
      (_ : Arrangement χ) (_ : Uniform χ) (_ : ¬Cyclic χ), True :=
  ⟨3,7,by decide,by decide,simple,simple_arrangement,uniform_yes,cyclic_no,trivial⟩

theorem low_corank_cyclic_witness :
    ∃ (r : ℕ) (n : ℕ) (_ : n ≤ r + 2) (χ : (Fin r → Fin n) → SignType) (_ : Chirotope χ) (_ :
      Uniform χ), True :=
  have h := cyclic_example 4 5 (by decide) (by decide)
  ⟨4,5,by decide,signs (normals 4 5 0),h.1.toChirotope,h.2.1.uniform h.1.toChirotope,trivial⟩

theorem plane_cyclic_witness :
    ∃ (n : ℕ) (χ : (Fin 3 → Fin n) → SignType) (_ : Arrangement χ) (_ : Uniform χ) (_ : 0 <
      completeCells χ), True := by
  obtain ⟨a,b,_⟩ := cyclic_example 3 5 (by decide) (by decide)
  have k := cyclic_count 2 5 (by decide) (by decide) _ a b
  refine ⟨5,signs (normals 3 5 0),a,k.1,?_,trivial⟩
  rw [k.2]
  decide +kernel

theorem pattern_extends_witness :
    ∃ (r : ℕ) (n : ℕ) (χ : (Fin r → Fin n) → SignType) (_ : 3 ≤ r) (_ : Chirotope χ) (_ : ∀ (x :
      Fin r → Fin n), StrictMono x → χ x = 1) (z : Fin r → Fin n) (_ : Function.Injective z) (p
      : Fin r → SignType) (_ : ∀ (i : Fin r), p i ≠ 0), True := by
  obtain ⟨χ,h,_,pos⟩ := alternating_example
  exact ⟨4,8,χ,by decide,h,pos,first,first_mono.injective,fun _ => 1,by decide,trivial⟩

theorem nonsimple_lt_witness :
    ∃ (d : ℕ) (n : ℕ) (_ : 2 ≤ d) (_ : d + 1 ≤ n) (_ : ∀ (ψ : (Fin (d + 1) → Fin n) → SignType),
      Arrangement ψ → Uniform ψ → completeCells ψ ≤ cellBound d n ∧ (completeCells ψ = cellBound
      d n → Cyclic ψ)) (χ : (Fin (d + 1) → Fin n) → SignType) (_ : Chirotope χ) (_ : ¬Uniform
      χ), True :=
  ⟨3,8,by decide,by decide,
    fun ψ h _ => have t := theorem_A 3 8 (by decide) (by decide) (by decide) ψ h
      ⟨t.1,t.2.mp⟩,
    flat,flat_arrangement.toChirotope,uniform_no,trivial⟩

theorem signs_chirotope_witness :
    ∃ (r : ℕ) (n : ℕ) (v : Fin n → Fin r → ℝ) (_ : ∃ (x : Fin r → Fin n), signs v x ≠ 0), True :=
  ⟨4,8,normals 4 8 1,flat_arrangement.nonzero,trivial⟩

theorem tope_iff_point_witness :
    ∃ (r : ℕ) (n : ℕ) (v : Fin n → Fin r → ℝ) (_ : ∃ (x : Fin r → Fin n), signs v x ≠ 0) (T :
      Fin n → SignType), True :=
  ⟨4,8,normals 4 8 1,flat_arrangement.nonzero,fun _ => 1,trivial⟩

end RoudneffConjectureDim.Sanity
