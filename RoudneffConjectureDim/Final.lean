/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Restrict
public import RoudneffConjectureDim.Recursion
public import RoudneffConjectureDim.Gluing
public import RoudneffConjectureDim.Order

/-! # Complete cells of arrangements in projective dimensions two to five

The main theorems, in projective dimension `d`. An arrangement of `n`
pseudohyperplanes in projective `d`-space is a chirotope of rank `d+1` on `n`
elements without loops and parallel elements. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- The number `C_d(n)` of complete cells of the cyclic arrangement of
`n ≥ d+1` pseudohyperplanes in projective `d`-space. -/
def cellBound (d n : ℕ) : ℕ :=
  d.choose (n-d) + (d-1).choose (n-d-1) + ∑ i ∈ range (d-1), (n-1).choose i

/-- The number `b` bounds the complete cells of every arrangement of `n`
pseudohyperplanes in projective `d`-space, simple or not, and exactly the cyclic
arrangements attain it. -/
def Extremal (d n b : ℕ) : Prop :=
  ∀ χ : (Fin (d+1) → Fin n) → SignType, Arrangement χ →
    completeCells χ ≤ b ∧ (completeCells χ = b ↔ Cyclic χ)

/-- Every noncyclic simple arrangement of `n` pseudohyperplanes in projective
`d`-space has at most `b` complete cells. -/
def NoncyclicBound (d n b : ℕ) : Prop :=
  ∀ χ : (Fin (d+1) → Fin n) → SignType, Arrangement χ → Uniform χ → ¬ Cyclic χ →
    completeCells χ ≤ b

section
variable {d n : ℕ}

lemma cyclic_eq (hd : 2 ≤ d) (hn : d+1 ≤ n) : cyclic (d+1) n = cellBound d n := by
  have a : d+1-2 = d-1 := by omega
  have b : n-(d+1)+1 = n-d := by omega
  have c : n-(d+1) = n-d-1 := by omega
  rw [cyclic,b,c,a,front_sum,cellBound,Nat.add_sub_cancel]
  congr 1
  omega

lemma extremal_iff (hd : 2 ≤ d) (hn : d+1 ≤ n) : Conjecture (d+1) n ↔
    Extremal d n (cellBound d n) := by
  simp only [Conjecture,Extremal,cyclic_eq hd hn,Nat.cast_le,Nat.cast_inj]

/-- **Theorem A.** For `2 ≤ d ≤ 5` and `n ≥ d+1`, every arrangement of `n`
pseudohyperplanes in projective `d`-space, simple or not, has at most `C_d(n)`
complete cells, with equality only for the cyclic arrangement. -/
theorem theorem_A (d n : ℕ) (hd : 2 ≤ d) (h₅ : d ≤ 5) (hn : d+1 ≤ n)
    (χ : (Fin (d+1) → Fin n) → SignType) (h : Arrangement χ) :
    completeCells χ ≤ cellBound d n ∧ (completeCells χ = cellBound d n ↔ Cyclic χ) :=
  (extremal_iff hd hn).mp (conjecture_six (d+1) n (by omega) (by omega) hn) χ h

/-- For `d ≥ 1` and `n ≥ 2d+1` the first two terms of `C_d(n)` vanish. -/
theorem cellBound_large (d n : ℕ) (hd : 1 ≤ d) (hn : 2*d+1 ≤ n) :
    cellBound d n = ∑ i ∈ range (d-1), (n-1).choose i := by
  rw [cellBound,Nat.choose_eq_zero_of_lt (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- The conjectured bound in dimension five for `n ≥ 11`, with its equality case. -/
theorem dimension_five (n : ℕ) (hn : 11 ≤ n) (χ : (Fin 6 → Fin n) → SignType)
    (h : Arrangement χ) :
    completeCells χ ≤ 1 + (n-1) + (n-1).choose 2 + (n-1).choose 3 ∧
    (completeCells χ = 1 + (n-1) + (n-1).choose 2 + (n-1).choose 3 ↔ Cyclic χ) := by
  have e : cellBound 5 n = 1 + (n-1) + (n-1).choose 2 + (n-1).choose 3 := by
    rw [cellBound_large 5 n (by decide) hn]
    simp [sum_range_succ]
  rw [← e]
  exact theorem_A 5 n (by decide) le_rfl (by omega) χ h

/-- The bound in dimension five for all `n ≥ 6`, and its values at 9, 10, 11. -/
theorem dimension_five_small :
    (∀ n ≥ 6, ∀ χ : (Fin 6 → Fin n) → SignType, Arrangement χ →
      completeCells χ ≤ cellBound 5 n) ∧
    cellBound 5 9 = 102 ∧ cellBound 5 10 = 132 ∧ cellBound 5 11 = 176 :=
  ⟨fun n hn χ h => (theorem_A 5 n (by decide) le_rfl hn χ h).1,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- **Theorem B.** Let `d ≥ 3`. Suppose simple arrangements of `m ≥ 2d+1`
pseudohyperplanes in dimension `d-1` satisfy the bound, and simple arrangements
of `2d+1` pseudohyperplanes in dimension `d` satisfy the bound with equality only
for the cyclic one. Then for `n ≥ 2d+1` every arrangement in dimension `d`,
simple or not, satisfies the bound with equality only for the cyclic one. -/
theorem theorem_B (d : ℕ) (hd : 3 ≤ d)
    (one : ∀ m ≥ 2*d+1, ∀ ψ : (Fin (d-1+1) → Fin m) → SignType,
      Arrangement ψ → Uniform ψ → completeCells ψ ≤ cellBound (d-1) m)
    (two : ∀ ψ : (Fin (d+1) → Fin (2*d+1)) → SignType, Arrangement ψ → Uniform ψ →
      completeCells ψ ≤ cellBound d (2*d+1) ∧
        (completeCells ψ = cellBound d (2*d+1) → Cyclic ψ))
    (n : ℕ) (hn : 2*d+1 ≤ n) : Extremal d n (cellBound d n) := by
  refine (extremal_iff (by omega) (by omega)).mp (restriction hd (fun m hm => ?_) ?_ n hn)
  · obtain ⟨c,rfl⟩ : ∃ c, d = c+1 := ⟨d-1,by omega⟩
    intro ψ h hu
    rw [cyclic_eq (by omega) (by omega)]
    exact_mod_cast one m hm ψ h hu
  · intro ψ h hu
    rw [cyclic_eq (by omega) (by omega)]
    exact_mod_cast two ψ h hu

/-- The conjecture for all `n ≥ d+1 ≥ 3` is equivalent to its cases with
`n ≤ 2d+1`. -/
theorem small_cases_suffice :
    (∀ d n, 2 ≤ d → d+1 ≤ n → Extremal d n (cellBound d n)) ↔
      ∀ d n, 2 ≤ d → d+1 ≤ n → n ≤ 2*d+1 → Extremal d n (cellBound d n) := by
  have a : (∀ d n, 2 ≤ d → d+1 ≤ n → Extremal d n (cellBound d n)) ↔
      ∀ d n, 2 ≤ d → d+1 ≤ n → Conjecture (d+1) n :=
    forall₄_congr fun d n hd hn => (extremal_iff hd hn).symm
  have b : (∀ d n, 2 ≤ d → d+1 ≤ n → n ≤ 2*d+1 → Extremal d n (cellBound d n)) ↔
      ∀ d n, 2 ≤ d → d+1 ≤ n → n ≤ 2*d+1 → Conjecture (d+1) n :=
    forall₄_congr fun d n hd hn => imp_congr_right fun _ => (extremal_iff hd hn).symm
  rw [a,b]
  exact restriction_iff

/-- For `d ≥ 2` every cyclic arrangement is simple and has exactly `C_d(n)`
complete cells. -/
theorem cyclic_count (d n : ℕ) (hd : 2 ≤ d) (hn : d+1 ≤ n)
    (χ : (Fin (d+1) → Fin n) → SignType) (h : Arrangement χ) (k : Cyclic χ) :
    Uniform χ ∧ completeCells χ = cellBound d n := by
  refine ⟨k.uniform h.toChirotope,?_⟩
  have := cyclic_cells (by omega) h.toChirotope k
  rw [cyclic_eq hd hn] at this
  exact_mod_cast this

/-- For `d ≥ 2` and every `n ≥ d+1` some hyperplanes in real projective `d`-space form a
cyclic arrangement. -/
theorem cyclic_exists (d n : ℕ) (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ v : Fin n → Fin (d+1) → ℝ, Arrangement (signs v) ∧ Cyclic (signs v) := by
  obtain ⟨a,b,_⟩ := cyclic_example (d+1) n (by omega) hn
  exact ⟨_,a,b⟩

lemma chirotope_ext {r : ℕ} {χ ψ : (Fin r → Fin n) → SignType} (h : Chirotope χ)
    (k : Chirotope ψ) (uχ : Uniform χ) (uψ : Uniform ψ)
    (e : ∀ x, StrictMono x → χ x = ψ x) : χ = ψ := by
  ext1 x
  by_cases hx : Function.Injective x
  · have m := (Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective)
    have a := (perm_bit h.alternating x (uχ x hx) (Tuple.sort x)).2
    have b := (perm_bit k.alternating x (uψ x hx) (Tuple.sort x)).2
    rw [e _ m,b] at a
    exact ((bit_inj (uψ x hx) (uχ x hx)).mp (add_right_cancel a)).symm
  · rw [repeat_zero h.alternating hx,repeat_zero k.alternating hx]

/-- Any two cyclic arrangements of the same size and dimension are isomorphic. -/
theorem cyclic_unique (d n : ℕ) (χ ψ : (Fin (d+1) → Fin n) → SignType)
    (h : Arrangement χ) (h' : Arrangement ψ) (k : Cyclic χ) (k' : Cyclic ψ) :
    Isomorphic χ ψ := by
  have c := h.toChirotope
  have c' := h'.toChirotope
  have u := k.uniform c
  have u' := k'.uniform c'
  obtain ⟨ξ,iso,e⟩ := (sim_table c u (table ψ)).mp
    (((cyclic_table c' u').mp k').symm.trans ((cyclic_table c u).mp k))
  have uξ := iso.uniform u
  have : ξ = ψ := chirotope_ext (iso.chirotope c) c' uξ u' fun x hx => by
    rw [(table_eq_iff uξ _).mp e x hx,← (table_eq_iff u' (table ψ)).mp (fun _ _ _ => rfl) x hx]
  exact this ▸ iso

/-- A strict drop for nonuniform oriented matroids, which may have loops and parallel
elements. Let `d ≥ 2` and `n ≥ d+1`. If simple arrangements of `n` pseudohyperplanes
in dimension `d` satisfy the bound with equality only for the cyclic one, every
nonuniform oriented matroid of rank `d+1` on `n` elements has fewer than `C_d(n)`
complete cells. -/
theorem nonsimple_lt (d n : ℕ) (hd : 2 ≤ d) (hn : d+1 ≤ n)
    (simple : ∀ ψ : (Fin (d+1) → Fin n) → SignType, Arrangement ψ → Uniform ψ →
      completeCells ψ ≤ cellBound d n ∧ (completeCells ψ = cellBound d n → Cyclic ψ))
    (χ : (Fin (d+1) → Fin n) → SignType) (h : Chirotope χ) (hu : ¬ Uniform χ) :
    completeCells χ < cellBound d n := by
  obtain ⟨η,hη,uη,ext,sub⟩ := uniform_perturbation h
  have b := simple η (uniform_arrangement (by omega) hn hη uη) uη
  by_cases k : Cyclic η
  · have := nonuniform_loss (by omega) h hu hη k ext sub
    rw [cyclic_eq hd hn] at this
    push_cast at this
    omega
  · have := cells_mono (by omega) sub
    have := mt b.2 k
    omega

/-- For `d ≥ 3` the numbers `C_d(n)` satisfy Pascal's rule up to two binomial
coefficients, which vanish for `n ≥ 2d+2`. Here `k = n-d-2`. -/
theorem cellBound_pascal (d k : ℕ) (hd : 3 ≤ d) :
    cellBound d (d+1+k) + cellBound (d-1) (d+1+k) =
      cellBound d (d+2+k) + (d-1).choose k + if k = 0 then 0 else (d-2).choose (k-1) := by
  obtain ⟨c,rfl⟩ : ∃ c, d = c+3 := ⟨d-3,by omega⟩
  have s : ∑ i ∈ range (c+2), (c+3+1+k).choose i =
      ∑ i ∈ range (c+2), (c+3+k).choose i + ∑ i ∈ range (c+1), (c+3+k).choose i := by
    rw [sum_range_succ',sum_range_succ' _ (c+1),
      show c+3+1+k = c+3+k+1 by omega]
    simp only [Nat.choose_succ_succ',sum_add_distrib,Nat.choose_zero_right]
    omega
  simp only [cellBound,show c+3-1 = c+2 by omega,show c+2-1 = c+1 by omega,
    show c+3-2 = c+1 by omega,show c+3+1+k-1 = c+3+k by omega,
    show c+3+2+k-1 = c+3+1+k by omega,show c+3+1+k-(c+3) = k+1 by omega,
    show c+3+1+k-(c+2) = k+2 by omega,show c+3+2+k-(c+3) = k+2 by omega,s,
    show k+1-1 = k by omega,show k+2-1 = k+1 by omega]
  cases k with
  | zero => simp [Nat.choose_succ_succ]; omega
  | succ k => simp [Nat.choose_succ_succ]; omega

/-- The deletion and the contraction of an oriented matroid at any element are
oriented matroids, and they are uniform if it is. -/
theorem minors_chirotope (r n : ℕ) (χ : (Fin r → Fin (n+1)) → SignType)
    (h : Chirotope χ) (e : Fin (n+1)) :
    Chirotope (deletion χ e) ∧ Chirotope (contraction χ e) ∧
      (Uniform χ → Uniform (deletion χ e) ∧ Uniform (contraction χ e)) :=
  ⟨deletion_chirotope h e,contraction_chirotope h e,
    fun hu => ⟨deletion_uniform hu e,contraction_uniform hu e⟩⟩

/-- The recursion for a uniform oriented matroid of any rank on at least two
elements, and any element `h`: the complete cells are at most those of the
deletion `M\h` plus `two(h)`, and `two(h)` is at most the number of complete
cells of the contraction `M/h`. -/
theorem recursion (r n : ℕ) (hn : 1 ≤ n) (χ : (Fin r → Fin (n+1)) → SignType)
    (_h : Chirotope χ) (_hu : Uniform χ) (h : Fin (n+1)) :
    completeCells χ ≤ completeCells (deletion χ h) + doubleCells χ h ∧
      doubleCells χ h ≤ completeCells (contraction χ h) :=
  double_bounds hn χ h

/-- For `d ≥ 3` a noncyclic simple arrangement of at least `d+5`
pseudohyperplanes has at most `C_d - (d-1)` complete cells, or after relabelling
both the deletion and the contraction at the last one are noncyclic. -/
theorem noncyclic_step (d n : ℕ) (hd : 3 ≤ d) (hn : d+4 ≤ n)
    (χ : (Fin (d+1) → Fin (n+1)) → SignType) (h : Arrangement χ) (hu : Uniform χ)
    (nc : ¬ Cyclic χ) : completeCells χ + (d-1) ≤ cellBound d (n+1) ∨
      ∃ ξ, Isomorphic χ ξ ∧ ¬ Cyclic (deleteLast ξ) ∧ ¬ Cyclic (quotientLast ξ) := by
  refine (noncyclic_minors hd hn χ h.toChirotope hu nc).imp_left fun b => ?_
  rw [cyclic_eq (by omega) (by omega)] at b
  omega

/-- A uniform oriented matroid of any rank `r` on at most `r+2` elements is cyclic. -/
theorem low_corank_cyclic (r n : ℕ) (hn : n ≤ r+2) (χ : (Fin r → Fin n) → SignType)
    (h : Chirotope χ) (hu : Uniform χ) : Cyclic χ := by
  by_cases hr : 3 ≤ r
  · exact (cyclic_iff hr h hu).mpr (corank_two hr h.le hn (table_gp h hu))
  exact cyclic_low_rank (by omega) h hu

/-- A simple arrangement of pseudolines with a complete cell is cyclic. -/
theorem plane_cyclic (n : ℕ) (χ : (Fin 3 → Fin n) → SignType) (h : Arrangement χ)
    (hu : Uniform χ) (pos : 0 < completeCells χ) : Cyclic χ := by
  have hc := h.toChirotope
  refine (cyclic_iff le_rfl hc hu).mpr fun nc => ?_
  rw [cells_uniform le_rfl hc hu,number,no_rank_three n _ hc.le nc] at pos
  simp at pos

lemma noncyclicBound_of {b : ℕ} (hd : 2 ≤ d)
    (h : ∀ χ, UniformGP (range n) (d+1) χ → Noncyclic (range n) (d+1) χ →
      number (d+1) n χ ≤ b) : NoncyclicBound d n b := by
  intro χ a hu nc
  have hc := a.toChirotope
  rw [cells_uniform (by omega) hc hu]
  exact h _ (table_gp hc hu) (not_not.mp (mt (cyclic_iff (by omega) hc hu).mpr nc))

lemma four_bound (n : ℕ) (hn : 7 ≤ n) (c : ℕ) (e : cyclic 4 n = c+2) (g : gap 4 n = 2)
    (χ : Finset ℕ → ZMod 2) (gp : UniformGP (range n) 4 χ) (nc : Noncyclic (range n) 4 χ) :
    number 4 n χ ≤ c := by
  have := deficit (by decide) (by decide) hn gp nc
  omega

/-- Bounds for noncyclic simple arrangements of 7 to 9 pseudohyperplanes in dimension
three, of 8 to 10 in dimension four and of 9 to 11 in dimension five. -/
theorem finite_bounds :
    NoncyclicBound 3 7 5 ∧ NoncyclicBound 3 8 6 ∧ NoncyclicBound 3 9 7 ∧
    NoncyclicBound 4 8 28 ∧ NoncyclicBound 4 9 34 ∧ NoncyclicBound 4 10 43 ∧
    NoncyclicBound 5 9 98 ∧ NoncyclicBound 5 10 131 ∧ NoncyclicBound 5 11 174 :=
  ⟨noncyclicBound_of (by decide)
      (four_bound 7 (by decide) 5 (by decide +kernel) (by decide +kernel)),
    noncyclicBound_of (by decide)
      (four_bound 8 (by decide) 6 (by decide +kernel) (by decide +kernel)),
    noncyclicBound_of (by decide)
      (four_bound 9 (by decide) 7 (by decide +kernel) (by decide +kernel)),
    noncyclicBound_of (by decide) fun _ => five_eight,
    noncyclicBound_of (by decide) fun _ => five_nine,
    noncyclicBound_of (by decide) fun _ => five_ten,
    noncyclicBound_of (by decide) fun _ => six_nine,
    noncyclicBound_of (by decide) fun _ => six_ten,
    noncyclicBound_of (by decide) fun _ => six_eleven⟩

end
end RoudneffConjectureDim
