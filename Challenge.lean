/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Real.Basic

/-! # Roudneff's conjecture in dimensions two to five: statements

An arrangement of `n` pseudohyperplanes in projective `d`-space is given by a
chirotope of rank `d+1` on `n` elements, without loops or parallel elements. The
theorem names are those of the proofs imported by `Solution.lean`. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- A chirotope of rank `r` on `n` elements: a nonzero alternating sign map
satisfying the exchange form of the Grassmann–Plücker relations
(Björner, Las Vergnas, Sturmfels, White, Ziegler, Definition 3.5.3). -/
structure Chirotope {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Prop where
  nonzero : ∃ x, χ x ≠ 0
  alternating : ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x
  exchange : ∀ x y p,
    (∀ i, 0 ≤ χ (Function.update x p (y i)) * χ (Function.update y i (x p))) →
      0 ≤ χ x * χ y

/-- An arrangement of `n` pseudohyperplanes in projective `(r-1)`-space, for
`r ≥ 1`: an oriented matroid in which any two distinct elements lie in a common
basis, so there are no loops and no parallel or antiparallel pairs. -/
structure Arrangement {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Prop
    extends Chirotope χ where
  pairs : ∀ i j, i ≠ j → ∃ x, χ x ≠ 0 ∧ i ∈ Set.range x ∧ j ∈ Set.range x

/-- Every set of `r` elements is a basis; these are the simple arrangements. -/
def Uniform {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Prop :=
  ∀ x, Function.Injective x → χ x ≠ 0

/-- The signed dependence of an `(r+1)`-tuple. Its nonzero values are the
signed circuits, up to a global sign. If the tuple repeats an element and is not
zero, it has two nonzero values, which are opposite and belong to that element, so
it adds no condition on topes. -/
def circuit {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (f : Fin (r+1) → Fin n)
    (i : Fin (r+1)) : SignType := (-1)^(i:ℕ) * χ (f ∘ i.succAbove)

/-- Full sign vectors which both agree and disagree with every signed circuit. -/
def Tope {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (T : Fin n → SignType) : Prop :=
  (∀ e, T e ≠ 0) ∧ ∀ f : Fin (r+1) → Fin n, (∃ i, circuit χ f i ≠ 0) →
    (∃ i, T (f i) * circuit χ f i = 1) ∧ ∃ i, T (f i) * circuit χ f i = -1

/-- A tope all of whose single coordinate reversals are topes. -/
def Complete {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (T : Fin n → SignType) : Prop :=
  Tope χ T ∧ ∀ e, Tope χ (Function.update T e (-T e))

/-- Complete projective cells: half the number of complete topes, rounded down.
For `n ≥ 1` this counts the complete topes up to antipody. -/
noncomputable def completeCells {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : ℕ :=
  Nat.card {T // Complete χ T} / 2

/-- Relabelling, reorientation and a global sign. -/
def act {r n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → SignType) (c : SignType)
    (χ : (Fin r → Fin n) → SignType) (x : Fin r → Fin n) : SignType :=
  c * (∏ i, u (x i)) * χ (σ ∘ x)

/-- Two arrangements agree up to relabelling, reorientation and global sign. -/
def Isomorphic {r n : ℕ} (χ η : (Fin r → Fin n) → SignType) : Prop :=
  ∃ σ u c, (∀ e, u e ≠ 0) ∧ c ≠ 0 ∧ η = act σ u c χ

/-- After some relabelling, reorientation and choice of global sign, `χ` takes the
value `+1` on every strictly increasing `r`-tuple of labels. -/
def Cyclic {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Prop :=
  ∃ η, Isomorphic χ η ∧ ∀ x, StrictMono x → η x = 1

/-- The determinant signs of `n` real normal vectors. They form a chirotope when the
vectors span the space. -/
noncomputable def signs {r n : ℕ} (v : Fin n → Fin r → ℝ) (x : Fin r → Fin n) : SignType :=
  SignType.sign (Matrix.det (Matrix.of fun i => v (x i)))

section
variable {r n : ℕ}

/-- Restriction to all but the last element. This is the deletion of the last
element when that element is not a coloop, as in a uniform oriented matroid with
`r ≤ n`. The deletion in general is `deletion`. -/
def deleteLast (χ : (Fin r → Fin (n+1)) → SignType) (x : Fin r → Fin n) : SignType :=
  χ (Fin.castSucc ∘ x)

/-- Contraction of the last element, when that element is not a loop. The
contraction in general is `contraction`. -/
def quotientLast (χ : (Fin (r+1) → Fin (n+1)) → SignType) (x : Fin r → Fin n) : SignType :=
  χ (Fin.snoc (α := fun _ => Fin (n+1)) (Fin.castSucc ∘ x) (Fin.last n))

/-- Restriction to the elements other than `h`, with rank `k` in place of `r`.
If `k < r`, the last `r-k` entries of the basis are filled with `h`. -/
def minor (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) (k : ℕ)
    (x : Fin k → Fin n) : SignType :=
  χ fun i => if hi : i.val < k then h.succAbove (x ⟨i,hi⟩) else h

/-- The rank of `M\h`. It is `r` if some basis avoids `h`, and `r-1` if `h` is
a coloop, that is, if every basis contains `h`. -/
def deletionRank (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) : ℕ :=
  if ∃ x : Fin r → Fin n, χ (h.succAbove ∘ x) ≠ 0 then r else r-1

/-- The rank of `M/h`. It is `r-1` if some basis contains `h`, and `r` if `h` is
a loop, that is, if no basis contains `h`. -/
def contractionRank (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) : ℕ :=
  if ∃ x : Fin r → Fin (n+1), (∃ i, x i = h) ∧ χ x ≠ 0 then r-1 else r

/-- The deletion `M\h`, for every element `h`. If `h` is not a coloop, it is the
restriction of `χ`. If `h` is a coloop, it is `x ↦ χ (x,h)`, of rank `r-1`. -/
def deletion (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) :
    (Fin (deletionRank χ h) → Fin n) → SignType :=
  minor χ h (deletionRank χ h)

/-- The contraction `M/h`, for every element `h`. If `h` is not a loop, it is
`x ↦ χ (x,h)`, of rank `r-1`. If `h` is a loop, it is the restriction of `χ`. -/
def contraction (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) :
    (Fin (contractionRank χ h) → Fin n) → SignType :=
  minor χ h (contractionRank χ h)

/-- The number `two(h)`: half the number of complete topes of the deletion of `h`
for which both extensions to `h` are complete, rounded down. For `n ≥ 1`, that is,
if `h` is not the only element, this counts these topes up to antipody. -/
noncomputable def doubleCells (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) : ℕ :=
  Nat.card {T : Fin n → SignType // Complete (deletion χ h) T ∧
    Complete χ (Fin.insertNth (α := fun _ => SignType) h 1 T) ∧
    Complete χ (Fin.insertNth (α := fun _ => SignType) h (-1) T)} / 2

end

/-- Two distinct elements are inseparable if the product of their signs is the same
in every signed circuit containing both. -/
def Inseparable {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (e f : Fin n) : Prop :=
  ∃ s : SignType, ∀ (g : Fin (r+1) → Fin n) i j, g i = e → g j = f →
    circuit χ g i ≠ 0 → circuit χ g j ≠ 0 → circuit χ g i * circuit χ g j = s

/-- All `u i` are nonzero, and reversing the elements `σ i` with `u i = -1` makes `χ`,
up to a global sign, alternating in the linear order `σ 0, σ 1, …`: it takes the value
`+1` on every `r`-tuple of labels that is strictly increasing in this order. -/
def Alternates {r n : ℕ} (χ : (Fin r → Fin n) → SignType) (σ : Equiv.Perm (Fin n))
    (u : Fin n → SignType) : Prop :=
  (∀ e, u e ≠ 0) ∧ ∃ c : SignType, c ≠ 0 ∧ ∀ x, StrictMono x → act σ u c χ x = 1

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

/-- **Theorem A.** For `2 ≤ d ≤ 5` and `n ≥ d+1`, every arrangement of `n`
pseudohyperplanes in projective `d`-space, simple or not, has at most `C_d(n)`
complete cells, with equality only for the cyclic arrangement. -/
theorem theorem_A (d n : ℕ) (hd : 2 ≤ d) (h₅ : d ≤ 5) (hn : d+1 ≤ n)
    (χ : (Fin (d+1) → Fin n) → SignType) (h : Arrangement χ) :
    completeCells χ ≤ cellBound d n ∧ (completeCells χ = cellBound d n ↔ Cyclic χ) := by
  sorry

/-- The conjectured bound in dimension five for `n ≥ 11`, with its equality case. -/
theorem dimension_five (n : ℕ) (hn : 11 ≤ n) (χ : (Fin 6 → Fin n) → SignType)
    (h : Arrangement χ) :
    completeCells χ ≤ 1 + (n-1) + (n-1).choose 2 + (n-1).choose 3 ∧
    (completeCells χ = 1 + (n-1) + (n-1).choose 2 + (n-1).choose 3 ↔ Cyclic χ) := by
  sorry

/-- The bound in dimension five for all `n ≥ 6`, and its values at 9, 10, 11. -/
theorem dimension_five_small :
    (∀ n ≥ 6, ∀ χ : (Fin 6 → Fin n) → SignType, Arrangement χ →
      completeCells χ ≤ cellBound 5 n) ∧
    cellBound 5 9 = 102 ∧ cellBound 5 10 = 132 ∧ cellBound 5 11 = 176 := by
  sorry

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
  sorry

/-- The conjecture for all `n ≥ d+1 ≥ 3` is equivalent to its cases with
`n ≤ 2d+1`. -/
theorem small_cases_suffice :
    (∀ d n, 2 ≤ d → d+1 ≤ n → Extremal d n (cellBound d n)) ↔
      ∀ d n, 2 ≤ d → d+1 ≤ n → n ≤ 2*d+1 → Extremal d n (cellBound d n) := by
  sorry

/-- For `d ≥ 2` every cyclic arrangement is simple and has exactly `C_d(n)`
complete cells. -/
theorem cyclic_count (d n : ℕ) (hd : 2 ≤ d) (hn : d+1 ≤ n)
    (χ : (Fin (d+1) → Fin n) → SignType) (h : Arrangement χ) (k : Cyclic χ) :
    Uniform χ ∧ completeCells χ = cellBound d n := by
  sorry

/-- For `d ≥ 2` and every `n ≥ d+1` some hyperplanes in real projective `d`-space form a
cyclic arrangement. -/
theorem cyclic_exists (d n : ℕ) (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ v : Fin n → Fin (d+1) → ℝ, Arrangement (signs v) ∧ Cyclic (signs v) := by
  sorry

/-- Any two cyclic arrangements of the same size and dimension are isomorphic. -/
theorem cyclic_unique (d n : ℕ) (χ ψ : (Fin (d+1) → Fin n) → SignType)
    (h : Arrangement χ) (h' : Arrangement ψ) (k : Cyclic χ) (k' : Cyclic ψ) :
    Isomorphic χ ψ := by
  sorry

/-- For `d ≥ 1` and `n ≥ 2d+1` the first two terms of `C_d(n)` vanish. -/
theorem cellBound_large (d n : ℕ) (hd : 1 ≤ d) (hn : 2*d+1 ≤ n) :
    cellBound d n = ∑ i ∈ range (d-1), (n-1).choose i := by
  sorry

/-- For `d ≥ 3` the numbers `C_d(n)` satisfy Pascal's rule up to two binomial
coefficients, which vanish for `n ≥ 2d+2`. Here `k = n-d-2`. -/
theorem cellBound_pascal (d k : ℕ) (hd : 3 ≤ d) :
    cellBound d (d+1+k) + cellBound (d-1) (d+1+k) =
      cellBound d (d+2+k) + (d-1).choose k + if k = 0 then 0 else (d-2).choose (k-1) := by
  sorry

/-- The deletion and the contraction of an oriented matroid at any element are
oriented matroids, and they are uniform if it is. -/
theorem minors_chirotope (r n : ℕ) (χ : (Fin r → Fin (n+1)) → SignType)
    (h : Chirotope χ) (e : Fin (n+1)) :
    Chirotope (deletion χ e) ∧ Chirotope (contraction χ e) ∧
      (Uniform χ → Uniform (deletion χ e) ∧ Uniform (contraction χ e)) := by
  sorry

/-- The recursion for a uniform oriented matroid of any rank on at least two
elements, and any element `h`: the complete cells are at most those of the
deletion `M\h` plus `two(h)`, and `two(h)` is at most the number of complete
cells of the contraction `M/h`. -/
theorem recursion (r n : ℕ) (hn : 1 ≤ n) (χ : (Fin r → Fin (n+1)) → SignType)
    (_h : Chirotope χ) (_hu : Uniform χ) (h : Fin (n+1)) :
    completeCells χ ≤ completeCells (deletion χ h) + doubleCells χ h ∧
      doubleCells χ h ≤ completeCells (contraction χ h) := by
  sorry

/-- **The cyclic order.** Let `χ` have rank `r ≥ 2` on at least `r+2` elements,
and let a reorientation of it be alternating in the order `ρ`. Then the
inseparable pairs are the neighbours in the cyclic order `ρ`; the orders in which
some reorientation is alternating are the rotations and reflections of `ρ`; and
for each of them the reorientation is unique up to reversing all elements. -/
theorem cyclic_order {r n : ℕ} {χ : (Fin r → Fin (n+1)) → SignType} (hr : 2 ≤ r) (hn : r+2 ≤ n+1)
    (h : Chirotope χ) (ρ : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → SignType)
    (alt : Alternates χ ρ w) :
    (∀ e f, e ≠ f → (Inseparable χ (ρ e) (ρ f) ↔ f = e+1 ∨ e = f+1)) ∧
    (∀ σ : Equiv.Perm (Fin (n+1)), (∃ u, Alternates χ σ u) ↔
      ∃ k, (∀ i, σ i = ρ (k+i)) ∨ ∀ i, σ i = ρ (k-i)) ∧
    ∀ σ u v, Alternates χ σ u → Alternates χ σ v → v = u ∨ v = -u := by
  sorry

/-- **Gluing deletions.** A uniform oriented matroid of any rank `r` on at least
`r+4` elements is cyclic if all its deletions are. -/
theorem glue_deletions {r n : ℕ} {χ : (Fin r → Fin (n+1)) → SignType} (hn : r+4 ≤ n+1)
    (c : Chirotope χ) (hu : Uniform χ) (h : ∀ e, Cyclic (deletion χ e)) : Cyclic χ := by
  sorry

/-- **Gluing contractions.** A uniform oriented matroid of rank at least four is
cyclic if all its contractions are. -/
theorem glue_contractions {r n : ℕ} {χ : (Fin r → Fin (n+1)) → SignType} (hr : 4 ≤ r)
    (c : Chirotope χ) (hu : Uniform χ) (h : ∀ e, Cyclic (contraction χ e)) : Cyclic χ := by
  sorry

/-- For `d ≥ 3` a noncyclic simple arrangement of at least `d+5`
pseudohyperplanes has at most `C_d - (d-1)` complete cells, or after relabelling
both the deletion and the contraction at the last one are noncyclic. -/
theorem noncyclic_step (d n : ℕ) (hd : 3 ≤ d) (hn : d+4 ≤ n)
    (χ : (Fin (d+1) → Fin (n+1)) → SignType) (h : Arrangement χ) (hu : Uniform χ)
    (nc : ¬ Cyclic χ) : completeCells χ + (d-1) ≤ cellBound d (n+1) ∨
      ∃ ξ, Isomorphic χ ξ ∧ ¬ Cyclic (deleteLast ξ) ∧ ¬ Cyclic (quotientLast ξ) := by
  sorry

/-- A uniform oriented matroid of any rank `r` on at most `r+2` elements is cyclic. -/
theorem low_corank_cyclic (r n : ℕ) (hn : n ≤ r+2) (χ : (Fin r → Fin n) → SignType)
    (h : Chirotope χ) (hu : Uniform χ) : Cyclic χ := by
  sorry

/-- A simple arrangement of pseudolines with a complete cell is cyclic. -/
theorem plane_cyclic (n : ℕ) (χ : (Fin 3 → Fin n) → SignType) (h : Arrangement χ)
    (hu : Uniform χ) (pos : 0 < completeCells χ) : Cyclic χ := by
  sorry

/-- **Sign patterns.** In the alternating oriented matroid of rank `r ≥ 3` every
pattern of nonzero signs on `r` distinct elements is the restriction of a complete
tope, or of a complete tope with one element reversed. -/
theorem pattern_extends {r n : ℕ} {χ : (Fin r → Fin n) → SignType} (hr : 3 ≤ r)
    (h : Chirotope χ) (pos : ∀ x, StrictMono x → χ x = 1)
    (z : Fin r → Fin n) (hz : Function.Injective z) (p : Fin r → SignType) (hp : ∀ i, p i ≠ 0) :
    ∃ T, Complete χ T ∧ ((∀ i, T (z i) = p i) ∨
      ∃ e, ∀ i, Function.update T e (-T e) (z i) = p i) := by
  sorry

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
  sorry

/-- Bounds for noncyclic simple arrangements of 7 to 9 pseudohyperplanes in dimension
three, of 8 to 10 in dimension four and of 9 to 11 in dimension five. -/
theorem finite_bounds :
    NoncyclicBound 3 7 5 ∧ NoncyclicBound 3 8 6 ∧ NoncyclicBound 3 9 7 ∧
    NoncyclicBound 4 8 28 ∧ NoncyclicBound 4 9 34 ∧ NoncyclicBound 4 10 43 ∧
    NoncyclicBound 5 9 98 ∧ NoncyclicBound 5 10 131 ∧ NoncyclicBound 5 11 174 := by
  sorry

/-- The determinant signs of real vectors spanning the space form a chirotope. -/
theorem signs_chirotope {r n : ℕ} (v : Fin n → Fin r → ℝ) (h : ∃ x, signs v x ≠ 0) :
    Chirotope (signs v) := by
  sorry

/-- For spanning normals, the topes are the sign vectors of the points off all
the hyperplanes. -/
theorem tope_iff_point {r n : ℕ} (v : Fin n → Fin r → ℝ) (h : ∃ x, signs v x ≠ 0)
    (T : Fin n → SignType) :
    Tope (signs v) T ↔ (∀ e, T e ≠ 0) ∧
      ∃ y : Fin r → ℝ, ∀ e, SignType.sign (∑ i, v e i * y i) = T e := by
  sorry

end RoudneffConjectureDim
