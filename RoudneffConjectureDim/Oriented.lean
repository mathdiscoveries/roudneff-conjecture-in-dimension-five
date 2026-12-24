/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Relabel
public import Mathlib.Basic.Sign.Basic
public import Mathlib.SetTheory.Cardinal.Finite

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

/-- After some relabelling, reorientation and choice of global sign, `χ` takes the
value `-1` on the initial `r`-tuple and `+1` on every other strictly increasing
`r`-tuple of labels. -/
def OneNegative {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Prop :=
  ∃ η, Isomorphic χ η ∧ ∀ x, StrictMono x →
    η x = if ∀ i, (x i : ℕ) = i then -1 else 1

end RoudneffConjectureDim
