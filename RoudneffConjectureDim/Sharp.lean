/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Transfer
public import RoudneffConjectureDim.Moment

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/- In the flat example the prefix is a circuit. Supports containing it
are redundant once the alternating prefix has been excluded. -/
open Classical in
noncomputable def flatTopes (r n : ℕ) : Finset (Finset ℕ) :=
  (range (n-1)).powerset.filter fun x => ¬ OldBlock r n x ∧ ¬ range (r-1) ⊆ x

lemma flat_eq (r n : ℕ) (hr : 3 ≤ r) (hn : r < n) :
    flatTopes r n = flattened r n := by
  ext x
  simp only [flatTopes,mem_filter,mem_powerset]
  by_cases hx : x ⊆ range (n-1)
  · rw [flattening_circuits _ _ _ hr hn hx,and_iff_right hx]
  simp [hx,flattened,mem_words]

/-- In rank `r ≥ 4` and from the threshold `b` on, the uniform single flip and the flat
circuit model both have exactly `r-2` complete cells fewer than the cyclic count. -/
theorem sharp_examples (r n b : ℕ) (hr : 4 ≤ r) (hb : Starts r b) (hn : b ≤ n) :
    UniformGP (range n) r (singleFlip r) ∧ Noncyclic (range n) r (singleFlip r) ∧
    (number r n (singleFlip r) : ℤ) = cyclic r n - ((r:ℤ)-2) ∧
    ((cells n (flatTopes r n)).card : ℤ) = cyclic r n - ((r:ℤ)-2) := by
  obtain ⟨hl,hs,_⟩ := (thresholds r hr).2 b hb
  rw [number,changed_topes r n (by omega) (by omega),flat_eq r n (by omega) (by omega)]
  exact ⟨single_gp _ _,single_nc _ _ (by omega) (by omega),exact_losses r n hr (by omega)⟩

end RoudneffConjectureDim
