/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace RoudneffConjectureDim

/-- First k entries of row m, starting at the zeroth entry. -/
def front (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => front m k + m.choose k

/-- Projective cyclic count, including the two short-size terms. -/
def cyclic (r n : ℕ) : ℤ :=
  (front (n-1) (r-2) + (r-1).choose (n-r+1) + (r-2).choose (n-r) : ℕ)

/-- Rank three is included as the auxiliary input to rank four. Values outside r ≥ 3 and n ≥ r+3 are placeholders. -/
def gap (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if r ≤ 4 then (r : ℤ) - 2
    else if r = 5 then (if n < 9 then 1 else 3)
    else if n ≤ r + 2 then
      (if r ≤ 7 then 1 else cyclic r (n+1) - (2:ℕ)^n)
    else min ((r : ℤ) - 2)
      (gap r n + gap (r-1) n + cyclic r (n+1) - cyclic r n - cyclic (r-1) n)
termination_by structural n => n

/-- Graph of the recursively specified minimum N_r. -/
def Starts : ℕ → ℕ → Prop
  | 0, _ => False
  | r+1, n =>
    if r+1 = 4 then n = 7
    else if r+1 = 5 then n = 10
    else 6 ≤ r+1 ∧ ∃ p, Starts r p ∧
      IsLeast {m : ℕ | 2*(r+1)-1 ≤ m ∧ p ≤ m ∧ gap (r+1) m = (r+1:ℤ)-2} n

theorem front_sum (m k : ℕ) :
    front m k = ∑ i ∈ Finset.range k, m.choose i := by
  induction k with
  | zero => simp [front]
  | succ k ih => rw [front, ih, Finset.sum_range_succ]

lemma front_step (m k : ℕ) :
    front (m+1) (k+1) = front m (k+1) + front m k := by
  induction k with
  | zero => simp [front]
  | succ k ih =>
    rw [front, ih, Nat.choose_succ_succ']
    simp only [front]
    omega

lemma large (r n : ℕ) (hr : 3 ≤ r) (hn : 2*r-1 ≤ n) :
    cyclic r n = front (n-1) (r-2) := by
  unfold cyclic
  rw [Nat.choose_eq_zero_of_lt (show r-1 < n-r+1 by omega),
    Nat.choose_eq_zero_of_lt (show r-2 < n-r by omega)]
  simp

theorem pascal (r n : ℕ) (hr : 4 ≤ r) (hn : 2*r-1 ≤ n) :
    cyclic r (n+1) = cyclic r n + cyclic (r-1) n := by
  rw [large r _ (by omega) (by omega), large r n (by omega) hn,
    large (r-1) n (by omega) (by omega), ← Nat.cast_add]
  congr 1
  have h := front_step (n-1) (r-1-2)
  rw [show r-1-2+1 = r-2 by omega, show n-1+1 = n+1-1 by omega] at h
  exact h

lemma initialBound (r : ℕ) (hr : 8 ≤ r) :
    cyclic r (r+3) ≤ ((2:ℕ)^(r+2) : ℕ) := by
  have h := Nat.sum_range_choose (r+2)
  rw [← front_sum, show r+2+1 = r-2+1+1+1+1+1 by omega,
    front, front, front, front, front,
    Nat.choose_symm_of_eq_add (show r+2 = (r-2)+4 by omega)] at h
  have h₁ := Nat.choose_le_choose 4 (show r ≤ r+2 by omega)
  have h₂ := Nat.choose_le_choose 3 (show r-2 ≤ r-1 by omega)
  have h₃ := Nat.choose_succ_succ' (r-1) 3
  rw [show r-1+1 = r by omega] at h₃
  unfold cyclic
  rw [show r+3-1 = r+2 by omega, show r+3-r = 3 by omega, show (3:ℕ)+1 = 4 by rfl]
  change r.choose 4 = (r-1).choose 3 + (r-1).choose 4 at h₃
  omega

theorem finite_values :
    gap 6 9 = 1 ∧ gap 6 10 = -5 ∧ gap 6 11 = -4 ∧ gap 6 12 = -1 ∧
    gap 6 13 = 2 ∧ gap 6 14 = 4 ∧ gap 7 10 = 1 ∧ gap 7 11 = -20 ∧
    gap 7 12 = -33 ∧ gap 7 13 = -36 ∧ gap 7 14 = -34 ∧ gap 7 15 = -30 ∧
    gap 7 23 = 2 ∧ gap 7 24 = 5 := by
  decide +kernel

lemma step (r n : ℕ) (hr : 6 ≤ r) (hn : r+3 ≤ n) :
    gap r (n+1) = min ((r:ℤ)-2)
      (gap r n + gap (r-1) n + cyclic r (n+1) - cyclic r n - cyclic (r-1) n) := by
  rw [gap, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem gap_cap (r n : ℕ) (hr : 3 ≤ r) (hn : r+3 ≤ n) :
    gap r n ≤ (r:ℤ)-2 := by
  obtain _ | n := n
  · omega
  rw [gap]
  split
  · exact le_rfl
  split
  · split <;> omega
  split
  · split
    · omega
    have e : n = r+2 := by omega
    subst n
    have := initialBound r (by omega)
    rw [show r+2+1 = r+3 by omega]
    omega
  exact min_le_left _ _

lemma sat_step (r n : ℕ) (hr : 6 ≤ r) (hn : 2*r-1 ≤ n)
    (prev : gap (r-1) n = (r:ℤ)-3) :
    gap r (n+1) = min ((r:ℤ)-2) (gap r n + ((r:ℤ)-3)) := by
  rw [step r n hr (by omega), prev, pascal r n (by omega) hn]
  congr 1
  omega

lemma sat_exists (r p : ℕ) (hr : 6 ≤ r)
    (prev : ∀ m ≥ p, gap (r-1) m = (r:ℤ)-3) :
    ∃ n, 2*r-1 ≤ n ∧ p ≤ n ∧ gap r n = (r:ℤ)-2 := by
  let b := max (2*r-1) p
  have hb : 2*r-1 ≤ b := le_max_left _ _
  have hp : p ≤ b := le_max_right _ _
  have growth (i : ℕ) :
      min ((r:ℤ)-2) (gap r b + i) ≤ gap r (b+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, sat_step r _ hr (by omega) (prev _ (by omega))]
      omega
  let i := ((r:ℤ)-2 - gap r b).toNat
  refine ⟨b+i, by omega, by omega, ?_⟩
  have := growth i
  have := gap_cap r (b+i) (by omega) (by omega)
  omega

theorem thresholds (r : ℕ) (hr : 4 ≤ r) :
    (∃! n, Starts r n) ∧
    ∀ n, Starts r n → 2*r-1 ≤ n ∧ r+3 ≤ n ∧
      (6 ≤ r → ∃ p, Starts (r-1) p ∧ p ≤ n) ∧
      ∀ m ≥ n, gap r m = (r:ℤ)-2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    have h (n : ℕ) : Starts 4 n ↔ n = 7 := by rw [Starts]; simp
    refine ⟨⟨7, (h _).2 rfl, fun _ hx => (h _).1 hx⟩, ?_⟩
    intro n hn
    have := (h n).1 hn
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [gap, ite_eq_left (by decide)]
  | succ r hr ih =>
    by_cases e : r = 4
    · subst r
      have h (n : ℕ) : Starts 5 n ↔ n = 10 := by rw [Starts]; simp
      refine ⟨⟨10, (h _).2 rfl, fun _ hx => (h _).1 hx⟩, ?_⟩
      intro n hn
      have := (h n).1 hn
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro m hm
      cases m with
      | zero => omega
      | succ m => rw [gap, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by omega)]; rfl
    obtain ⟨⟨p,hp,uniq⟩, old⟩ := ih
    have prev (m : ℕ) (hm : p ≤ m) : gap (r+1-1) m = ((r+1:ℕ):ℤ)-3 := by
      rw [Nat.add_sub_cancel, (old p hp).2.2.2 m hm]; omega
    let P := fun m => 2*(r+1)-1 ≤ m ∧ p ≤ m ∧ gap (r+1) m = (r+1:ℤ)-2
    have hex : ∃ m, P m := sat_exists (r+1) p (by omega) prev
    classical
    let b := Nat.find hex
    have hb : P b := Nat.find_spec hex
    have least : IsLeast {m | P m} b := ⟨hb, fun _ hx => Nat.find_min' hex hx⟩
    have start : Starts (r+1) b := by
      rw [Starts, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨by omega, p, hp, least⟩
    have unique (m : ℕ) (hm : Starts (r+1) m) : m = b := by
      rw [Starts, ite_eq_right (by omega), ite_eq_right (by omega)] at hm
      obtain ⟨_, q, hq, hmin⟩ := hm
      rw [uniq q hq] at hmin
      exact hmin.unique least
    refine ⟨⟨b, start, unique⟩, ?_⟩
    intro n hn
    rw [unique n hn]
    obtain ⟨h1,h2,h3⟩ := hb
    refine ⟨h1, by omega, fun _ => ⟨p, hp, h2⟩, ?_⟩
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h3
    | succ m hm ih =>
      rw [sat_step _ m (by omega) (by omega) (prev m (by omega)), ih]
      omega

theorem first_starts : Starts 4 7 ∧ Starts 5 10 ∧ Starts 6 14 ∧ Starts 7 24 := by
  have h4 : Starts 4 7 := by rw [Starts]; simp
  have h5 : Starts 5 10 := by rw [Starts]; simp
  have h6 : Starts 6 14 := by
    rw [Starts, ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨by decide, 10, h5, ⟨by decide, by decide, by decide +kernel⟩, ?_⟩
    intro m h
    change 2*6-1 ≤ m ∧ 10 ≤ m ∧ gap 6 m = (6:ℤ)-2 at h
    by_contra! bad
    have : 11 ≤ m := by omega
    interval_cases m <;> revert h <;> decide +kernel
  refine ⟨h4,h5,h6,?_⟩
  rw [Starts, ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨by decide, 14, h6, ⟨by decide, by decide, by decide +kernel⟩, ?_⟩
  intro m h
  change 2*7-1 ≤ m ∧ 14 ≤ m ∧ gap 7 m = (7:ℤ)-2 at h
  by_contra! bad
  have : 14 ≤ m := h.2.1
  interval_cases m <;> revert h <;> decide +kernel

theorem positive_ranges (r n : ℕ) (hr : 3 ≤ r) (hn : r+3 ≤ n)
    (range : r ≤ 5 ∨ (r = 6 ∧ 13 ≤ n) ∨ (r = 7 ∧ 23 ≤ n)) :
    0 < gap r n := by
  rcases range with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain _ | n := n
    · omega
    rw [gap]
    split
    · omega
    rw [ite_eq_left (by omega)]
    split <;> omega
  · by_cases e : n = 13
    · subst n; decide +kernel
    rw [((thresholds 6 (by decide)).2 14 first_starts.2.2.1).2.2.2 n (by omega)]
    decide
  · by_cases e : n = 23
    · subst n; decide +kernel
    rw [((thresholds 7 (by decide)).2 24 first_starts.2.2.2).2.2.2 n (by omega)]
    decide

theorem minor_step (r n : ℕ) (hr : 4 ≤ r) (hn : r+3 ≤ n) :
    gap r (n+1) ≤ gap r n + gap (r-1) n +
      cyclic r (n+1) - cyclic r n - cyclic (r-1) n := by
  by_cases h : 6 ≤ r
  · rw [step r n h hn]
    exact min_le_right _ _
  interval_cases r
  · rw [pascal 4 n (by decide) (by omega)]
    obtain _ | n := n
    · omega
    have a : gap 4 (n+1) = 2 := by rw [gap, ite_eq_left (by decide)]; decide
    have b : gap (4-1) (n+1) = 1 := by rw [gap, ite_eq_left (by decide)]; decide
    rw [a,b,gap,ite_eq_left (by decide)]
    omega
  by_cases e : n = 8
  · subst n; decide +kernel
  rw [pascal 5 n (by decide) (by omega)]
  have h₁ := positive_ranges 5 n (by decide) hn (Or.inl (by decide))
  have h₂ := gap_cap 5 (n+1) (by decide) (by omega)
  have h₃ := ((thresholds 4 (by decide)).2 7 first_starts.1).2.2.2 n (by omega)
  rw [show 5-1 = (4:ℕ) by decide]
  omega

theorem strict_split (r n b : ℕ) (hr : 4 ≤ r) (hb : Starts r b) (hn : b ≤ n) :
    (r:ℤ)-2 < gap r n + gap (r-1) n +
      cyclic r (n+1) - cyclic r n - cyclic (r-1) n := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (thresholds r hr).2 b hb
  rw [pascal r n hr (by omega), h₄ n hn]
  by_cases h : 6 ≤ r
  · obtain ⟨p,hp,he⟩ := h₃ h
    rw [((thresholds (r-1) (by omega)).2 p hp).2.2.2 n (by omega)]
    omega
  have := positive_ranges (r-1) n (by omega) (by omega) (Or.inl (by omega))
  omega

end RoudneffConjectureDim
