/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.RankFour
public import RoudneffConjectureDim.Sharp

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- The topes of the all-positive table are the words with fewer than `r` changes. -/
lemma positive_topes (r n : ℕ) (hr : 1 ≤ r) : topes r n (fun _ => 0) = words n r := by
  classical
  ext x
  simp only [topes,mem_filter,mem_powerset,mem_words,polarity,ite_true]
  refine and_congr_right fun hx => ?_
  rw [← not_le]
  apply not_congr
  constructor
  · rintro ⟨f,_,hi,ht⟩
    have h (j : ℕ) (hj : j ≤ r) : j ≤ runIndex x (f j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have := ih (by omega)
        have := run_mono x (hi j hj).le
        have := ht j hj
        by_contra! bad
        exact this (by congr 1; omega)
    exact (h r le_rfl).trans (card_le_card inter_subset_left)
  intro hc
  have cn : x.card ≤ n-1 := by simpa using card_le_card hx
  have reach (j : ℕ) : ∃ k ≤ n-1, runIndex x k = min j r :=
    run_reach x (n-1) _ (by unfold runIndex; rw [inter_eq_left.mpr hx]; omega)
  choose f hf he using reach
  have h (i) (hi : i ≤ r) : runIndex x (f i) = i := by rw [he,min_eq_left hi]
  refine ⟨f,fun i _ => by have := hf i; omega,fun i hi => ?_,fun i hi => ?_⟩
  · by_contra! bad
    have := run_mono x bad
    rw [h _ hi.le,h _ hi] at this
    omega
  rw [h _ hi.le,h _ hi]
  omega

/-- The cyclic count, for every table isomorphic to the all-positive one. -/
theorem cyclic_number {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 3 ≤ r) (hn : r ≤ n)
    (h : ¬ Noncyclic (range n) r χ) : (number r n χ : ℤ) = cyclic r n := by
  rw [noncyclic_iff (by omega),not_not] at h
  rw [← h.number,number,positive_topes r n (by omega),cyclic_all_sizes r n hr hn]

/-- An interval error has the count of the single flip. -/
theorem coords {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 3 ≤ r) (hn : r < n)
    (err : IntervalError (range n) r χ) : number r n χ = number r n (singleFlip r) :=
  (interval_sim hr hn err).number.symm

/-- In rank `r ≥ 3` and on at least `r+3` elements, every noncyclic uniform sign
table loses at least `gap r n` complete cells, given strict bounds at corank
three in ranks five to seven up to rank `r`. The module `Small` proves the bounds in ranks five and six. -/
theorem deficit_induction (r n c : ℕ)
    (small : ∀ s ≤ r, ∀ c, 5 ≤ s → s ≤ 7 → Attains s (s+3) c → (c:ℤ) < cyclic s (s+3))
    (hr : 3 ≤ r) (hn : r+3 ≤ n) (hc : Attains r n c) :
    gap r n ≤ cyclic r n - c := by
  classical
  induction n generalizing r c with
  | zero => omega
  | succ n ih =>
    by_cases e : r = 3
    · subst r
      have zero : c = 0 := by
        obtain ⟨χ,_,nc,he⟩ := hc
        rw [number,no_rank_three _ _ (by omega) nc,card_empty] at he
        exact he.symm
      rw [zero, large _ _ (by decide) (by omega), gap, ite_eq_left (by decide)]
      simp [front]
    by_cases base : n = r+2
    · subst n
      rw [show r+2+1 = r+3 by omega] at hc
      by_cases h : r = 4
      · subst r
        obtain ⟨χ,gp,nc,he⟩ := hc
        obtain ⟨x,hx,hnx,hs⟩ := rank_four χ gp nc
        have := seven_bound x hx hnx
        have h₁ : cyclic 4 (4+2+1) = 7 := by decide
        have h₂ : gap 4 (4+2+1) = 2 := by decide
        change number 4 7 χ = c at he
        omega
      by_cases h' : r ≤ 7
      · have hs := small r le_rfl c (by omega) h' hc
        rw [gap, show r+2+1 = r+3 by omega, ite_eq_right (by omega)]
        split
        · rw [ite_eq_left (by omega)]; omega
        rw [ite_eq_left (by omega)]; omega
      obtain ⟨χ,_,_,hc'⟩ := hc
      let T := topes r (r+3) χ
      have ht : T ⊆ (range (r+2)).powerset := filter_subset ..
      change (cells (r+3) T).card = c at hc'
      have hs := card_le_card ((filter_subset (fun x => ball (r+3) x ⊆ T) T).trans ht)
      change (cells (r+3) T).card ≤ _ at hs
      rw [hc',card_powerset,card_range] at hs
      rw [gap, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right h']
      omega
    obtain ⟨χ,gp,nc,hχ⟩ := hc
    rcases two_cases (by omega) (by omega) gp nc with err | ⟨z,hz,del,con⟩
    · have he := (coords (by omega) (by omega) err).symm.trans hχ
      unfold number at he
      rw [changed_topes r (n+1) hr (by omega)] at he
      have hbound := mutation_bound r (n+1) (by omega) hn
      have ha := cyclic_all_sizes r (n+1) hr (by omega)
      have := gap_cap r (n+1) hr hn
      omega
    obtain ⟨η,g,sim,nd,nc'⟩ := move_last (by omega) (by omega) gp z hz del con
    have e := sim.number
    obtain ⟨a,b,h₁,h₂,hs⟩ := actual_minors (by omega) (by omega) g nd nc'
    simp only [Nat.add_sub_cancel] at h₁ h₂
    have hdel := ih _ _ small hr (by omega) h₁
    have hcon := ih _ _ (fun s hs => small s (by omega)) (by omega) (by omega) h₂
    have hstep := minor_step r n (by omega) (by omega)
    omega

/-- In rank `r ≥ 4` and from the threshold `b` on, every noncyclic uniform sign table has
at most as many complete cells as the two explicit families, given `small` as above.
Above the threshold only tables equivalent to the single flip attain this number. -/
theorem eventual_comparison (r b n : ℕ)
    (small : ∀ s ≤ r, ∀ c, 5 ≤ s → s ≤ 7 → Attains s (s+3) c → (c:ℤ) < cyclic s (s+3))
    (hr : 4 ≤ r) (hb : Starts r b) (hn : b ≤ n) :
    (number r n (singleFlip r) : ℤ) = cyclic r n - ((r:ℤ)-2) ∧
    ((cells n (flattened r n)).card : ℤ) = cyclic r n - ((r:ℤ)-2) ∧
    ∀ χ, UniformGP (range n) r χ → Noncyclic (range n) r χ →
      (number r n χ : ℤ) ≤ cyclic r n - ((r:ℤ)-2) ∧
      (b < n → ((number r n χ : ℤ) = cyclic r n - ((r:ℤ)-2) ↔
        Sim (range n) (range n) r (singleFlip r) χ)) := by
  obtain ⟨hlarge,hsize,_,hsat⟩ := (thresholds r hr).2 b hb
  obtain ⟨a,d⟩ := exact_losses r n hr (by omega)
  have exact' : (number r n (singleFlip r) : ℤ) = cyclic r n - ((r:ℤ)-2) := by
    rw [number,changed_topes r n (by omega) (by omega)]; exact a
  refine ⟨exact',d,?_⟩
  intro χ gp nc
  have hbound := deficit_induction r n _ small (by omega) (by omega) ⟨χ,gp,nc,rfl⟩
  rw [hsat n hn] at hbound
  refine ⟨by omega, ?_⟩
  intro hlt
  constructor
  · intro he
    rcases two_cases hr (by omega) gp nc with err | ⟨z,hz,del,con⟩
    · exact interval_sim (by omega) (by omega) err
    obtain ⟨η,g,sim,nd,nc'⟩ := move_last hr (by omega) gp z hz del con
    have e := sim.number
    obtain ⟨u,v,h₁,h₂,hs⟩ := actual_minors hr (by omega) g nd nc'
    have hdel := deficit_induction _ _ _ small (by omega) (by omega) h₁
    have hcon := deficit_induction _ _ _ (fun s hs => small s (by omega)) (by omega) (by omega) h₂
    have hstrict := strict_split r (n-1) b hr hb (by omega)
    rw [show n-1+1 = n by omega] at hstrict
    omega
  intro h
  rw [← h.number,exact']

/-- A family of cyclic words avoiding one restricted sign pattern on `r`
labels loses at least `r-2` complete cells. -/
theorem pattern_loss (r n : ℕ) (T : Finset (Finset ℕ)) (hr : 3 ≤ r) (hn : r ≤ n)
    (sub : T ⊆ words n r) (x : Finset ℕ) (f : ℕ → ℕ) (hx : x ⊆ range (r-1))
    (inc : StrictMonoOn f ↑(range r)) (bounds : ∀ i < r, f i < n)
    (absent : ∀ y ∈ T, projectWord r f y ≠ x) :
    ((cells n T).card : ℤ) ≤ cyclic r n - ((r:ℤ)-2) := by
  obtain ⟨back,lift⟩ := projection r n f inc bounds
  have inj : Set.InjOn f ↑(range (r-1)) := inc.injOn.mono (by
    intro i hi; exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) (by omega)))
  have idx (i) (hi : i < r-1) : f i < n-1 := by
    have := inc (mem_range.mpr (by omega : i < r)) (mem_range.mpr (by omega : i+1 < r))
      (by omega : i < i+1)
    have := bounds (i+1) (by omega)
    omega
  have := short_obstruction r n x f T hr hx inj idx sub (projectWord r f) back lift absent
  have := cyclic_all_sizes r n hr hn
  omega

end RoudneffConjectureDim
