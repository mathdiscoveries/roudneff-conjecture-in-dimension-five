/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Small
public import RoudneffConjectureDim.Main

/-! # Projective dimensions two to five

In rank `r ≥ 4` and on at least `r+4` elements, a noncyclic uniform table either is
one basis flip away from the cyclic one, up to isomorphism, or has a deletion and a
contraction by the same element which are both noncyclic. Induction on the number of
elements, started by the checked searches, gives the strict bound for every
noncyclic uniform table of rank three to six, and perturbation removes uniformity. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Every noncyclic uniform table has fewer complete cells than the cyclic one. -/
def Strict (r n : ℕ) : Prop :=
  ∀ χ : Finset ℕ → ZMod 2, UniformGP (range n) r χ → Noncyclic (range n) r χ →
    (number r n χ : ℤ) < cyclic r n

/-- In rank `r ≥ 4` and on at least `r+4` elements, a noncyclic uniform table loses at
least `r-2` complete cells or, after a relabelling, its last deletion and
contraction are both noncyclic. -/
theorem split {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 4 ≤ r) (hn : r+3 ≤ n)
    (gp : UniformGP (range (n+1)) r χ) (nc : Noncyclic (range (n+1)) r χ) :
    (number r (n+1) χ : ℤ) ≤ cyclic r (n+1) - ((r:ℤ)-2) ∨
    ∃ η, UniformGP (range (n+1)) r η ∧ Sim (range (n+1)) (range (n+1)) r χ η ∧
      UniformGP (range n) r η ∧ UniformGP (range n) (r-1) (contractLast n η) ∧
      Noncyclic (range n) r η ∧ Noncyclic (range n) (r-1) (contractLast n η) ∧
      number r (n+1) χ ≤ number r n η + number (r-1) n (contractLast n η) := by
  rcases two_cases hr (by omega) gp nc with err | ⟨z,hz,del,con⟩
  · left
    have he := coords (by omega) (by omega) err
    have hb := mutation_bound r (n+1) hr (by omega)
    have ha := cyclic_all_sizes r (n+1) (by omega) (by omega)
    rw [he,number,changed_topes r (n+1) (by omega) (by omega)]
    omega
  right
  obtain ⟨η,g,sim,nd,nc'⟩ := move_last hr (by omega) gp z hz del con
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  obtain ⟨g₁,g₂⟩ := last_gp s n η g
  refine ⟨η,g,sim,g₁,g₂,nd,nc',?_⟩
  rw [sim.number]
  exact last_bound s n η (by omega)

/-- The strict bound at corank three in ranks five and six. -/
lemma small_six (r : ℕ) (hr : r ≤ 6) : ∀ s ≤ r, ∀ c, 5 ≤ s → s ≤ 7 →
    Attains s (s+3) c → (c:ℤ) < cyclic s (s+3) := by
  rintro s hs c h₅ - ⟨χ,gp,nc,rfl⟩
  obtain rfl | rfl : s = 5 ∨ s = 6 := by omega
  · have := five_eight gp nc
    have : cyclic 5 (5+3) = 31 := by decide +kernel
    change (number 5 8 χ : ℤ) < _
    omega
  · have := six_nine gp nc
    have : cyclic 6 (6+3) = 102 := by decide +kernel
    change (number 6 9 χ : ℤ) < _
    omega

section
variable {χ : Finset ℕ → ZMod 2}

lemma deficit {r n : ℕ} (hr : 3 ≤ r) (h₆ : r ≤ 6) (hn : r+3 ≤ n)
    (gp : UniformGP (range n) r χ) (nc : Noncyclic (range n) r χ) :
    gap r n ≤ cyclic r n - number r n χ :=
  deficit_induction r n _ (small_six r h₆) hr hn ⟨χ,gp,nc,rfl⟩

lemma four_eight (gp : UniformGP (range 8) 4 χ) (nc : Noncyclic (range 8) 4 χ) :
    number 4 8 χ ≤ 6 := by
  have := deficit (by decide) (by decide) (by decide) gp nc
  have : cyclic 4 8 = 8 := by decide +kernel
  have : gap 4 8 = 2 := by decide +kernel
  omega

theorem five_nine (gp : UniformGP (range 9) 5 χ) (nc : Noncyclic (range 9) 5 χ) :
    number 5 9 χ ≤ 34 := by
  have : cyclic 5 (8+1) = 37 := by decide +kernel
  rcases split (n := 8) (by decide) (by decide) gp nc with h | ⟨η,_,_,g₁,g₂,n₁,n₂,h⟩
  · change (number 5 9 χ : ℤ) ≤ _ at h
    omega
  · have := five_eight g₁ n₁
    have := four_eight g₂ n₂
    change number 5 9 χ ≤ number 5 8 η + number 4 8 (contractLast 8 η) at h
    omega

theorem five_ten (gp : UniformGP (range 10) 5 χ) (nc : Noncyclic (range 10) 5 χ) :
    number 5 10 χ ≤ 43 := by
  have := deficit (by decide) (by decide) (by decide) gp nc
  have : cyclic 5 10 = 46 := by decide +kernel
  have : gap 5 10 = 3 := by decide +kernel
  omega

theorem five_eleven (gp : UniformGP (range 11) 5 χ) (nc : Noncyclic (range 11) 5 χ) :
    number 5 11 χ ≤ 53 := by
  have := deficit (by decide) (by decide) (by decide) gp nc
  have : cyclic 5 11 = 56 := by decide +kernel
  have : gap 5 11 = 3 := by decide +kernel
  omega

theorem six_ten (gp : UniformGP (range 10) 6 χ) (nc : Noncyclic (range 10) 6 χ) :
    number 6 10 χ ≤ 131 := by
  have : cyclic 6 (9+1) = 132 := by decide +kernel
  rcases split (n := 9) (by decide) (by decide) gp nc with h | ⟨η,g,sim,g₁,g₂,n₁,n₂,h⟩
  · change (number 6 10 χ : ℤ) ≤ _ at h
    omega
  · have c := five_nine g₂ n₂
    change number 6 10 χ ≤ number 6 9 η + number 5 9 (contractLast 9 η) at h
    rcases class_six g₁ n₁ with d | d
    · omega
    · have := six_ten_last g c d
      have : number 6 10 χ = number 6 10 η := sim.number
      omega

theorem six_eleven (gp : UniformGP (range 11) 6 χ) (nc : Noncyclic (range 11) 6 χ) :
    number 6 11 χ ≤ 174 := by
  have : cyclic 6 (10+1) = 176 := by decide +kernel
  rcases split (n := 10) (by decide) (by decide) gp nc with h | ⟨η,_,_,g₁,g₂,n₁,n₂,h⟩
  · change (number 6 11 χ : ℤ) ≤ _ at h
    omega
  · have := six_ten g₁ n₁
    have := five_ten g₂ n₂
    change number 6 11 χ ≤ number 6 10 η + number 5 10 (contractLast 10 η) at h
    omega

theorem six_twelve (gp : UniformGP (range 12) 6 χ) (nc : Noncyclic (range 12) 6 χ) :
    number 6 12 χ ≤ 228 := by
  have : cyclic 6 (11+1) = 232 := by decide +kernel
  rcases split (n := 11) (by decide) (by decide) gp nc with h | ⟨η,_,_,g₁,g₂,n₁,n₂,h⟩
  · change (number 6 12 χ : ℤ) ≤ _ at h
    omega
  · have := six_eleven g₁ n₁
    have := five_eleven g₂ n₂
    change number 6 12 χ ≤ number 6 11 η + number 5 11 (contractLast 11 η) at h
    omega

end

/-- The strict bound for every noncyclic uniform table of rank three to six and corank
at least three. -/
theorem strict_six (r n : ℕ) (hr : 3 ≤ r) (h₆ : r ≤ 6) (hn : r+3 ≤ n) : Strict r n := by
  intro χ gp nc
  by_cases big : r ≤ 5 ∨ 13 ≤ n
  · have := deficit hr h₆ hn gp nc
    have := positive_ranges r n hr hn (by omega)
    omega
  obtain rfl : r = 6 := by omega
  obtain rfl | rfl | rfl | rfl : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  · have := six_nine gp nc
    have : cyclic 6 9 = 102 := by decide +kernel
    omega
  · have := six_ten gp nc
    have : cyclic 6 10 = 132 := by decide +kernel
    omega
  · have := six_eleven gp nc
    have : cyclic 6 11 = 176 := by decide +kernel
    omega
  · have := six_twelve gp nc
    have : cyclic 6 12 = 232 := by decide +kernel
    omega

/-- In rank `r ≥ 3` the strict bound for noncyclic uniform chirotopes, needed only for
`n ≥ r+3`, gives the bound and the uniqueness for every arrangement of `n ≥ r`
elements, simple or not. -/
theorem conjecture_of_uniform {r n : ℕ} (hr : 3 ≤ r) (hn : r ≤ n)
    (uni : r+3 ≤ n → ∀ η : (Fin r → Fin n) → SignType, Chirotope η → Uniform η →
      ¬ Cyclic η → (completeCells η : ℤ) < cyclic r n) : Conjecture r n := by
  intro χ h
  have hc := h.toChirotope
  by_cases k : Cyclic χ
  · have := cyclic_cells hr hc k
    exact ⟨this.le,by simp [this,k]⟩
  have lt : (completeCells χ : ℤ) < cyclic r n := by
    by_cases big : r+3 ≤ n
    · by_cases hu : Uniform χ
      · exact uni big χ hc hu k
      obtain ⟨η,hη,uη,ext,sub⟩ := uniform_perturbation hc
      by_cases kη : Cyclic η
      · have := nonuniform_loss hr hc hu hη kη ext sub
        omega
      have := uni big η hη uη kη
      have := cells_mono (by omega) sub
      omega
    · have := low_corank hr (by omega) hc k
      omega
  exact ⟨lt.le,by simp [k,lt.ne]⟩

theorem conjecture_of_strict {r n : ℕ} (hr : 3 ≤ r) (hn : r ≤ n)
    (strict : r+3 ≤ n → Strict r n) : Conjecture r n := by
  refine conjecture_of_uniform hr hn fun big η hη hu nc => ?_
  rw [cells_uniform hr hη hu]
  exact strict big _ (table_gp hη hu) (not_not.mp (mt (cyclic_iff hr hη hu).mpr nc))

theorem conjecture_six (r n : ℕ) (hr : 3 ≤ r) (h₆ : r ≤ 6) (hn : r ≤ n) : Conjecture r n :=
  conjecture_of_strict hr hn (strict_six r n hr h₆)

end RoudneffConjectureDim
