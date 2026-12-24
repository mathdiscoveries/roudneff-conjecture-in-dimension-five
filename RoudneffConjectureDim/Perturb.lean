/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Oriented
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-! ### Balanced sign families -/

/-- A family of signs containing `1` exactly when it contains `-1`. -/
def SignBalanced {K : Type*} (t : K → SignType) : Prop := (∃ k, t k = 1) ↔ ∃ k, t k = -1

/-- The first nonzero sign of a pair. -/
def comp (u v : SignType) : SignType := if u = 0 then v else u

lemma SignBalanced.both {K : Type*} {t : K → SignType} (h : SignBalanced t) {k : K}
    (hk : t k ≠ 0) :
    (∃ i, t i = 1) ∧ ∃ i, t i = -1 := by
  have : ∀ u : SignType, u ≠ 0 → u = 1 ∨ u = -1 := by decide
  rcases this _ hk with h1 | h1
  · exact ⟨⟨k, h1⟩, h.1 ⟨k, h1⟩⟩
  · exact ⟨h.2 ⟨k, h1⟩, ⟨k, h1⟩⟩

lemma balanced_of_both {K : Type*} {t : K → SignType} (h1 : ∃ i, t i = 1)
    (h2 : ∃ i, t i = -1) : SignBalanced t := ⟨fun _ => h2, fun _ => h1⟩

/-- Nonzero terms of a balanced family which survive in `t` balance `t`. -/
lemma SignBalanced.of_survive {K : Type*} {s t : K → SignType} (h : SignBalanced s) {k : K}
    (hk : s k ≠ 0) (hs : ∀ i, s i ≠ 0 → t i = s i) : SignBalanced t := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h.both hk
  exact balanced_of_both ⟨i, by rw [hs i (by simp [hi]), hi]⟩
    ⟨j, by rw [hs j (by simp [hj]), hj]⟩

lemma SignBalanced.comp {K : Type*} {s t : K → SignType} (hs : SignBalanced s)
    (ht : SignBalanced t) :
    SignBalanced fun k => comp (s k) (t k) := by
  by_cases h : ∃ k, s k ≠ 0
  · obtain ⟨k, hk⟩ := h
    exact hs.of_survive hk fun i hi => by simp [RoudneffConjectureDim.comp, hi]
  · push Not at h
    simpa [RoudneffConjectureDim.comp, h] using ht

/-- The composition of two circuits is orthogonal to the composition of two
cocircuits when the four mixed families are balanced and the exceptional place
`p` carries opposite mixed values. -/
lemma balanced_core {K : Type*} (p : K) (c c' d d' e e' : K → SignType)
    (hA : SignBalanced fun k => c k * d k) (hB : SignBalanced fun k => c k * e k)
    (hC : SignBalanced fun k => c' k * d' k) (hD : SignBalanced fun k => c' k * e' k)
    (hd : ∀ k, k ≠ p → d' k = d k) (he : ∀ k, k ≠ p → e' k = e k)
    (hc : c' p = c p) (hdp : d p = 0) (hep : e' p = 0) (hm : d' p = -e p) :
    SignBalanced fun k => comp (c k) (c' k) * comp (d k) (e' k) := by
  by_cases h : ∃ k, c k * d k ≠ 0
  · obtain ⟨k, hk⟩ := h
    refine hA.of_survive hk fun i => ?_
    generalize c i = a, d i = b, c' i = a', e' i = b'
    revert a b a' b'; decide
  push Not at h
  have tB : ∀ k, k ≠ p → c k * e k ≠ 0 →
      comp (c k) (c' k) * comp (d k) (e' k) = c k * e k := by
    intro k hk
    have := h k
    rw [he k hk]
    generalize c k = a, d k = b, c' k = a', e k = b' at *
    revert a b a' b'; decide
  have tC : ∀ k, k ≠ p → c' k * d' k ≠ 0 →
      comp (c k) (c' k) * comp (d k) (e' k) = c' k * d' k := by
    intro k hk
    have := h k
    rw [hd k hk]
    generalize c k = a, d k = b, c' k = a', e' k = b' at *
    revert a b a' b'; decide
  by_cases hp : c p * e p = 0
  · have hp' : c' p * d' p = 0 := by
      rw [hc, hm]; revert hp; generalize c p = a, e p = b; revert a b; decide
    by_cases h1 : ∃ k, c k * e k ≠ 0
    · obtain ⟨k, hk⟩ := h1
      exact hB.of_survive hk fun i hi => tB i (by rintro rfl; exact hi hp) hi
    by_cases h2 : ∃ k, c' k * d' k ≠ 0
    · obtain ⟨k, hk⟩ := h2
      exact hC.of_survive hk fun i hi => tC i (by rintro rfl; exact hi hp') hi
    push Not at h1 h2
    convert hD using 2 with k
    by_cases hk : k = p
    · subst hk; simp [hdp, hep, comp]
    have a1 := h k
    have a2 := h1 k
    have a3 := h2 k
    rw [hd k hk] at a3
    rw [he k hk]
    generalize c k = a, d k = b, c' k = a', e k = b' at *
    revert a b a' b'; decide
  · have hp' : c' p * d' p = -(c p * e p) := by rw [hc, hm, mul_neg]
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hB.both hp
    obtain ⟨⟨i', hi'⟩, j', hj'⟩ := hC.both (k := p) (by
      simp only [hp']; revert hp; generalize c p * e p = a; revert a; decide)
    have : ∀ u : SignType, u ≠ 0 → u = 1 ∨ u = -1 := by decide
    rcases this _ hp with h1 | h1 <;> rw [h1] at hp'
    · have k1 : j ≠ p := by rintro rfl; simp [h1] at hj
      have k2 : i' ≠ p := by rintro rfl; simp [hp'] at hi'
      exact balanced_of_both ⟨i', by simp only [tC i' k2 (by simp [hi']), hi']⟩
        ⟨j, by simp only [tB j k1 (by simp [hj]), hj]⟩
    · have k1 : i ≠ p := by rintro rfl; simp [h1] at hi
      have k2 : j' ≠ p := by rintro rfl; simp [hp'] at hj'
      exact balanced_of_both ⟨i, by simp only [tB i k1 (by simp [hi]), hi]⟩
        ⟨j', by simp only [tC j' k2 (by simp [hj']), hj']⟩

/-! ### Alternating sign maps -/

/-- Transposing two places changes the sign. -/
def Alternating {r n : ℕ} (χ : (Fin r → Fin n) → SignType) : Prop :=
  ∀ x i j, i ≠ j → χ (x ∘ Equiv.swap i j) = -χ x

variable {r n : ℕ} {χ : (Fin r → Fin n) → SignType}

lemma Alternating.eq_zero (h : Alternating χ) {x : Fin r → Fin n} {i j : Fin r}
    (hij : i ≠ j) (hx : x i = x j) : χ x = 0 := by
  have h1 := h x i j hij
  have h2 : x ∘ Equiv.swap i j = x := by
    ext k
    by_cases hi : k = i
    · subst hi; simp [hx]
    by_cases hj : k = j
    · subst hj; simp [hx]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [h2] at h1
  revert h1; generalize χ x = a; revert a; decide

lemma Alternating.injective (h : Alternating χ) {x : Fin r → Fin n} (hx : χ x ≠ 0) :
    Function.Injective x := fun i j hij => by
  by_contra hne; exact hx (h.eq_zero hne hij)

lemma Alternating.perm (h : Alternating χ) (σ : Equiv.Perm (Fin r)) :
    ∀ x, χ (x ∘ σ) = 0 ↔ χ x = 0 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul f i j hij ih =>
    intro x
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, h x i j hij]
    generalize χ x = a; revert a; decide

/-- Injective tuples with the same entries vanish together. -/
lemma Alternating.zero_iff (h : Alternating χ) {x z : Fin r → Fin n}
    (hz : Function.Injective z) (hs : ∀ i, z i ∈ Set.range x) : χ z = 0 ↔ χ x = 0 := by
  choose σ hσ using hs
  have hi : Function.Injective σ := fun i j hij => hz (by rw [← hσ i, ← hσ j, hij])
  have := h.perm (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hi)) x
  rwa [show x ∘ (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hi)) = z from
    funext hσ] at this

/-- Some basis becomes a nonbasis by exchanging one element for a new one. -/
lemma Alternating.exists_exchange (h : Alternating χ) (h0 : ∃ x, χ x ≠ 0)
    (hu : ¬ Uniform χ) : ∃ (B : Fin r → Fin n) (q : Fin r) (e : Fin n), χ B ≠ 0 ∧
      e ∉ Set.range B ∧ χ (Function.update B q e) = 0 := by
  classical
  unfold Uniform at hu
  push Not at hu
  obtain ⟨X, hX, hX0⟩ := hu
  obtain ⟨B, hB⟩ := h0
  induction hm : #{l | X l ∉ Set.range B} using Nat.strong_induction_on generalizing B with
  | _ m ih =>
  subst hm
  have h1 : ∃ l, X l ∉ Set.range B := by
    by_contra hc; push Not at hc
    exact hB ((h.zero_iff hX hc).1 hX0)
  have h2 : ∃ q, B q ∉ Set.range X := by
    by_contra hc; push Not at hc
    exact hB ((h.zero_iff (h.injective hB) hc).2 hX0)
  obtain ⟨l, hl⟩ := h1
  obtain ⟨q, hq⟩ := h2
  by_cases hY : χ (Function.update B q (X l)) = 0
  · exact ⟨B, q, X l, hB, hl, hY⟩
  refine ih _ (Finset.card_lt_card ?_) _ hY rfl
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨l, by simpa using hl, ?_⟩
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    rintro ⟨m, hm⟩
    refine hk ⟨m, ?_⟩
    rw [Function.update_of_ne (by rintro rfl; exact hq ⟨k, hm.symm⟩), hm]
  · simp only [mem_filter, mem_univ, true_and, not_not]
    exact ⟨q, by simp⟩

lemma update_injective {B : Fin r → Fin n} (hB : Function.Injective B) (q : Fin r) {e : Fin n}
    (he : e ∉ Set.range B) : Function.Injective (Function.update B q e) := by
  intro i j hij
  by_cases hi : i = q <;> by_cases hj : j = q
  · rw [hi, hj]
  · subst hi; rw [Function.update_self, Function.update_of_ne hj] at hij
    exact absurd ⟨j, hij.symm⟩ he
  · subst hj; rw [Function.update_self, Function.update_of_ne hi] at hij
    exact absurd ⟨i, hij⟩ he
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
    exact hB hij

/-! ### Orthogonality of circuits and cocircuits -/

/-- The entries of the `(r+1)`-tuple `(a, y)`. -/
def entry (a : Fin n) (y : Fin r → Fin n) (k : Option (Fin r)) : Fin n := k.elim a y

/-- The signed cofactors of the `(r+1)`-tuple `(a, y)`. They may all be zero. -/
def bordered (χ : (Fin r → Fin n) → SignType) (a : Fin n) (y : Fin r → Fin n)
    (k : Option (Fin r)) : SignType := k.elim (χ y) fun i => -χ (Function.update y i a)

lemma update_swap (y : Fin r → Fin n) (a : Fin n) {i j : Fin r} (hij : i ≠ j) :
    Function.update (Function.update y i a) j (y i) =
      Function.update y j a ∘ Equiv.swap i j := by
  ext k
  by_cases hj : k = j
  · subst hj; simp [Function.update_of_ne hij]
  by_cases hi : k = i
  · subst hi; simp [Function.update_of_ne hj]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, Function.update_of_ne hi, Function.update_of_ne hj]

lemma Chirotope.exchange_neg (h : Chirotope χ) (a : Fin n) (x y : Fin r → Fin n) (p : Fin r)
    (hx : χ y * χ (Function.update x p a) = -1) :
    ∃ i, χ (Function.update y i a) * χ (Function.update x p (y i)) = -1 := by
  by_contra hc
  push Not at hc
  have := h.exchange (Function.update x p a) y p fun i => by
    have := hc i
    simp only [Function.update_idem, Function.update_self]
    generalize χ (Function.update y i a) = u, χ (Function.update x p (y i)) = v at *
    revert u v; decide
  rw [mul_comm, hx] at this
  revert this; decide

lemma Chirotope.exchange_pos (h : Chirotope χ) (a : Fin n) (x y : Fin r → Fin n) (p : Fin r)
    (hx : χ y * χ (Function.update x p a) = 1) :
    ∃ i, χ (Function.update y i a) * χ (Function.update x p (y i)) = 1 := by
  by_cases hq : ∃ q, p ≠ q
  · obtain ⟨q, hq⟩ := hq
    obtain ⟨i, hi⟩ := h.exchange_neg a x (y ∘ Equiv.swap p q) p (by
      rw [h.alternating y p q hq, neg_mul, hx])
    refine ⟨Equiv.swap p q i, ?_⟩
    have e : Function.update (y ∘ Equiv.swap p q) i a =
        Function.update y (Equiv.swap p q i) a ∘ Equiv.swap p q := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk, Function.update_of_ne
          ((Equiv.swap p q).injective.ne hk)]
    rw [e, h.alternating _ p q hq, neg_mul, neg_inj] at hi
    exact hi
  · push Not at hq
    refine ⟨p, ?_⟩
    have e1 : ∀ z w : Fin r → Fin n, z p = w p → z = w := fun z w hz =>
      funext fun k => by rw [← hq k, hz]
    rw [e1 (Function.update y p a) (Function.update x p a) (by simp),
      e1 (Function.update x p (y p)) y (by simp), mul_comm, hx]

/-- Circuits and cocircuits of a chirotope are orthogonal. -/
theorem Chirotope.balanced (h : Chirotope χ) (a : Fin n) (x y : Fin r → Fin n) (p : Fin r) :
    SignBalanced fun k => bordered χ a y k * χ (Function.update x p (entry a y k)) := by
  constructor
  · rintro ⟨_ | i, hi⟩
    · obtain ⟨j, hj⟩ := h.exchange_pos a x y p hi
      exact ⟨some j, by simp only [bordered, entry, Option.elim, neg_mul, hj]⟩
    · simp only [bordered, entry, Option.elim, neg_mul] at hi
      obtain ⟨j, hj⟩ := h.exchange_neg (y i) x (Function.update y i a) p (by
        rw [← neg_neg (χ _ * χ _), hi])
      by_cases hij : i = j
      · subst hij
        exact ⟨none, by simpa [bordered, entry] using hj⟩
      · rw [update_swap y a hij, h.alternating _ i j hij,
          Function.update_of_ne (Ne.symm hij)] at hj
        exact ⟨some j, hj⟩
  · rintro ⟨_ | i, hi⟩
    · obtain ⟨j, hj⟩ := h.exchange_neg a x y p hi
      exact ⟨some j, by simp only [bordered, entry, Option.elim, neg_mul, hj, neg_neg]⟩
    · simp only [bordered, entry, Option.elim, neg_mul] at hi
      obtain ⟨j, hj⟩ := h.exchange_pos (y i) x (Function.update y i a) p (neg_inj.1 hi)
      by_cases hij : i = j
      · subst hij
        exact ⟨none, by simpa [bordered, entry] using hj⟩
      · rw [update_swap y a hij, h.alternating _ i j hij,
          Function.update_of_ne (Ne.symm hij)] at hj
        exact ⟨some j, hj⟩

/-- Orthogonality implies the exchange condition. -/
lemma chirotope_of_balanced (h0 : ∃ x, χ x ≠ 0) (ha : Alternating χ)
    (hb : ∀ a x y p, SignBalanced fun k =>
      bordered χ a y k * χ (Function.update x p (entry a y k))) : Chirotope χ := by
  refine ⟨h0, ha, fun x y p hi => ?_⟩
  by_contra hc
  have hc : bordered χ (x p) y none * χ (Function.update x p (entry (x p) y none)) = -1 := by
    simp only [bordered, entry, Option.elim, Function.update_eq_self]
    revert hc; generalize χ x = u, χ y = v; revert u v; decide
  obtain ⟨_ | i, hk⟩ := (hb (x p) x y p).2 ⟨none, hc⟩
  · simp only [hc] at hk; revert hk; decide
  · have := hi i
    simp only [bordered, entry, Option.elim] at hk
    generalize χ (Function.update y i (x p)) = u, χ (Function.update x p (y i)) = v at *
    revert u v; decide

/-- A tuple with a repeated entry has an antisymmetric circuit supported on
the two equal places. -/
lemma Alternating.cofactor_repeat (h : Alternating χ) (a : Fin n) (y : Fin r → Fin n)
    {k l : Option (Fin r)} (hkl : k ≠ l) (he : entry a y k = entry a y l) :
    bordered χ a y l = -bordered χ a y k ∧
      ∀ m, m ≠ k → m ≠ l → bordered χ a y m = 0 := by
  have key : ∀ i, y i = a → bordered χ a y (some i) = -bordered χ a y none ∧
      ∀ m, m ≠ none → m ≠ some i → bordered χ a y m = 0 := by
    intro i hi
    refine ⟨by simp [bordered, ← hi], ?_⟩
    rintro (_ | m) h1 h2
    · exact absurd rfl h1
    · have hm : i ≠ m := fun e => h2 (by rw [e])
      simp only [bordered, Option.elim]
      rw [h.eq_zero hm (by simp [Function.update_of_ne hm, hi])]; rfl
  rcases k with _ | i <;> rcases l with _ | j
  · exact absurd rfl hkl
  · exact key j he.symm
  · obtain ⟨h1, h2⟩ := key i he
    exact ⟨by rw [h1, neg_neg], fun m a b => h2 m b a⟩
  · have hij : i ≠ j := fun e => hkl (by rw [e])
    have he : y i = y j := he
    refine ⟨?_, ?_⟩
    · have := update_swap y a hij
      rw [he, Function.update_eq_self_iff.2 (by simp [Function.update_of_ne hij.symm])] at this
      simp only [bordered, Option.elim]
      rw [this, h _ i j hij, neg_neg]
    · rintro (_ | m) h1 h2
      · exact h.eq_zero hij he
      · have a1 : i ≠ m := fun e => h1 (by rw [e])
        have a2 : j ≠ m := fun e => h2 (by rw [e])
        simp only [bordered, Option.elim]
        rw [h.eq_zero hij (by simp [Function.update_of_ne a1, Function.update_of_ne a2, he])]
        rfl

/-! ### Perturbing one element -/

/-- Replace `e` by `b`. -/
def shift (e b : Fin n) : Fin n → Fin n := Function.update id e b

/-- Move `e` to `e + ε b` for an infinitesimal `ε > 0`. -/
def perturb (χ : (Fin r → Fin n) → SignType) (e b : Fin n) (x : Fin r → Fin n) : SignType :=
  comp (χ x) (χ (shift e b ∘ x))

lemma shift_self (e b : Fin n) : shift e b e = b := by simp [shift]

lemma shift_ne {e b f : Fin n} (h : f ≠ e) : shift e b f = f := by simp [shift, h]

lemma shift_comp {m : ℕ} {e b : Fin n} {x : Fin m → Fin n} (h : ∀ i, x i ≠ e) :
    shift e b ∘ x = x := funext fun i => shift_ne (h i)

lemma comp_neg (u v : SignType) : comp (-u) (-v) = -comp u v := by
  revert u v; decide

lemma perturb_alternating (h : Alternating χ) (e b : Fin n) : Alternating (perturb χ e b) := by
  intro x i j hij
  simp only [perturb]
  rw [← Function.comp_assoc, h _ i j hij, h _ i j hij, comp_neg]

lemma perturb_eq (e b : Fin n) {x : Fin r → Fin n} (hx : χ x ≠ 0) :
    perturb χ e b x = χ x := by simp [perturb, comp, hx]

lemma cofactor_perturb (e b a : Fin n) (y : Fin r → Fin n) (k : Option (Fin r)) :
    bordered (perturb χ e b) a y k =
      comp (bordered χ a y k) (bordered χ (shift e b a) (shift e b ∘ y) k) := by
  rcases k with _ | i
  · rfl
  · simp only [bordered, Option.elim, perturb, comp_neg, Function.comp_update]

lemma entry_shift (e b a : Fin n) (y : Fin r → Fin n) (k : Option (Fin r)) :
    entry (shift e b a) (shift e b ∘ y) k = shift e b (entry a y k) := by
  rcases k with _ | i <;> rfl

/-- Moving one element infinitesimally towards another gives a chirotope. -/
theorem perturb_chirotope (h : Chirotope χ) (e b : Fin n) : Chirotope (perturb χ e b) := by
  have ha : Alternating χ := h.alternating
  refine chirotope_of_balanced ?_ (perturb_alternating ha e b) fun a x y p => ?_
  · obtain ⟨x, hx⟩ := h.nonzero
    exact ⟨x, by rwa [perturb_eq e b hx]⟩
  by_cases hr : ∃ k l, k ≠ l ∧ entry a y k = entry a y l
  · obtain ⟨k, l, hkl, he⟩ := hr
    obtain ⟨h1, h2⟩ := (perturb_alternating ha e b).cofactor_repeat a y hkl he
    have h3 : bordered (perturb χ e b) a y l * perturb χ e b (Function.update x p (entry a y l))
        = -(bordered (perturb χ e b) a y k *
          perturb χ e b (Function.update x p (entry a y k))) := by rw [h1, he, neg_mul]
    by_cases hz : bordered (perturb χ e b) a y k *
        perturb χ e b (Function.update x p (entry a y k)) = 0
    · have : ∀ m, bordered (perturb χ e b) a y m *
          perturb χ e b (Function.update x p (entry a y m)) = 0 := by
        intro m
        by_cases m1 : m = k
        · rw [m1, hz]
        by_cases m2 : m = l
        · rw [m2, h3, hz]; rfl
        rw [h2 m m1 m2, zero_mul]
      simp [SignBalanced, this]
    · have : ∀ u : SignType, u ≠ 0 → u = 1 ∨ u = -1 := by decide
      rcases this _ hz with hz | hz <;> rw [hz] at h3
      · exact balanced_of_both ⟨k, hz⟩ ⟨l, h3⟩
      · exact balanced_of_both ⟨l, h3⟩ ⟨k, hz⟩
  push Not at hr
  have hA := h.balanced a x y p
  have hB := h.balanced a (shift e b ∘ x) y p
  have hC := h.balanced (shift e b a) x (shift e b ∘ y) p
  have hD := h.balanced (shift e b a) (shift e b ∘ x) (shift e b ∘ y) p
  simp only [entry_shift] at hC hD
  have hn : ∀ f, perturb χ e b (Function.update x p f) =
      comp (χ (Function.update x p f)) (χ (Function.update (shift e b ∘ x) p (shift e b f))) :=
    fun f => by rw [perturb, Function.comp_update]
  simp only [cofactor_perturb, hn]
  by_cases hy : ∃ k, entry a y k = e
  swap
  · push Not at hy
    have h1 : shift e b a = a := shift_ne (hy none)
    have h2 : shift e b ∘ y = y := shift_comp fun i => hy (some i)
    convert hA.comp hB using 2 with k
    rw [h1, h2, shift_ne (hy k)]
    generalize bordered χ a y k = u, χ _ = v, χ (Function.update (shift e b ∘ x) p _) = w
    revert u v w; decide
  obtain ⟨k₀, hk₀⟩ := hy
  have hne : ∀ k, k ≠ k₀ → entry a y k ≠ e := fun k hk => by
    rw [← hk₀]; exact hr k k₀ hk
  have hc : bordered χ (shift e b a) (shift e b ∘ y) k₀ = bordered χ a y k₀ := by
    rcases k₀ with _ | i
    · simp only [bordered, Option.elim]
      rw [show shift e b ∘ y = y from shift_comp fun i => hne (some i) (by simp)]
    · simp only [bordered, Option.elim, ← Function.comp_update]
      rw [shift_comp]
      intro j
      by_cases hj : j = i
      · subst hj; simpa [entry] using hne none (by simp)
      · rw [Function.update_of_ne hj]
        exact hne (some j) (by simpa using hj)
  by_cases hx : ∃ q, q ≠ p ∧ x q = e
  swap
  · push Not at hx
    have hu : ∀ f, Function.update (shift e b ∘ x) p f = Function.update x p f := by
      intro f; ext q
      by_cases hq : q = p
      · subst hq; simp
      · simp [Function.update_of_ne hq, shift_ne (hx q hq)]
    simp only [hu]
    convert hA.comp hC using 2 with k
    by_cases hk : k = k₀
    · subst hk
      rw [hc]
      generalize bordered χ a y k = u, χ _ = v, χ (Function.update x p (shift e b _)) = w
      revert u v w; decide
    · rw [shift_ne (hne k hk)]
      generalize bordered χ a y k = u, χ _ = v,
        bordered χ (shift e b a) (shift e b ∘ y) k = w
      revert u v w; decide
  obtain ⟨q, hqp, hq⟩ := hx
  refine balanced_core k₀ _ _ _ _ _ _ hA hB hC hD
    (fun k hk => by rw [shift_ne (hne k hk)]) (fun k hk => by rw [shift_ne (hne k hk)]) hc ?_ ?_ ?_
  · exact ha.eq_zero hqp (by simp [Function.update_of_ne hqp, hq, hk₀])
  · exact ha.eq_zero hqp (by simp [Function.update_of_ne hqp, hq, hk₀, shift_self])
  · rw [hk₀, shift_self]
    by_cases hq' : ∃ m, m ≠ p ∧ m ≠ q ∧ x m = e
    · obtain ⟨m, m1, m2, m3⟩ := hq'
      rw [ha.eq_zero m2 (by simp [Function.update_of_ne m1, Function.update_of_ne hqp, m3, hq]),
        ha.eq_zero m2 (by simp [Function.update_of_ne m1, Function.update_of_ne hqp, m3, hq])]
      rfl
    · push Not at hq'
      rw [show Function.update (shift e b ∘ x) p e =
        Function.update x p b ∘ Equiv.swap p q from ?_, ha _ p q hqp.symm, neg_neg]
      ext m
      by_cases m1 : m = p
      · subst m1; simp [Function.update_of_ne hqp, hq]
      by_cases m2 : m = q
      · subst m2; simp [Function.update_of_ne m1, hq, shift_self]
      simp [Equiv.swap_apply_of_ne_of_ne m1 m2, Function.update_of_ne m1,
        shift_ne (hq' m m1 m2)]

lemma circuit_perturb (e b : Fin n) (f : Fin (r+1) → Fin n) (i : Fin (r+1)) :
    circuit (perturb χ e b) f i = comp (circuit χ f i) (circuit χ (shift e b ∘ f) i) := by
  simp only [circuit, perturb, Function.comp_assoc]
  rcases neg_one_pow_eq_or SignType (i : ℕ) with h | h <;> simp [h, comp_neg]

/-- Topes survive the perturbation of one element. -/
theorem perturb_tope (ha : Alternating χ) (e b : Fin n) {T : Fin n → SignType}
    (hT : Tope χ T) : Tope (perturb χ e b) T := by
  refine ⟨hT.1, fun f ⟨i₀, h0⟩ => ?_⟩
  simp only [circuit_perturb] at h0 ⊢
  by_cases hf : ∃ i, circuit χ f i ≠ 0
  · obtain ⟨⟨i, hi⟩, j, hj⟩ := hT.2 f hf
    have : ∀ u v w : SignType, u * v ≠ 0 → u * comp v w = u * v := by decide
    exact ⟨⟨i, by rw [this _ _ _ (by simp [hi]), hi]⟩,
      j, by rw [this _ _ _ (by simp [hj]), hj]⟩
  push Not at hf
  have hz : ∀ v, comp 0 v = v := by decide
  simp only [hf, hz] at h0 ⊢
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hT.2 _ ⟨i₀, h0⟩
  have hn : ∀ m u, u ≠ 0 → T ((shift e b ∘ f) m) * circuit χ (shift e b ∘ f) m = u →
      circuit χ (shift e b ∘ f) m ≠ 0 := by
    intro m u hu h1 h2; rw [h2, mul_zero] at h1; exact hu h1.symm
  have ni := hn i 1 (by decide) hi
  have nj := hn j (-1) (by decide) hj
  by_cases hr : ∃ p q, p ≠ q ∧ f p = e ∧ f q = e
  · obtain ⟨p, q, hpq, hp, hq⟩ := hr
    have hs : ∀ m, circuit χ (shift e b ∘ f) m ≠ 0 → f m = e := by
      intro m hm
      by_contra hne
      have mp : p ≠ m := by rintro rfl; exact hne hp
      have mq : q ≠ m := by rintro rfl; exact hne hq
      obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq mp
      obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq mq
      refine hm ?_
      rw [circuit, ha.eq_zero (i := p') (j := q') (by rintro rfl; exact hpq (hp'.symm.trans hq'))
        (by simp [hp', hq', hp, hq]), mul_zero]
    have hi' := hs i ni
    have hj' := hs j nj
    simp only [Function.comp_apply, hi', hj', shift_self] at hi hj
    have h1 := hT.1 e
    have key : ∀ u v c d : SignType, u ≠ 0 → v * c = 1 → v * d = -1 →
        (u * c = 1 ∧ u * d = -1) ∨ (u * d = 1 ∧ u * c = -1) := by decide
    rcases key _ _ _ _ h1 hi hj with h | h
    · exact ⟨⟨i, by rw [hi', h.1]⟩, j, by rw [hj', h.2]⟩
    · exact ⟨⟨j, by rw [hj', h.1]⟩, i, by rw [hi', h.2]⟩
  · push Not at hr
    have hs : ∀ m, circuit χ (shift e b ∘ f) m ≠ 0 → f m ≠ e := by
      intro m hm he
      refine hm ?_
      rw [← hf m, circuit, circuit, Function.comp_assoc, shift_comp]
      exact fun l => hr m _ (Fin.succAbove_ne m l).symm he
    exact ⟨⟨i, by rwa [Function.comp_apply, shift_ne (hs i ni)] at hi⟩,
      j, by rwa [Function.comp_apply, shift_ne (hs j nj)] at hj⟩

/-! ### Main statements -/

/-- A nonuniform chirotope has a signed circuit of size at most `r`. -/
theorem short_circuit {r n : ℕ} {χ : (Fin r → Fin n) → SignType} (h : Chirotope χ)
    (hu : ¬ Uniform χ) : ∃ f : Fin (r+1) → Fin n, StrictMono f ∧
      (∃ i, circuit χ f i ≠ 0) ∧ ∃ j, circuit χ f j = 0 := by
  have ha : Alternating χ := h.alternating
  obtain ⟨B, q, e, hB, he, hY⟩ := ha.exists_exchange h.nonzero hu
  have hBi := ha.injective hB
  have hS : #(insert e (univ.image B)) = r + 1 := by
    rw [card_insert_of_notMem (by simpa using he), card_image_of_injective _ hBi]; simp
  set f := (insert e (univ.image B)).orderEmbOfFin hS
  have hf : ∀ v, (∃ m, f m = v) ↔ v = e ∨ ∃ l, B l = v := fun v => by
    have := Set.ext_iff.1 (range_orderEmbOfFin _ hS) v
    simpa only [Set.mem_range, coe_insert, coe_image, coe_univ, Set.image_univ,
      Set.mem_insert_iff] using this
  have hne : ∀ i, (-1 : SignType) ^ i ≠ 0 := fun i => by
    rcases neg_one_pow_eq_or SignType i with h | h <;> rw [h] <;> decide
  obtain ⟨i, hi⟩ := (hf e).2 (Or.inl rfl)
  obtain ⟨j, hj⟩ := (hf (B q)).2 (Or.inr ⟨q, rfl⟩)
  refine ⟨f, f.strictMono, ⟨i, mul_ne_zero (hne _) ?_⟩, j, ?_⟩
  · refine mt (ha.zero_iff (f.injective.comp Fin.succAbove_right_injective) fun l => ?_).1 hB
    rcases (hf _).1 ⟨i.succAbove l, rfl⟩ with h1 | h1
    · exact absurd (f.injective (h1.trans hi.symm)) (Fin.succAbove_ne i l)
    · exact h1
  · rw [circuit, (ha.zero_iff (update_injective hBi q he) fun l => ?_).1 hY, mul_zero]
    have h1 : ∃ m, f m = Function.update B q e l ∧ m ≠ j := by
      by_cases hl : l = q
      · subst hl
        exact ⟨i, by simp [hi], by rintro rfl; exact he ⟨l, hj.symm.trans hi⟩⟩
      · obtain ⟨m, hm⟩ := (hf (B l)).2 (Or.inr ⟨l, rfl⟩)
        exact ⟨m, by simp [hm, hl], by rintro rfl; exact hl (hBi (hm.symm.trans hj))⟩
    obtain ⟨m, h2, h3⟩ := h1
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq h3
    exact ⟨l', h2⟩

/-- Every chirotope has a uniform perturbation of the same rank keeping all
its nonzero signs and all its topes. -/
theorem uniform_perturbation {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (h : Chirotope χ) : ∃ η : (Fin r → Fin n) → SignType, Chirotope η ∧ Uniform η ∧
      (∀ x, χ x ≠ 0 → η x = χ x) ∧ ∀ T, Tope χ T → Tope η T := by
  classical
  induction hm : #{x : Fin r → Fin n | Function.Injective x ∧ χ x = 0}
    using Nat.strong_induction_on generalizing χ with
  | _ m ih =>
  subst hm
  by_cases hu : Uniform χ
  · exact ⟨χ, h, hu, fun _ _ => rfl, fun _ => id⟩
  have ha : Alternating χ := h.alternating
  obtain ⟨B, q, e, hB, he, hY⟩ := ha.exists_exchange h.nonzero hu
  have hBi := ha.injective hB
  have hs : shift e (B q) ∘ Function.update B q e = B := by
    ext l
    by_cases hl : l = q
    · subst hl; simp [shift_self]
    · simp [hl, shift_ne (fun h => he ⟨l, h⟩ : B l ≠ e)]
  have hlt : #{x : Fin r → Fin n | Function.Injective x ∧ perturb χ e (B q) x = 0} <
      #{x : Fin r → Fin n | Function.Injective x ∧ χ x = 0} := by
    refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨Function.update B q e, ?_, ?_⟩)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      by_contra hc
      exact hc ((perturb_eq e (B q) hc).symm.trans hx.2)
    · simpa [hY] using update_injective hBi q he
    · simp only [mem_filter, mem_univ, true_and, not_and]
      intro _
      rwa [perturb, hs, hY, comp, ite_eq_left rfl]
  obtain ⟨η, h1, h2, h3, h4⟩ := ih _ hlt (perturb_chirotope h e (B q)) rfl
  refine ⟨η, h1, h2, fun x hx => ?_, fun T hT => h4 T (perturb_tope ha e (B q) hT)⟩
  rw [h3 x (by rwa [perturb_eq _ _ hx]), perturb_eq _ _ hx]

end RoudneffConjectureDim
