/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Table
public import Mathlib.Algebra.Ring.Parity

/-! # Deletion and contraction of one element

The rank of a deletion drops at a coloop, and the rank of a contraction drops
unless the element is a loop. `minor` covers both cases. Restriction to the
other elements carries complete topes to complete topes of the deletion. A sign
vector whose two extensions are both complete is a complete tope of the
contraction. On a ground set of at least two elements, counting the fibres of the
restriction gives the two inequalities of the recursion. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

section
variable {r n : ℕ}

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

/-- The extension of a sign vector by the sign `s` at `h`. -/
abbrev extendAt (h : Fin (n+1)) (s : SignType) (T : Fin n → SignType) : Fin (n+1) → SignType :=
  Fin.insertNth (α := fun _ => SignType) h s T

lemma extendAt_update (h : Fin (n+1)) (s : SignType) (T : Fin n → SignType) (e : Fin n) :
    Function.update (extendAt h s T) (h.succAbove e) (-extendAt h s T (h.succAbove e)) =
      extendAt h s (Function.update T e (-T e)) := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove h k with rfl|⟨j,rfl⟩
  · rw [Function.update_of_ne (Fin.succAbove_ne _ _).symm]
    simp only [extendAt,Fin.insertNth_apply_same]
  by_cases e' : j = e
  · subst e'
    simp only [extendAt,Function.update_self,Fin.insertNth_apply_succAbove]
  rw [Function.update_of_ne (Fin.succAbove_right_injective.ne e')]
  simp only [extendAt,Fin.insertNth_apply_succAbove,Function.update_of_ne e']

lemma minor_self (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) (x : Fin r → Fin n) :
    minor χ h r x = χ (h.succAbove ∘ x) := by
  unfold minor
  congr 1
  funext i
  exact dite_eq_left i.isLt

lemma minor_last (χ : (Fin (r+1) → Fin (n+1)) → SignType) (h : Fin (n+1)) (x : Fin r → Fin n) :
    minor χ h r x = χ (Fin.snoc (α := fun _ => Fin (n+1)) (h.succAbove ∘ x) h) := by
  unfold minor
  congr 1

/-- A property of the restriction and, for a coloop, of `x ↦ χ (x,h)` holds for
the deletion. -/
lemma deletion_cases {P : ∀ k, ((Fin k → Fin n) → SignType) → Prop}
    {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)}
    (keep : (∃ x : Fin r → Fin n, χ (h.succAbove ∘ x) ≠ 0) ∨ r = 0 → P r (minor χ h r))
    (drop : ∀ s, r = s+1 → (∀ x : Fin r → Fin n, χ (h.succAbove ∘ x) = 0) →
      P s (minor χ h s)) : P (deletionRank χ h) (deletion χ h) := by
  unfold deletion
  by_cases c : ∃ x : Fin r → Fin n, χ (h.succAbove ∘ x) ≠ 0
  · rw [show deletionRank χ h = r from ite_eq_left c]
    exact keep (.inl c)
  have z : ∀ x : Fin r → Fin n, χ (h.succAbove ∘ x) = 0 :=
    fun x => by_contra fun e => c ⟨x,e⟩
  rw [show deletionRank χ h = r-1 from ite_eq_right c]
  rcases Nat.eq_zero_or_pos r with e|e
  · rw [show r-1 = r by omega]
    exact keep (.inr e)
  · exact drop (r-1) (by omega) z

/-- A property of the restriction at a loop, and of `x ↦ χ (x,h)` otherwise,
holds for the contraction. -/
lemma contraction_cases {P : ∀ k, ((Fin k → Fin n) → SignType) → Prop}
    {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)}
    (loop : (∀ x : Fin r → Fin (n+1), (∃ i, x i = h) → χ x = 0) → P r (minor χ h r))
    (drop : ∀ s, r = s+1 → (∃ x : Fin r → Fin (n+1), (∃ i, x i = h) ∧ χ x ≠ 0) →
      P s (minor χ h s)) : P (contractionRank χ h) (contraction χ h) := by
  unfold contraction
  by_cases c : ∃ x : Fin r → Fin (n+1), (∃ i, x i = h) ∧ χ x ≠ 0
  · rw [show contractionRank χ h = r-1 from ite_eq_left c]
    obtain ⟨_,⟨i,_⟩,_⟩ := id c
    have := i.isLt
    exact drop (r-1) (by omega) c
  · rw [show contractionRank χ h = r from ite_eq_right c]
    exact loop fun x hx => by_contra fun e => c ⟨x,hx,e⟩

lemma tope_restrict {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)} {s : SignType}
    {T : Fin n → SignType} (t : Tope χ (extendAt h s T)) : Tope (minor χ h r) T := by
  refine ⟨fun e => ?_,fun f hf => ?_⟩
  · simpa only [extendAt,Fin.insertNth_apply_succAbove] using t.1 (h.succAbove e)
  · have e (i) : circuit (minor χ h r) f i = circuit χ (h.succAbove ∘ f) i := by
      rw [circuit,circuit,minor_self]; rfl
    simp only [e] at hf ⊢
    have := t.2 (h.succAbove ∘ f) hf
    simp only [extendAt,Function.comp_apply,Fin.insertNth_apply_succAbove] at this
    exact this

lemma circuit_last (χ : (Fin (r+1) → Fin (n+1)) → SignType) (h : Fin (n+1))
    (f : Fin (r+1) → Fin n) (i : Fin (r+1)) :
    circuit χ (Fin.snoc (α := fun _ => Fin (n+1)) (h.succAbove ∘ f) h) i.castSucc =
      circuit (minor χ h r) f i := by
  rw [circuit,circuit,minor_last,Fin.val_castSucc]
  congr 2
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Function.comp_apply,Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _),Fin.succ_last,
      Fin.snoc_last,Fin.snoc_last]
  · rw [Function.comp_apply,Fin.castSucc_succAbove_castSucc,Fin.snoc_castSucc,Fin.snoc_castSucc]
    rfl

/-- The circuit test of `χ` at `(f,h)` is that of `x ↦ χ (x,h)` at `f`, apart
from the term of `h`. -/
lemma last_test {χ : (Fin (r+1) → Fin (n+1)) → SignType} {h : Fin (n+1)}
    {T : Fin n → SignType} {s : SignType} (t : Tope χ (extendAt h s T)) (f : Fin (r+1) → Fin n)
    (hf : ∃ i, circuit (minor χ h r) f i ≠ 0) :
    ∃ c : SignType, (χ (h.succAbove ∘ f) = 0 → c = 0) ∧
      c = circuit χ (Fin.snoc (α := fun _ => Fin (n+1)) (h.succAbove ∘ f) h) (Fin.last _) ∧
      ((∃ i, T (f i) * circuit (minor χ h r) f i = 1) ∨ s * c = 1) ∧
      ((∃ i, T (f i) * circuit (minor χ h r) f i = -1) ∨ s * c = -1) := by
  let g : Fin (r+2) → Fin (n+1) := Fin.snoc (α := fun _ => Fin (n+1)) (h.succAbove ∘ f) h
  obtain ⟨i,hi⟩ := hf
  have ne : ∃ i, circuit χ g i ≠ 0 := ⟨i.castSucc,by rwa [circuit_last]⟩
  have last : extendAt h s T (g (Fin.last _)) = s := by
    simp only [g,extendAt,Fin.snoc_last,Fin.insertNth_apply_same]
  have cast (j : Fin (r+1)) : extendAt h s T (g j.castSucc) = T (f j) := by
    simp only [g,extendAt,Fin.snoc_castSucc,Function.comp_apply,Fin.insertNth_apply_succAbove]
  have one {t : SignType} (e : ∃ i, extendAt h s T (g i) * circuit χ g i = t) :
      (∃ i, T (f i) * circuit (minor χ h r) f i = t) ∨
        s * circuit χ g (Fin.last _) = t := by
    obtain ⟨j,hj⟩ := e
    induction j using Fin.lastCases with
    | last => exact .inr (by rwa [last] at hj)
    | cast j => exact .inl ⟨j,by rwa [cast,circuit_last] at hj⟩
  refine ⟨_,fun z => ?_,rfl,one (t.2 g ne).1,one (t.2 g ne).2⟩
  have e : g ∘ (Fin.last (r+1)).succAbove = h.succAbove ∘ f := by
    funext j
    rw [Function.comp_apply,Fin.succAbove_last_apply]
    exact Fin.snoc_castSucc (α := fun _ => Fin (n+1)) _ _ _
  rw [circuit,e,z,mul_zero]

lemma tope_deletion {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)} {s : SignType}
    {T : Fin n → SignType} (t : Tope χ (extendAt h s T)) : Tope (deletion χ h) T := by
  refine deletion_cases (P := fun _ η => Tope η T) (fun _ => tope_restrict t) ?_
  rintro k rfl z
  refine ⟨(tope_restrict t).1,fun f hf => ?_⟩
  obtain ⟨c,hc,_,p,m⟩ := last_test t f hf
  rw [hc (z f),mul_zero] at p m
  exact ⟨p.resolve_right (by decide),m.resolve_right (by decide)⟩

lemma complete_deletion {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)} {s : SignType}
    {T : Fin n → SignType} (t : Complete χ (extendAt h s T)) : Complete (deletion χ h) T :=
  ⟨tope_deletion t.1,fun e => tope_deletion (extendAt_update h s T e ▸ t.2 (h.succAbove e))⟩

lemma tope_contraction {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)}
    {T : Fin n → SignType} (p : Tope χ (extendAt h 1 T)) (m : Tope χ (extendAt h (-1) T)) :
    Tope (contraction χ h) T := by
  refine contraction_cases (P := fun _ η => Tope η T) (fun _ => tope_restrict p) ?_
  rintro k rfl _
  refine ⟨(tope_restrict p).1,fun f hf => ?_⟩
  obtain ⟨_,_,rfl,p₁,p₂⟩ := last_test p f hf
  obtain ⟨_,_,rfl,m₁,m₂⟩ := last_test m f hf
  have sign : ∀ a : SignType, (1 * a = 1 → -1 * a = 1 → False) ∧
      (1 * a = -1 → -1 * a = -1 → False) := by decide
  exact ⟨p₁.elim id fun a => m₁.elim id fun b => ((sign _).1 a b).elim,
    p₂.elim id fun a => m₂.elim id fun b => ((sign _).2 a b).elim⟩

lemma complete_contraction {χ : (Fin r → Fin (n+1)) → SignType} {h : Fin (n+1)}
    {T : Fin n → SignType} (p : Complete χ (extendAt h 1 T)) (m : Complete χ (extendAt h (-1) T)) :
    Complete (contraction χ h) T :=
  ⟨tope_contraction p.1 m.1,fun e => tope_contraction
    (extendAt_update h 1 T e ▸ p.2 (h.succAbove e))
    (extendAt_update h (-1) T e ▸ m.2 (h.succAbove e))⟩

lemma update_skip (h : Fin (n+1)) (x : Fin r → Fin n) (p : Fin r) (a : Fin n) :
    h.succAbove ∘ Function.update x p a =
      Function.update (h.succAbove ∘ x) p (h.succAbove a) := by
  funext i
  by_cases e : i = p
  · subst e; simp
  · simp only [Function.comp_apply,Function.update_of_ne e]

lemma snoc_skip_injective (h : Fin (n+1)) {x : Fin r → Fin n} (hx : Function.Injective x) :
    Function.Injective (Fin.snoc (α := fun _ => Fin (n+1)) (h.succAbove ∘ x) h) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · intro e; simp only [Fin.snoc_last,Fin.snoc_castSucc,Function.comp_apply] at e
    exact absurd e.symm (Fin.succAbove_ne _ _)
  · intro e; simp only [Fin.snoc_last,Fin.snoc_castSucc,Function.comp_apply] at e
    exact absurd e (Fin.succAbove_ne _ _)
  · intro e; simp only [Fin.snoc_castSucc,Function.comp_apply] at e
    rw [hx (Fin.succAbove_right_injective e)]

lemma restrict_chirotope {χ : (Fin r → Fin (n+1)) → SignType} (c : Chirotope χ) (h : Fin (n+1))
    (nz : ∃ x, minor χ h r x ≠ 0) : Chirotope (minor χ h r) := by
  refine ⟨nz,fun x i j ne => ?_,fun x y p hp => ?_⟩
  · rw [minor_self,minor_self]
    exact c.alternating (h.succAbove ∘ x) i j ne
  · rw [minor_self,minor_self]
    refine c.exchange _ _ p fun i => ?_
    have := hp i
    simpa only [minor_self,update_skip,Function.comp_apply] using this

lemma last_chirotope {χ : (Fin (r+1) → Fin (n+1)) → SignType} (c : Chirotope χ) (h : Fin (n+1))
    (nz : ∃ x, minor χ h r x ≠ 0) : Chirotope (minor χ h r) := by
  refine ⟨nz,fun x i j ne => ?_,fun x y p hp => ?_⟩
  · rw [minor_last,minor_last,← c.alternating _ i.castSucc j.castSucc (by simpa using ne)]
    congr 1
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
        (Fin.castSucc_lt_last _).ne',Fin.snoc_last,Fin.snoc_last]
    · have e : Equiv.swap i.castSucc j.castSucc k.castSucc = (Equiv.swap i j k).castSucc :=
        ((Fin.castSucc_injective r).map_swap i j k).symm
      simp only [Function.comp_apply,e,Fin.snoc_castSucc]
  · rw [minor_last,minor_last]
    refine c.exchange _ _ p.castSucc fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have z : χ (Function.update (Fin.snoc (α := fun _ => Fin (n+1)) (h.succAbove ∘ x)
          h) p.castSucc h) = 0 := by
        refine repeat_zero c.alternating fun inj => ?_
        have := @inj p.castSucc (Fin.last r)
          (by simp [Function.update_of_ne (Fin.castSucc_lt_last p).ne'])
        exact (Fin.castSucc_lt_last p).ne this
      rw [Fin.snoc_last,z,zero_mul]
    · have := hp i
      simpa only [minor_last,update_skip,Fin.snoc_update,Fin.snoc_castSucc,
        Function.comp_apply] using this

/-- A tuple avoiding `h` comes from the remaining elements. -/
lemma exists_skip {h : Fin (n+1)} {x : Fin r → Fin (n+1)} (hx : ∀ i, x i ≠ h) :
    ∃ y : Fin r → Fin n, h.succAbove ∘ y = x := by
  choose y hy using fun i => Fin.exists_succAbove_eq (hx i)
  exact ⟨y,funext hy⟩

/-- If some basis contains `h`, then `x ↦ χ (x,h)` is not zero. -/
lemma last_nonzero {χ : (Fin (r+1) → Fin (n+1)) → SignType} (c : Chirotope χ) {h : Fin (n+1)}
    {x : Fin (r+1) → Fin (n+1)} {i : Fin (r+1)} (hi : x i = h) (hx : χ x ≠ 0) :
    ∃ y, minor χ h r y ≠ 0 := by
  obtain ⟨z,hz,nz⟩ : ∃ z : Fin (r+1) → Fin (n+1), z (Fin.last r) = h ∧ χ z ≠ 0 := by
    by_cases e : i = Fin.last r
    · exact ⟨x,e ▸ hi,hx⟩
    refine ⟨x ∘ Equiv.swap i (Fin.last r),by simp [hi],?_⟩
    rw [c.alternating x _ _ e]
    exact sign_neg_ne.mpr hx
  have inj : Function.Injective z := by_contra fun e => nz (repeat_zero c.alternating e)
  obtain ⟨y,hy⟩ := exists_skip (h := h) (x := z ∘ Fin.castSucc) fun j e =>
    (Fin.castSucc_lt_last j).ne (inj (e.trans hz.symm))
  refine ⟨y,?_⟩
  rw [minor_last,hy]
  convert nz
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.snoc_last,hz]
  · rw [Fin.snoc_castSucc]; rfl

/-- The deletion of any element of an oriented matroid is an oriented matroid. -/
theorem deletion_chirotope {χ : (Fin r → Fin (n+1)) → SignType} (c : Chirotope χ)
    (h : Fin (n+1)) : Chirotope (deletion χ h) := by
  obtain ⟨x,hx⟩ := c.nonzero
  refine deletion_cases (P := fun _ η => Chirotope η) (fun k => ?_) ?_
  · refine restrict_chirotope c h ?_
    rcases k with ⟨y,hy⟩|rfl
    · exact ⟨y,by rwa [minor_self]⟩
    · exact ⟨Fin.elim0,by rwa [minor_self,Subsingleton.elim (h.succAbove ∘ Fin.elim0) x]⟩
  rintro k rfl z
  refine last_chirotope c h ?_
  by_contra e
  refine hx ?_
  obtain ⟨y,rfl⟩ := exists_skip (h := h) (x := x) fun i hi => e (last_nonzero c hi hx)
  exact z y

/-- The contraction of any element of an oriented matroid is an oriented matroid. -/
theorem contraction_chirotope {χ : (Fin r → Fin (n+1)) → SignType} (c : Chirotope χ)
    (h : Fin (n+1)) : Chirotope (contraction χ h) := by
  refine contraction_cases (P := fun _ η => Chirotope η) (fun z => ?_) ?_
  · obtain ⟨x,hx⟩ := c.nonzero
    obtain ⟨y,rfl⟩ := exists_skip (h := h) (x := x) fun i hi => hx (z x ⟨i,hi⟩)
    exact restrict_chirotope c h ⟨y,by rwa [minor_self]⟩
  rintro k rfl ⟨x,⟨i,hi⟩,hx⟩
  exact last_chirotope c h (last_nonzero c hi hx)

lemma restrict_uniform {χ : (Fin r → Fin (n+1)) → SignType} (hu : Uniform χ) (h : Fin (n+1)) :
    Uniform (minor χ h r) := fun x hx => by
  rw [minor_self]; exact hu _ (Fin.succAbove_right_injective.comp hx)

lemma last_uniform {χ : (Fin (r+1) → Fin (n+1)) → SignType} (hu : Uniform χ) (h : Fin (n+1)) :
    Uniform (minor χ h r) := fun x hx => by
  rw [minor_last]; exact hu _ (snoc_skip_injective h hx)

theorem deletion_uniform {χ : (Fin r → Fin (n+1)) → SignType} (hu : Uniform χ)
    (h : Fin (n+1)) : Uniform (deletion χ h) :=
  deletion_cases (P := fun _ η => Uniform η) (fun _ => restrict_uniform hu h)
    (by rintro k rfl _; exact last_uniform hu h)

theorem contraction_uniform {χ : (Fin r → Fin (n+1)) → SignType} (hu : Uniform χ)
    (h : Fin (n+1)) : Uniform (contraction χ h) :=
  contraction_cases (P := fun _ η => Uniform η) (fun _ => restrict_uniform hu h)
    (by rintro k rfl _; exact last_uniform hu h)

lemma complete_neg {χ : (Fin r → Fin n) → SignType} {T : Fin n → SignType}
    (t : Complete χ T) : Complete χ (fun e => -1 * T e) := by
  refine ⟨(tope_scale T (by decide)).mpr t.1,fun e => ?_⟩
  convert (tope_scale _ (by decide : (-1 : SignType) ≠ 0)).mpr (t.2 e) using 1
  funext k
  by_cases k' : k = e
  · subst k'; simp
  · simp [k']

/-- On a nonempty ground set complete topes come in opposite pairs. -/
lemma even_complete (hn : 1 ≤ n) (χ : (Fin r → Fin n) → SignType) :
    Even (Nat.card {T // Complete χ T}) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← ZMod.natCast_eq_zero_iff_even]
  rw [card_eq_sum_ones,Nat.cast_sum]
  refine sum_involution (fun T _ e => -1 * T e) (fun _ _ => by decide) (fun T hT _ eq => ?_)
    (fun T hT => ?_) (fun T _ => ?_)
  · have := congrFun eq ⟨0,hn⟩
    have t := (mem_filter.mp hT).2.1.1 ⟨0,hn⟩
    revert this t
    generalize T ⟨0,hn⟩ = s
    revert s; decide
  · exact mem_filter.mpr ⟨mem_univ _,complete_neg (mem_filter.mp hT).2⟩
  · funext e; simp

/-- Both inequalities of the recursion, for every sign map. -/
theorem double_bounds (hn : 1 ≤ n) (χ : (Fin r → Fin (n+1)) → SignType) (h : Fin (n+1)) :
    completeCells χ ≤ completeCells (deletion χ h) + doubleCells χ h ∧
      doubleCells χ h ≤ completeCells (contraction χ h) := by
  classical
  have ev := even_complete hn (deletion χ h)
  unfold completeCells doubleCells
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at ev ⊢
  let side (s : SignType) : Finset (Fin n → SignType) :=
    univ.filter fun T => Complete χ (extendAt h s T)
  let C := univ.filter fun S => Complete χ S
  let D := univ.filter fun T => Complete (deletion χ h) T
  let W := univ.filter fun T => Complete (deletion χ h) T ∧ Complete χ (extendAt h 1 T) ∧
    Complete χ (extendAt h (-1) T)
  let K := univ.filter fun T => Complete (contraction χ h) T
  have split : C ⊆ (side 1).image (extendAt h 1) ∪ (side (-1)).image (extendAt h (-1)) := by
    intro S hS
    have hS := (mem_filter.mp hS).2
    have e : extendAt h (S h) (fun j => S (h.succAbove j)) = S := by
      funext k
      rcases Fin.eq_self_or_eq_succAbove h k with rfl|⟨j,rfl⟩ <;> simp [extendAt]
    have cases : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
    rcases cases _ (hS.1.1 h) with s|s <;> rw [s] at e
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩)
  have a : C.card ≤ (side 1).card + (side (-1)).card :=
    (card_le_card split).trans
      ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  have b : (side 1 ∪ side (-1)).card ≤ D.card := card_le_card fun T hT =>
    mem_filter.mpr ⟨mem_univ _,(mem_union.mp hT).elim
      (fun t => complete_deletion (mem_filter.mp t).2)
      fun t => complete_deletion (mem_filter.mp t).2⟩
  have c : (side 1 ∩ side (-1)).card ≤ W.card := card_le_card fun T hT => by
    have p := (mem_filter.mp (mem_inter.mp hT).1).2
    have m := (mem_filter.mp (mem_inter.mp hT).2).2
    exact mem_filter.mpr ⟨mem_univ _,complete_deletion p,p,m⟩
  have d : W.card ≤ K.card := card_le_card fun T hT => by
    have t := (mem_filter.mp hT).2
    exact mem_filter.mpr ⟨mem_univ _,complete_contraction t.2.1 t.2.2⟩
  have u := card_union_add_card_inter (side 1) (side (-1))
  obtain ⟨k,hk⟩ : Even D.card := ev
  change C.card / 2 ≤ D.card / 2 + W.card / 2 ∧ W.card / 2 ≤ K.card / 2
  omega

end
end RoudneffConjectureDim
