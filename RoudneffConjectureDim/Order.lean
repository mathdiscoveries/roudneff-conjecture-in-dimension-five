/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Main
public import RoudneffConjectureDim.Short
public import RoudneffConjectureDim.Projection

/-! # The cyclic order and the sign patterns of a cyclic arrangement

In rank `r ≥ 2` and on at least `r+2` elements, the inseparable pairs of a cyclic
oriented matroid are the neighbours in its cyclic order. So the orders in which some
reorientation is alternating are the rotations and reflections of one of them. In
rank `r ≥ 3` every pattern of nonzero signs on `r` distinct elements is the
restriction of a complete tope of the alternating oriented matroid, or of a complete
tope with one element reversed. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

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

section
variable {r n : ℕ} {χ : (Fin r → Fin n) → SignType}

lemma cyclic_alternates : Cyclic χ ↔ ∃ σ u, Alternates χ σ u := by
  constructor
  · rintro ⟨_,⟨σ,u,c,u0,c0,rfl⟩,pos⟩
    exact ⟨σ,u,u0,c,c0,pos⟩
  rintro ⟨σ,u,u0,c,c0,pos⟩
  exact ⟨_,⟨σ,u,c,u0,c0,rfl⟩,pos⟩

/-- Reorientations of a reorientation. -/
lemma act_move {σ τ : Equiv.Perm (Fin n)} {u v : Fin n → SignType} {c d : SignType}
    (x : Fin r → Fin n) : act σ v d (act τ u c χ) x =
      act (τ * σ) (fun e => v e * u (σ e)) (d*c) χ x := by
  simp only [act,prod_mul_distrib,Function.comp_apply,Equiv.Perm.coe_mul,Function.comp_assoc]
  ac_rfl

lemma circuit_act {σ : Equiv.Perm (Fin n)} {u : Fin n → SignType} {c : SignType}
    (u0 : ∀ e, u e ≠ 0) (f : Fin (r+1) → Fin n) (i : Fin (r+1)) :
    circuit (act σ u c χ) f i = (c * ∏ j, u (f j)) * u (f i) * circuit χ (σ ∘ f) i := by
  have : ∀ s c p a t : SignType, a ≠ 0 → s * (c * p * t) = c * (a * p) * a * (s * t) := by
    decide
  simp only [Fin.prod_univ_succAbove _ i]
  exact this _ _ _ _ _ (u0 _)

/-- Relabelling and reorientation carry inseparable pairs to inseparable pairs. -/
lemma inseparable_act {σ : Equiv.Perm (Fin n)} {u : Fin n → SignType} {c : SignType}
    (u0 : ∀ e, u e ≠ 0) (c0 : c ≠ 0) (e f : Fin n) :
    Inseparable (act σ u c χ) e f ↔ Inseparable χ (σ e) (σ f) := by
  have K0 (g : Fin (r+1) → Fin n) : c * ∏ j, u (g j) ≠ 0 :=
    mul_ne_zero c0 (prod_ne_zero_iff.mpr fun i _ => u0 _)
  have prod : ∀ K a b s t : SignType, K ≠ 0 → K * a * s * (K * b * t) = a * b * (s * t) := by
    decide
  have back : ∀ a b s t : SignType, a ≠ 0 → b ≠ 0 → a * b * s = t → s = a * b * t := by decide
  constructor
  · rintro ⟨s,h⟩
    refine ⟨u e * u f * s,fun g i j hi hj a b => ?_⟩
    have eq : σ ∘ (σ.symm ∘ g) = g := by ext k; simp
    have gi : (σ.symm ∘ g) i = e := by simp [hi]
    have gj : (σ.symm ∘ g) j = f := by simp [hj]
    have := h (σ.symm ∘ g) i j gi gj
      (by rw [circuit_act u0,eq]; exact mul_ne_zero (mul_ne_zero (K0 _) (u0 _)) a)
      (by rw [circuit_act u0,eq]; exact mul_ne_zero (mul_ne_zero (K0 _) (u0 _)) b)
    rw [circuit_act u0,circuit_act u0,eq,prod _ _ _ _ _ (K0 _),gi,gj] at this
    exact back _ _ _ _ (u0 _) (u0 _) this
  rintro ⟨s,h⟩
  refine ⟨u e * u f * s,fun g i j hi hj a b => ?_⟩
  rw [circuit_act u0] at a b
  rw [circuit_act u0,circuit_act u0,prod _ _ _ _ _ (K0 _),hi,hj,
    h (σ ∘ g) i j (by simp [hi]) (by simp [hj]) (right_ne_zero_of_mul a)
      (right_ne_zero_of_mul b)]

lemma locate_card {f : Fin (r+1) → Fin n} (hf : Function.Injective f) (i : Fin (r+1)) :
    locate f i = (((vals f).filter (· < (f i : ℕ))).card : ZMod 2) := by
  rw [vals,filter_image,card_image_of_injective _
    (show Function.Injective fun j => (f j : ℕ) from Fin.val_injective.comp hf),locate,sum_boole]
  congr 2
  ext j
  simp only [mem_filter,mem_univ,true_and,Fin.val_fin_lt]
  exact or_iff_left fun e => e.2.ne (hf e.1)

lemma positive_table (pos : ∀ x, StrictMono x → χ x = 1) (B : Finset ℕ) : table χ B = 0 := by
  rw [table,ite_eq_right]
  rintro ⟨x,hx,_,e⟩
  rw [pos x hx] at e
  exact absurd e (by decide)

lemma positive_uniform (h : Chirotope χ) (pos : ∀ x, StrictMono x → χ x = 1) : Uniform χ :=
  h.uniform_of_increasing fun x hx => by rw [pos x hx]; decide

/-- For the alternating chirotope two distinct elements `e` and `f` are inseparable
exactly when the number of elements below `e` plus the number below `f` has the same
parity in all `(r+1)`-sets of labels containing both. -/
lemma inseparable_sets (h : Chirotope χ) (pos : ∀ x, StrictMono x → χ x = 1) {e f : Fin n}
    (ne : e ≠ f) : Inseparable χ e f ↔ ∃ t : ZMod 2, ∀ B ⊆ range n, B.card = r+1 →
      (e:ℕ) ∈ B → (f:ℕ) ∈ B →
        ((B.filter (· < (e:ℕ))).card : ZMod 2) + (B.filter (· < (f:ℕ))).card = t := by
  have hu := positive_uniform h pos
  have bit {g : Fin (r+1) → Fin n} (hg : Function.Injective g) (i) : circuit χ g i ≠ 0 ∧
      signBit (circuit χ g i) = turns g + ((vals g).filter (· < (g i : ℕ))).card := by
    have c := circuit_bit h.alternating hu (hg.comp i.succAbove_right_injective)
    exact ⟨c.1,by rw [c.2,positive_table pos,zero_add,locate_card hg]⟩
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have pair {g : Fin (r+1) → Fin n} (hg : Function.Injective g) (i j) :
      signBit (circuit χ g i * circuit χ g j) =
        ((vals g).filter (· < (g i : ℕ))).card + ((vals g).filter (· < (g j : ℕ))).card := by
    rw [bit_mul (bit hg i).1 (bit hg j).1,(bit hg i).2,(bit hg j).2]
    linear_combination two (turns g)
  constructor
  · rintro ⟨s,k⟩
    refine ⟨signBit s,fun B hB sz he hf => ?_⟩
    obtain ⟨g,hg,rfl⟩ := exists_mono hB sz
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    obtain ⟨j,_,hj⟩ := mem_image.mp hf
    rw [← hi,← hj,← pair hg.injective,k g i j (Fin.ext hi) (Fin.ext hj)
      (bit hg.injective i).1 (bit hg.injective j).1]
  rintro ⟨t,k⟩
  refine ⟨unbit t,fun g i j hi hj a b => ?_⟩
  have inj {l} (c : circuit χ g l ≠ 0) : Function.Injective (g ∘ l.succAbove) :=
    h.injective (right_ne_zero_of_mul c)
  have hg : Function.Injective g := by
    intro p q e'
    by_contra pq
    have out {l} (c : circuit χ g l ≠ 0) : p = l ∨ q = l := by
      by_contra! o
      obtain ⟨p',rfl⟩ := Fin.exists_succAbove_eq o.1
      obtain ⟨q',rfl⟩ := Fin.exists_succAbove_eq o.2
      exact pq (congrArg _ (inj c e'))
    have ij : i ≠ j := by rintro rfl; exact ne (hi.symm.trans hj)
    apply ne
    rw [← hi,← hj]
    rcases out a with rfl|rfl <;> rcases out b with rfl|rfl
    · exact (ij rfl).elim
    · exact e'
    · exact e'.symm
    · exact (ij rfl).elim
  refine (bit_inj (mul_ne_zero a b) (unbit_ne _)).mp ?_
  rw [pair hg,bit_unbit,← k (vals g) (vals_sub g) (vals_card.mpr hg)
    (mem_image.mpr ⟨i,mem_univ _,by rw [hi]⟩) (mem_image.mpr ⟨j,mem_univ _,by rw [hj]⟩),hi,hj]

end

section
variable {r n : ℕ}

/-- In the alternating chirotope of rank `r ≥ 2` on at least `r+2` elements exactly the
cyclic neighbours are inseparable. -/
lemma positive_neighbours {χ : (Fin r → Fin (n+1)) → SignType} (hr : 2 ≤ r) (hn : r+2 ≤ n+1)
    (h : Chirotope χ) (pos : ∀ x, StrictMono x → χ x = 1) {e f : Fin (n+1)} (ne : e ≠ f) :
    Inseparable χ e f ↔ f = e+1 ∨ e = f+1 := by
  wlog lt : e < f generalizing e f
  · have := this ne.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
    rw [or_comm,← this]
    constructor <;> rintro ⟨s,k⟩ <;>
      exact ⟨s,fun g i j hi hj a b => (mul_comm _ _).trans (k g j i hj hi b a)⟩
  have lt' : (e:ℕ) < f := lt
  have hf := f.isLt
  have nb : (f = e+1 ∨ e = f+1) ↔ (f:ℕ) = e+1 ∨ (e:ℕ) = 0 ∧ (f:ℕ) = n := by
    rw [Fin.ext_iff,Fin.ext_iff,Fin.val_add_one,Fin.val_add_one]
    simp only [Fin.ext_iff,Fin.val_last]
    split_ifs <;> omega
  rw [nb,inseparable_sets h pos ne]
  have split (B : Finset ℕ) (he : (e:ℕ) ∈ B) : (B.filter (· < (f:ℕ))).card =
      (B.filter (· < (e:ℕ))).card + 1 + (B.filter fun k => (e:ℕ) < k ∧ k < f).card := by
    change _ = _ + ({(e:ℕ)} : Finset ℕ).card + _
    rw [← card_union_of_disjoint,← card_union_of_disjoint]
    · congr 1
      ext k
      simp only [mem_filter,mem_union,mem_singleton]
      constructor
      · rintro ⟨a,b⟩
        rcases lt_trichotomy k e with c|c|c
        · exact .inl (.inl ⟨a,c⟩)
        · exact .inl (.inr c)
        · exact .inr ⟨a,c,b⟩
      rintro ((⟨a,b⟩|rfl)|⟨a,_,b⟩)
      · exact ⟨a,b.trans lt'⟩
      · exact ⟨he,lt'⟩
      · exact ⟨a,b⟩
    · rw [disjoint_left]
      simp only [mem_filter,mem_union,mem_singleton]
      omega
    · rw [disjoint_left]
      simp only [mem_filter,mem_singleton]
      omega
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have sum (B : Finset ℕ) (he : (e:ℕ) ∈ B) : ((B.filter (· < (e:ℕ))).card : ZMod 2) +
      (B.filter (· < (f:ℕ))).card = 1 + (B.filter fun k => (e:ℕ) < k ∧ k < f).card := by
    rw [split B he]
    push_cast
    linear_combination two ((B.filter (· < (e:ℕ))).card : ZMod 2)
  constructor
  · rintro ⟨t,k⟩
    by_contra far
    push Not at far
    obtain ⟨p,ep,pf⟩ : ∃ p, (e:ℕ) < p ∧ p < f := ⟨e+1,by omega,by omega⟩
    obtain ⟨q,hq,out⟩ : ∃ q < n+1, q < (e:ℕ) ∨ (f:ℕ) < q := by
      by_cases z : (e:ℕ) = 0
      · exact ⟨n,by omega,.inr (by have := far.2 z; omega)⟩
      · exact ⟨0,by omega,.inl (by omega)⟩
    obtain ⟨W,sub,size⟩ := exists_subset_card_eq (s := range (n+1) \ {(e:ℕ),(f:ℕ),p,q}) (n := r-2)
      (by have := le_card_sdiff {(e:ℕ),(f:ℕ),p,q} (range (n+1))
          have : ({(e:ℕ),(f:ℕ),p,q} : Finset ℕ).card ≤ 4 := card_le_four
          rw [card_range] at *
          omega)
    have w {k} (hk : k ∈ W) : k < n+1 ∧ k ≠ e ∧ k ≠ f ∧ k ≠ p ∧ k ≠ q := by
      have := mem_sdiff.mp (sub hk)
      simpa using this
    have we : (e:ℕ) ∉ W := fun h => (w h).2.1 rfl
    have wf : (f:ℕ) ∉ W := fun h => (w h).2.2.1 rfl
    have wp : p ∉ W := fun h => (w h).2.2.2.1 rfl
    have wq : q ∉ W := fun h => (w h).2.2.2.2 rfl
    have test (a : ℕ) (ha : a < n+1) (wa : a ∉ W) (ae : a ≠ e) (af : a ≠ f) :
        (1 : ZMod 2) + ((insert a W).filter fun k => (e:ℕ) < k ∧ k < f).card = t := by
      have hB : insert (e:ℕ) (insert (f:ℕ) (insert a W)) ⊆ range (n+1) := by
        intro k hk
        simp only [mem_insert] at hk
        rw [mem_range]
        rcases hk with rfl|rfl|rfl|hk
        · exact e.isLt
        · exact hf
        · exact ha
        · exact (w hk).1
      have sz : (insert (e:ℕ) (insert (f:ℕ) (insert a W))).card = r+1 := by
        rw [card_insert_of_notMem (by simp [we,ae.symm,lt'.ne]),
          card_insert_of_notMem (by simp [wf,af.symm]),card_insert_of_notMem wa]
        omega
      have := k _ hB sz (by simp) (by simp)
      rw [sum _ (by simp),filter_insert,ite_eq_right (by omega),filter_insert,
        ite_eq_right (by omega)] at this
      exact this
    have a := test p (by omega) wp (by omega) (by omega)
    have b := test q hq wq (by omega) (by omega)
    rw [filter_insert,ite_eq_left ⟨ep,pf⟩,card_insert_of_notMem (by simp [wp])] at a
    rw [filter_insert,ite_eq_right (by omega),← a] at b
    push_cast at b
    exact absurd (add_left_cancel b).symm (by
      generalize ((W.filter fun k => (e:ℕ) < k ∧ k < f).card : ZMod 2) = z
      revert z; decide)
  rintro (s|⟨z,l⟩)
  · refine ⟨1,fun B _ _ he _ => ?_⟩
    rw [sum B he,filter_eq_empty_iff.mpr (by omega)]
    simp
  refine ⟨1+(r-1:ℕ),fun B hB sz he hf' => ?_⟩
  rw [sum B he]
  congr 2
  have : (B.filter fun k => (e:ℕ) < k ∧ k < f) = (B.erase e).erase f := by
    ext k
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨by omega,by omega,a⟩
    rintro ⟨a,b,c⟩
    have := mem_range.mp (hB c)
    exact ⟨c,by omega,by omega⟩
  rw [this,card_erase_of_mem (mem_erase.mpr ⟨lt'.ne',hf'⟩),card_erase_of_mem he]
  omega

/-- A permutation of a cycle that preserves neighbours is a rotation or a reflection. -/
lemma dihedral (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n+1)))
    (h : ∀ e, τ (e+1) = τ e + 1 ∨ τ e = τ (e+1) + 1) :
    ∃ k, (∀ i, τ i = k + i) ∨ ∀ i, τ i = k - i := by
  have two (e : Fin (n+1)) : e ≠ e+1+1 := by
    intro k
    have : (1:Fin (n+1)) + 1 = 0 := by
      rw [add_assoc] at k
      exact (add_eq_left.mp k.symm)
    have v := congrArg Fin.val this
    rw [Fin.val_add_one] at v
    split_ifs at v with l
    · have := congrArg Fin.val l
      rw [Fin.val_last,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at this
      omega
    · simp at v
  refine ⟨τ 0,?_⟩
  rcases h 0 with s|s
  · left
    have key (i : Fin (n+1)) : τ i = τ 0 + i ∧ τ (i+1) = τ i + 1 := by
      induction i using Fin.induction with
      | zero => exact ⟨(add_zero _).symm,s⟩
      | succ i ih =>
        rw [← Fin.coeSucc_eq_succ]
        refine ⟨by rw [ih.2,ih.1,add_assoc],(h _).resolve_right fun b => ?_⟩
        rw [ih.2] at b
        exact two _ (τ.injective (add_right_cancel b))
    exact fun i => (key i).1
  · right
    have key (i : Fin (n+1)) : τ i = τ 0 - i ∧ τ i = τ (i+1) + 1 := by
      induction i using Fin.induction with
      | zero => exact ⟨(sub_zero _).symm,s⟩
      | succ i ih =>
        rw [← Fin.coeSucc_eq_succ]
        refine ⟨?_,(h _).resolve_left fun b => ?_⟩
        · rw [← sub_sub,← ih.1,eq_sub_iff_add_eq]; exact ih.2.symm
        rw [← ih.2] at b
        exact two _ (τ.injective b.symm)
    exact fun i => (key i).1

lemma turns_bit {χ : (Fin r → Fin (n+1)) → SignType} (h : Chirotope χ)
    (pos : ∀ x, StrictMono x → χ x = 1) (τ : Equiv.Perm (Fin (n+1)))
    (v : Fin (n+1) → ZMod 2) (c : ZMod 2)
    (eq : ∀ x : Fin r → Fin (n+1), StrictMono x → turns (τ ∘ x) = c + ∑ i, v (x i)) :
    Alternates χ τ fun e => unbit (v e) := by
  refine ⟨fun _ => unbit_ne _,unbit c,unbit_ne _,fun x hx => ?_⟩
  have hu := positive_uniform h pos
  have inj := τ.injective.comp hx.injective
  have p : ∏ i, unbit (v (x i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => unbit_ne _
  have c0 := unbit_ne c
  refine (bit_inj (mul_ne_zero (mul_ne_zero c0 p) (hu _ inj)) (by decide)).mp ?_
  rw [bit_mul (mul_ne_zero c0 p) (hu _ inj),bit_mul c0 p,bit_prod _ _ (fun _ => unbit_ne _),
    table_inj h.alternating hu inj,positive_table pos,eq x hx]
  simp only [bit_unbit]
  have two : ∀ z : ZMod 2, z + (0+z) = signBit 1 := by decide
  exact two _

/-- The number of pairs with one entry in a set and one outside, modulo two. -/
lemma cross_pairs (p : Fin r → Prop) [DecidablePred p] :
    ∑ i, ∑ j, (if p i ∧ ¬ p j then (1 : ZMod 2) else 0) =
      ∑ i, if p i then ((r : ZMod 2) + 1) else 0 := by
  have sq : ∀ z : ZMod 2, z * z = z := by decide
  have a (i j) : (if p i ∧ ¬ p j then (1 : ZMod 2) else 0) =
      (if p i then 1 else 0) * (1 - if p j then 1 else 0) := by
    by_cases a : p i <;> by_cases b : p j <;> simp [a,b]
  have b (i) : (if p i then ((r : ZMod 2) + 1) else 0) =
      (if p i then 1 else 0) * ((r:ZMod 2)+1) := by
    by_cases a : p i <;> simp [a]
  simp only [a,b,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  linear_combination -sq (∑ i, if p i then (1 : ZMod 2) else 0) -
    two (∑ i, if p i then (1 : ZMod 2) else 0)

/-- Cutting the cyclic order anywhere, in either direction, gives an order in
which a reorientation is alternating. -/
lemma rotation_alternates {χ : (Fin r → Fin (n+1)) → SignType} (h : Chirotope χ)
    (pos : ∀ x, StrictMono x → χ x = 1) (τ : Equiv.Perm (Fin (n+1))) (k : Fin (n+1))
    (hk : (∀ i, τ i = k + i) ∨ ∀ i, τ i = k - i) : ∃ u, Alternates χ τ u := by
  rcases hk with hk|hk
  · refine ⟨_,turns_bit h pos τ
      (fun i => if (k:ℕ) + i < n+1 then (r : ZMod 2) + 1 else 0) 0 fun x hx => ?_⟩
    rw [zero_add,← cross_pairs fun i => (k:ℕ) + x i < n+1,turns]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    rw [Function.comp_apply,Function.comp_apply,hk,hk,Fin.lt_def (a := k + x j),
      Fin.val_add_eq_ite,Fin.val_add_eq_ite,← hx.lt_iff_lt,Fin.lt_def]
    have := (x i).isLt
    have := (x j).isLt
    have := k.isLt
    refine propext ?_
    split_ifs <;> omega
  refine ⟨_,turns_bit h pos τ (fun i => if (i:ℕ) ≤ k then (r : ZMod 2) + 1 else 0)
    (∑ i : Fin r, ∑ j, if i < j then 1 else 0) fun x hx => ?_⟩
  rw [← cross_pairs fun i => (x i:ℕ) ≤ k,turns]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have val (a : Fin (n+1)) : (τ a : ℕ) = if (a:ℕ) ≤ k then (k:ℕ) - a else n+1+k-a := by
    rw [hk]
    split_ifs with c
    · exact Fin.coe_sub_iff_le.mpr c
    · exact Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def]; omega)
  have turn : τ (x j) < τ (x i) ↔ (if (x j:ℕ) ≤ k then (k:ℕ) - x j else n+1+k-x j) <
      if (x i:ℕ) ≤ k then (k:ℕ) - x i else n+1+k-x i := by rw [Fin.lt_def,val,val]
  have order : i < j ↔ (x i:ℕ) < x j := by rw [← hx.lt_iff_lt,Fin.lt_def]
  simp only [Function.comp_apply,turn,order]
  have := (x i).isLt
  have := (x j).isLt
  have := k.isLt
  have one : (1 : ZMod 2) + 1 = 0 := by decide
  split_ifs <;> first | omega | simp [one]

/-- In rank `r ≥ 1` and on at least `r+1` elements, reorientations that are alternating
in the same order agree up to reversing all elements. -/
lemma alternates_unique {χ : (Fin r → Fin n) → SignType} (hr : 1 ≤ r) (hn : r+1 ≤ n)
    {σ : Equiv.Perm (Fin n)} {u v : Fin n → SignType} (h : Alternates χ σ u)
    (k : Alternates χ σ v) : v = u ∨ v = -u := by
  obtain ⟨u0,c,c0,h⟩ := h
  obtain ⟨v0,d,d0,k⟩ := k
  let w : ℕ → ZMod 2 := fun i => if h : i < n then signBit (u ⟨i,h⟩ * v ⟨i,h⟩) else 0
  have wv (e : Fin n) : w e = signBit (u e * v e) := by simp [w]
  have key (B) (hB : B ⊆ range n) (sz : B.card = r) : ∑ i ∈ B, w i = signBit (c*d) := by
    obtain ⟨x,hx,rfl⟩ := exists_mono hB sz
    have add : ∑ i ∈ vals x, w i = ∑ i, w (x i) :=
      sum_image fun i _ j _ e => hx.injective (Fin.val_injective e)
    simp only [add,wv]
    rw [← bit_prod _ _ (fun _ => mul_ne_zero (u0 _) (v0 _)),prod_mul_distrib]
    have a := h x hx
    have b := k x hx
    rw [act] at a b
    have : ∀ c d p q t : SignType, c * p * t = 1 → d * q * t = 1 → p * q = c * d := by decide
    rw [this _ _ _ _ _ a b]
  have same (i j : Fin n) : w i = w j := by
    by_cases ij : (i:ℕ) = j
    · rw [ij]
    obtain ⟨W,sub,size⟩ := exists_subset_card_eq (s := range n \ {(i:ℕ),(j:ℕ)}) (n := r-1)
      (by have := le_card_sdiff {(i:ℕ),(j:ℕ)} (range n)
          have := card_le_two (a := (i:ℕ)) (b := (j:ℕ))
          rw [card_range] at *
          omega)
    have hs : W ⊆ range n := sub.trans sdiff_subset
    have wi : (i:ℕ) ∉ W := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
    have wj : (j:ℕ) ∉ W := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
    have a := key _ (insert_subset (mem_range.mpr i.isLt) hs)
      (by rw [card_insert_of_notMem wi]; omega)
    have b := key _ (insert_subset (mem_range.mpr j.isLt) hs)
      (by rw [card_insert_of_notMem wj]; omega)
    rw [sum_insert wi] at a
    rw [sum_insert wj,← a] at b
    exact (add_right_cancel b).symm
  have zero : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → signBit (a*b) = 0 → b = a := by decide
  have one : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → signBit (a*b) = 1 → b = -a := by decide
  have bits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let o : Fin n := ⟨0,by omega⟩
  rcases bits (w o) with z|z
  · exact .inl (funext fun e => zero _ _ (u0 e) (v0 e) (by rw [← wv,same e o,z]))
  · exact .inr (funext fun e => one _ _ (u0 e) (v0 e) (by rw [← wv,same e o,z]))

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
  have near {σ u} (a : Alternates χ σ u) (e f : Fin (n+1)) (ne : e ≠ f) :
      Inseparable χ (σ e) (σ f) ↔ f = e+1 ∨ e = f+1 := by
    obtain ⟨u0,c,c0,pos⟩ := a
    rw [← inseparable_act u0 c0]
    exact positive_neighbours hr hn (Isomorphic.chirotope ⟨σ,u,c,u0,c0,rfl⟩ h) pos ne
  refine ⟨near alt,fun σ => ?_,fun σ u v => alternates_unique (by omega) (by omega)⟩
  constructor
  · rintro ⟨u,a⟩
    obtain ⟨k,hk⟩ := dihedral (by omega) (ρ⁻¹ * σ) fun e => by
      have ne : e ≠ e+1 := by
        intro z
        have := congrArg Fin.val (left_eq_add.mp z)
        rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      have i := (near a e (e+1) ne).mpr (.inl rfl)
      have := (near alt (ρ⁻¹ (σ e)) (ρ⁻¹ (σ (e+1)))
        (fun q => ne (σ.injective (ρ⁻¹.injective q)))).mp (by simpa using i)
      exact this
    refine ⟨k,hk.imp (fun q i => ?_) fun q i => ?_⟩ <;>
      rw [← q i] <;> simp
  rintro ⟨k,hk⟩
  obtain ⟨w0,c,c0,pos⟩ := alt
  obtain ⟨u,u0,d,d0,p⟩ := rotation_alternates
    (Isomorphic.chirotope ⟨ρ,w,c,w0,c0,rfl⟩ h) pos (ρ⁻¹ * σ) k
    (hk.imp (fun q i => by simp [q i]) fun q i => by simp [q i])
  refine ⟨fun e => u e * w ((ρ⁻¹ * σ) e),fun e => mul_ne_zero (u0 e) (w0 _),d*c,
    mul_ne_zero d0 c0,fun x hx => ?_⟩
  have := p x hx
  rwa [act_move,mul_inv_cancel_left] at this

end

section
variable {r n : ℕ}

/-- **Sign patterns.** In the alternating oriented matroid of rank `r ≥ 3` every
pattern of nonzero signs on `r` distinct elements is the restriction of a complete
tope, or of a complete tope with one element reversed. -/
theorem pattern_extends {r n : ℕ} {χ : (Fin r → Fin n) → SignType} (hr : 3 ≤ r)
    (h : Chirotope χ) (pos : ∀ x, StrictMono x → χ x = 1)
    (z : Fin r → Fin n) (hz : Function.Injective z) (p : Fin r → SignType) (hp : ∀ i, p i ≠ 0) :
    ∃ T, Complete χ T ∧ ((∀ i, T (z i) = p i) ∨
      ∃ e, ∀ i, Function.update T e (-T e) (z i) = p i) := by
  wlog mono : StrictMono z generalizing z p
  · let π := Tuple.sort z
    obtain ⟨T,c,t⟩ := this (z ∘ π) (hz.comp π.injective) (p ∘ π) (fun _ => hp _)
      ((Tuple.monotone_sort z).strictMono_of_injective (hz.comp π.injective))
    refine ⟨T,c,t.imp (fun q i => ?_) fun ⟨e,q⟩ => ⟨e,fun i => ?_⟩⟩ <;>
      simpa using q (π.symm i)
  have hu := positive_uniform h pos
  have le := h.le
  have cells_eq : cells n (projTopes χ) = cells n (words n r) := by
    rw [projTopes_uniform h hu,← positive_topes r n (by omega)]
    congr 2
    funext B
    exact positive_table pos B
  let f : ℕ → ℕ := fun i => if h : i < r then z ⟨i,h⟩ else 0
  have fz (i : Fin r) : f i = z i := by simp [f]
  have bounds (i) (hi : i < r) : f i < n := by simp [f,hi]
  have inc : StrictMonoOn f ↑(range r) := by
    intro i hi j hj ij
    simp only [coe_range,Set.mem_Iio] at hi hj
    rw [fz ⟨i,hi⟩,fz ⟨j,hj⟩]
    exact mono (Fin.mk_lt_mk.mpr ij)
  obtain ⟨x,hx,s,s0,px⟩ := spread_surj (by omega) p hp
  -- a word close to the pattern with few changes, spread over all labels
  obtain ⟨y,hy⟩ : (words r (r-2) ∩ ball r x).Nonempty :=
    card_pos.mp (by have := short_ball r x hr hx; omega)
  obtain ⟨small,close⟩ := mem_inter.mp hy
  obtain ⟨sub,size⟩ := mem_words.mp small
  obtain ⟨back,lift⟩ := projection r n f inc bounds
  let Y := y.image f
  have hY : Y ∈ words n (r-2) := by
    refine mem_words.mpr ⟨fun k hk => ?_,card_image_le.trans_lt size⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have := mem_range.mp (sub hi)
    have a := inc (mem_range.mpr (by omega : i < r)) (mem_range.mpr (by omega : i+1 < r))
      (by omega : i < i+1)
    have b := bounds (i+1) (by omega)
    exact mem_range.mpr (by omega)
  have hY' := (mem_words.mp hY).1
  have com : Y ∈ cells n (projTopes χ) := by rw [cells_eq]; exact low_complete hr hY
  obtain ⟨w,hw,ew⟩ := lift Y x (by rw [back y sub]; exact ball_symm close)
  -- the pattern is the restriction of `w`, up to a global sign
  have res (i) (hi : i < r) : letter w (f i) = letter w (f 0) + letter x i := by
    induction i with
    | zero => rw [letter_zero,add_zero]
    | succ i ih =>
      have m : i ∈ x ↔ letter w (f i) ≠ letter w (f (i+1)) := by
        rw [← ew,projectWord,mem_filter,mem_range,and_iff_right (by omega)]
      have t : ∀ a b : ZMod 2, b = a + if a ≠ b then 1 else 0 := by decide
      rw [letter_step,← add_assoc,← ih (by omega)]
      simp only [m]
      exact t _ _
  let t := s * unbit (letter w (f 0))
  have t0 : t ≠ 0 := mul_ne_zero s0 (unbit_ne _)
  have hit (i : Fin r) : spread w t (z i) = p i := by
    have a := res i i.isLt
    rw [fz] at a
    have : ∀ s : SignType, ∀ a b : ZMod 2, s * unbit a * unbit (a+b) = s * unbit b := by decide
    rw [← px,spread,spread,a,this]
  rcases mem_insert.mp hw with rfl|hw
  · exact ⟨_,(complete_spread hY' t0).mpr com,.inl hit⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  have he := mem_range.mp he
  let q := t * unbit (if e = 0 then 1 else 0)
  have q0 : q ≠ 0 := mul_ne_zero t0 (unbit_ne _)
  refine ⟨_,(complete_spread hY' q0).mpr com,.inr ⟨⟨e,he⟩,fun i => ?_⟩⟩
  rw [← hit i]
  have test : ∀ s : SignType, ∀ a z : ZMod 2,
      -(s * unbit z * unbit a) = s * unbit (a + 1 + z) ∧
      s * unbit z * unbit a = s * unbit (a + 0 + z) := by decide
  by_cases g : z i = ⟨e,he⟩
  · rw [g,Function.update_self]
    simp only [spread,q]
    rw [letter_flip Y n e e he,ite_eq_left rfl]
    exact (test _ _ _).1
  rw [Function.update_of_ne g]
  simp only [spread,q]
  rw [letter_flip Y n e (z i) (z i).isLt,ite_eq_right fun a => g (Fin.ext a)]
  exact (test _ _ _).2

end
end RoudneffConjectureDim
