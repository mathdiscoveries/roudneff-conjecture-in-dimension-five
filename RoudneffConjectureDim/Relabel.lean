/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Pivot
public import RoudneffConjectureDim.Dual
public import RoudneffConjectureDim.Topes
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

/-- `η` on `E'` is `χ` on `E` after relabelling by `σ`, reversing the
elements with `u i = 1`, and adding the global sign `c`. The chart of the
order pulled back along `σ` accounts for listing each basis in the natural
order on both sides. -/
def Sim (E E' : Finset ℕ) (r : ℕ) (χ η : Finset ℕ → ZMod 2) : Prop :=
  ∃ (σ : ℕ → ℕ) (u : ℕ → ZMod 2) (c : ZMod 2), Set.BijOn σ ↑E' ↑E ∧
    ∀ B ⊆ E', B.card = r →
      η B = χ (B.image σ) + chart (fun i j => decide (σ i < σ j)) u c B

/-! ### Charts under relabelling -/

lemma two_zero (z : ZMod 2) : z + z = 0 := by revert z; decide

lemma chart_natural (B : Finset ℕ) : chart (fun i j => decide (i < j)) (fun _ => 0) 0 B = 0 := by
  unfold chart
  rw [zero_add]
  refine sum_eq_zero fun i _ => ?_
  rw [zero_add]
  refine sum_eq_zero fun j _ => ite_eq_right ?_
  simp only [decide_eq_true_eq]
  omega

/-- Inversion bits compose along an injective relabelling. -/
lemma pairBit_comp {M : ℕ → ℕ → Bool} {σ : ℕ → ℕ} {i j : ℕ} (ne : i ≠ j) (ns : σ i ≠ σ j)
    (anti : M (σ i) (σ j) = !M (σ j) (σ i)) :
    pairBit M (σ i) (σ j) + pairBit (fun i j => decide (σ i < σ j)) i j =
      pairBit (fun i j => M (σ i) (σ j)) i j := by
  unfold pairBit invBit
  rcases lt_or_gt_of_ne ne with g|g <;> rcases lt_or_gt_of_ne ns with h|h <;>
    simp only [g,h,not_lt_of_ge g.le,not_lt_of_ge h.le,anti,true_and,false_and,ite_false,
      decide_true,decide_false,ite_true,Bool.false_eq_true] <;>
    cases M (σ j) (σ i) <;> decide

/-- Charts compose along an injective relabelling. -/
lemma chart_comp {M : ℕ → ℕ → Bool} {σ : ℕ → ℕ} {B : Finset ℕ} (v u : ℕ → ZMod 2)
    (e c : ZMod 2) (inj : Set.InjOn σ ↑B)
    (anti : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → M (σ i) (σ j) = !M (σ j) (σ i)) :
    chart M v e (B.image σ) + chart (fun i j => decide (σ i < σ j)) u c B =
      chart (fun i j => M (σ i) (σ j)) (fun i => v (σ i) + u i) (e + c) B := by
  induction B using Finset.induction_on with
  | empty => simp [chart]
  | @insert i B hi ih =>
    have ne (j) (hj : j ∈ B) : i ≠ j := by rintro rfl; exact hi hj
    have ns (j) (hj : j ∈ B) : σ i ≠ σ j := fun h =>
      ne j hj (inj (mem_coe.mpr (mem_insert_self ..)) (mem_coe.mpr (mem_insert_of_mem hj)) h)
    have injB : Set.InjOn σ ↑B := inj.mono (coe_subset.mpr (subset_insert ..))
    have hs : σ i ∉ B.image σ := by
      rw [mem_image]
      rintro ⟨j,hj,h⟩
      exact ns j hj h.symm
    have pairs : ∑ j ∈ B, pairBit M (σ i) (σ j) +
        ∑ j ∈ B, pairBit (fun i j => decide (σ i < σ j)) i j =
          ∑ j ∈ B, pairBit (fun i j => M (σ i) (σ j)) i j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => pairBit_comp (ne j hj) (ns j hj)
        (anti i (mem_insert_self ..) j (mem_insert_of_mem hj) (ne j hj))
    rw [image_insert,chart_insert hs,chart_insert hi,chart_insert hi,sum_image injB,← pairs,
      ← ih injB (fun i hi j hj => anti i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]
    abel

lemma decide_anti {σ : ℕ → ℕ} {E : Finset ℕ} (inj : Set.InjOn σ ↑E) :
    ∀ i ∈ E, ∀ j ∈ E, i ≠ j → decide (σ i < σ j) = !decide (σ j < σ i) := by
  intro i hi j hj ne
  have : σ i ≠ σ j := fun h => ne (inj hi hj h)
  rcases lt_or_gt_of_ne this with h|h <;> simp [h,h.le]

/-- On sets of fixed size a common reorientation is a global sign. -/
lemma chart_shift (L : ℕ → ℕ → Bool) (v : ℕ → ZMod 2) (e t : ZMod 2) {r : ℕ} {B : Finset ℕ}
    (sz : B.card = r) : chart L (fun i => v i - t) (e + r * t) B = chart L v e B := by
  simp only [chart,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sz]
  ring

lemma exists_section {σ : ℕ → ℕ} {E E' : Finset ℕ} (h : Set.BijOn σ ↑E' ↑E) :
    ∃ τ : ℕ → ℕ, Set.BijOn τ ↑E ↑E' ∧ (∀ x ∈ E, σ (τ x) = x) ∧ ∀ x ∈ E', τ (σ x) = x := by
  have inv := h.invOn_invFunOn
  exact ⟨_,Set.BijOn.symm inv.symm h,fun x hx => inv.2 (mem_coe.mpr hx),
    fun x hx => inv.1 (mem_coe.mpr hx)⟩

lemma image_sub {σ : ℕ → ℕ} {E E' B : Finset ℕ} (h : Set.BijOn σ ↑E' ↑E) (hs : B ⊆ E') :
    B.image σ ⊆ E := image_subset_iff.mpr fun _ hi => h.mapsTo (hs hi)

lemma image_size {σ : ℕ → ℕ} {E E' B : Finset ℕ} (h : Set.BijOn σ ↑E' ↑E) (hs : B ⊆ E') :
    (B.image σ).card = B.card := card_image_of_injOn (h.injOn.mono (coe_subset.mpr hs))

lemma image_section {σ τ : ℕ → ℕ} {E B : Finset ℕ} (h : ∀ x ∈ E, σ (τ x) = x) (hs : B ⊆ E) :
    (B.image τ).image σ = B := by
  rw [image_image]
  exact (image_congr fun x hx => h x (hs hx)).trans image_id

theorem Sim.refl (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) : Sim E E r χ χ := by
  refine ⟨id,fun _ => 0,0,Set.bijOn_id _,fun B _ _ => ?_⟩
  rw [image_id]
  exact ((congrArg _ (chart_natural B)).trans (add_zero _)).symm

theorem Sim.symm {E E' : Finset ℕ} {r : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : Sim E E' r χ η) : Sim E' E r η χ := by
  obtain ⟨σ,u,c,hb,h⟩ := h
  obtain ⟨τ,ht,st,_⟩ := exists_section hb
  refine ⟨τ,fun i => u (τ i),c,ht,fun B hs sz => ?_⟩
  have sub := image_sub ht hs
  have anti := decide_anti hb.injOn
  have e := chart_comp (M := fun i j => decide (σ i < σ j)) u (fun i => u (τ i)) c c
    (ht.injOn.mono (coe_subset.mpr hs)) (fun i hi j hj ne =>
      anti _ (ht.mapsTo (hs hi)) _ (ht.mapsTo (hs hj)) fun g => ne (ht.injOn (hs hi) (hs hj) g))
  rw [chart_congr (M := fun i j => decide (i < j)) (v := fun _ => 0)
    (fun i hi j hj => by simp only [st i (hs hi),st j (hs hj)]) (fun _ _ => two_zero _),
    two_zero,chart_natural] at e
  rw [h _ sub ((image_size ht hs).trans sz),image_section st hs,add_assoc,e,add_zero]

theorem Sim.trans {E E' E'' : Finset ℕ} {r : ℕ} {χ η θ : Finset ℕ → ZMod 2}
    (h : Sim E E' r χ η) (k : Sim E' E'' r η θ) : Sim E E'' r χ θ := by
  obtain ⟨σ,u,c,hb,h⟩ := h
  obtain ⟨ρ,v,d,kb,k⟩ := k
  refine ⟨σ ∘ ρ,fun i => u (ρ i) + v i,c+d,hb.comp kb,fun B hs sz => ?_⟩
  have anti := decide_anti hb.injOn
  rw [k B hs sz,h _ (image_sub kb hs) ((image_size kb hs).trans sz),image_image,add_assoc,
    chart_comp (M := fun i j => decide (σ i < σ j)) u v c d (kb.injOn.mono (coe_subset.mpr hs))
      (fun i hi j hj ne => anti _ (kb.mapsTo (hs hi)) _ (kb.mapsTo (hs hj))
        fun g => ne (kb.injOn (hs hi) (hs hj) g))]
  rfl

/-- The defect of a table against a chart is carried along a relabelling. -/
lemma defect_transport {E E' B : Finset ℕ} {r : ℕ} {χ η : Finset ℕ → ZMod 2} {σ τ : ℕ → ℕ}
    {u : ℕ → ZMod 2} {c : ZMod 2} (hb : Set.BijOn σ ↑E' ↑E)
    (h : ∀ B ⊆ E', B.card = r →
      η B = χ (B.image σ) + chart (fun i j => decide (σ i < σ j)) u c B)
    (ts : ∀ x ∈ E', τ (σ x) = x) {L : ℕ → ℕ → Bool}
    (anti : ∀ i ∈ E', ∀ j ∈ E', i ≠ j → L i j = !L j i) (v : ℕ → ZMod 2) (e : ZMod 2)
    (hs : B ⊆ E') (sz : B.card = r) :
    η B - chart L v e B = χ (B.image σ) -
      chart (fun x y => L (τ x) (τ y)) (fun x => v (τ x) - u (τ x)) (e - c) (B.image σ) := by
  have k := chart_comp (M := fun x y => L (τ x) (τ y)) (fun x => v (τ x) - u (τ x)) u (e-c) c
    (hb.injOn.mono (coe_subset.mpr hs)) (fun i hi j hj ne => by
      simp only [ts i (hs hi),ts j (hs hj)]; exact anti i (hs hi) j (hs hj) ne)
  rw [sub_add_cancel,chart_congr (B := B) (L := fun i j => L (τ (σ i)) (τ (σ j))) (M := L)
    (u := fun i => v (τ (σ i)) - u (τ (σ i)) + u i) (v := v) (fun i hi j hj => by simp only [ts i (hs hi),ts j (hs hj)])
    (fun i hi => by simp only [ts i (hs hi),sub_add_cancel])] at k
  rw [h B hs sz,← k]
  abel

/-- The Grassmann-Plücker test holds for every strict linear order, without
normalizing anchors. -/
lemma gp_order {E : Finset ℕ} {r : ℕ} {χ : Finset ℕ → ZMod 2} (g : UniformGP E r χ)
    {L : ℕ → ℕ → Bool} (irr : ∀ i ∈ E, L i i = false)
    (anti : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → L i j = !L j i)
    (tr : ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, L i j → L j k → L i k) (v : ℕ → ZMod 2) (e : ZMod 2) :
    ∀ S ⊆ E, S.card + 2 = r →
    ∀ i ∈ E \ S, ∀ j ∈ E \ S, ∀ k ∈ E \ S, ∀ l ∈ E \ S,
    L i j → L j k → L k l →
    let p := fun x y => χ (insert x (insert y S)) - chart L v e (insert x (insert y S))
    ¬ (p i j + p k l = p i k + p j l + 1 ∧ p i j + p k l = p i l + p j k) := by
  intro S hS sz i hi j hj k hk l hl ij jk kl
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset E
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset {a}
  rw [mem_singleton] at hd
  let M := fun i j => if i = a then decide (j ≠ a) else L i j
  let w := fun i => if i = a then 0 else v i
  have ne (x) (hx : x ∈ E) : x ≠ a := by rintro rfl; exact ha hx
  have eq (x) (hx : x ∈ E) (y) : M x y = L x y := ite_eq_right (ne x hx)
  have mem {x} (hx : x ∈ E \ S) : x ∈ E := (mem_sdiff.mp hx).1
  have fr : Frame E a a d M w := by
    refine ⟨fun i hi => (eq i hi i).trans (irr i hi),?_,?_,?_,by simp [M,hd],by simp [w]⟩
    · intro i hi j hj; rw [eq i hi,eq j hj]; exact anti i hi j hj
    · intro i hi j hj k hk; rw [eq i hi,eq j hj,eq i hi]; exact tr i hi j hj k hk
    intro i hi _; simp [M,ne i hi]
  have key := g a a d M w e fr S hS sz i hi j hj k hk l hl (by rwa [eq i (mem hi)])
    (by rwa [eq j (mem hj)]) (by rwa [eq k (mem hk)])
  have same (x y) (hx : x ∈ E \ S) (hy : y ∈ E \ S) :
      chart M w e (insert x (insert y S)) = chart L v e (insert x (insert y S)) := by
    have hs := insert_subset (mem hx) (insert_subset (mem hy) hS)
    exact chart_congr (fun i hi j _ => eq i (hs hi) j) (fun i hi => ite_eq_right (ne i (hs hi)))
  dsimp only at key ⊢
  rwa [same i j hi hj,same k l hk hl,same i k hi hk,same j l hj hl,same i l hi hl,
    same j k hj hk] at key

theorem Sim.gp {E E' : Finset ℕ} {r : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : Sim E E' r χ η) (g : UniformGP E r χ) : UniformGP E' r η := by
  obtain ⟨σ,u,c,hb,h⟩ := h
  obtain ⟨τ,ht,st,ts⟩ := exists_section hb
  intro a b d L v e fr S hS sz i hi j hj k hk l hl ij jk kl
  have mem {x} (hx : x ∈ E' \ S) : x ∈ E' := (mem_sdiff.mp hx).1
  have out {x} (hx : x ∈ E' \ S) : x ∉ S := (mem_sdiff.mp hx).2
  have up {x} (hx : x ∈ E' \ S) : σ x ∈ E \ S.image σ := by
    refine mem_sdiff.mpr ⟨hb.mapsTo (mem hx),fun t => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_image.mp t
    exact out hx (hb.injOn (hS hy) (mem hx) e ▸ hy)
  have lift {x y} (hx : x ∈ E' \ S) (hy : y ∈ E' \ S) (t : L x y) :
      L (τ (σ x)) (τ (σ y)) := by rwa [ts x (mem hx),ts y (mem hy)]
  have key := gp_order g (L := fun x y => L (τ x) (τ y))
    (fun i hi => fr.1 _ (ht.mapsTo hi))
    (fun i hi j hj ne => fr.2.1 _ (ht.mapsTo hi) _ (ht.mapsTo hj)
      fun t => ne (ht.injOn hi hj t))
    (fun i hi j hj k hk => fr.2.2.1 _ (ht.mapsTo hi) _ (ht.mapsTo hj) _ (ht.mapsTo hk))
    (fun x => v (τ x) - u (τ x)) (e - c) (S.image σ) (image_sub hb hS)
    (by rw [image_size hb hS,sz]) _ (up hi) _ (up hj) _ (up hk) _ (up hl)
    (lift hi hj ij) (lift hj hk jk) (lift hk hl kl)
  have same {x y} (hx : x ∈ E' \ S) (hy : y ∈ E' \ S) (t : L x y) :=
    have ne : x ≠ y := by rintro rfl; rw [fr.1 x (mem hx)] at t; contradiction
    defect_transport hb h ts fr.2.1 v e (insert_subset (mem hx) (insert_subset (mem hy) hS))
      (by rw [card_insert_of_notMem (by simp [ne,out hx]),card_insert_of_notMem (out hy)]; omega)
  have ik := fr.2.2.1 _ (mem hi) _ (mem hj) _ (mem hk) ij jk
  have jl := fr.2.2.1 _ (mem hj) _ (mem hk) _ (mem hl) jk kl
  have il := fr.2.2.1 _ (mem hi) _ (mem hk) _ (mem hl) ik kl
  dsimp only at key ⊢
  simp only [← image_insert] at key
  rwa [same hi hj ij,same hk hl kl,same hi hk ik,same hj hl jl,same hi hl il,same hj hk jk]

theorem Sim.nc {E E' : Finset ℕ} {r : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : Sim E E' r χ η) (g : Noncyclic E r χ) : Noncyclic E' r η := by
  obtain ⟨σ,u,c,hb,h⟩ := h
  obtain ⟨τ,ht,st,ts⟩ := exists_section hb
  rintro a b d ha hb' hd ba da bd ⟨L,v,e,fr,eq⟩
  have inj {x y} (hx : x ∈ E') (hy : y ∈ E') (ne : x ≠ y) : σ x ≠ σ y :=
    fun t => ne (hb.injOn hx hy t)
  let w := fun x => v (τ x) - u (τ x)
  refine g (σ a) (σ b) (σ d) (hb.mapsTo ha) (hb.mapsTo hb') (hb.mapsTo hd) (inj hb' ha ba)
    (inj hd ha da) (inj hb' hd bd) ⟨fun x y => L (τ x) (τ y),fun x => w x - w (σ a),
      e - c + r * w (σ a),⟨?_,?_,?_,?_,?_,sub_self _⟩,?_⟩
  · exact fun i hi => fr.1 _ (ht.mapsTo hi)
  · exact fun i hi j hj ne => fr.2.1 _ (ht.mapsTo hi) _ (ht.mapsTo hj)
      fun t => ne (ht.injOn hi hj t)
  · exact fun i hi j hj k hk => fr.2.2.1 _ (ht.mapsTo hi) _ (ht.mapsTo hj) _ (ht.mapsTo hk)
  · intro i hi ne
    simp only [ts a ha]
    exact fr.2.2.2.1 _ (ht.mapsTo hi) fun t => ne (by rw [← t,st i hi])
  · simp only [ts b hb',ts d hd]; exact fr.2.2.2.2.1
  intro B hs sz
  have sub := image_sub ht hs
  have sz' := (image_size ht hs).trans sz
  have k := defect_transport hb h ts fr.2.1 v e sub sz'
  rw [eq _ sub sz',sub_self,image_section st hs] at k
  rw [chart_shift _ w _ _ sz]
  exact sub_eq_zero.mp k.symm

/-! ### Rank functions of linear orders -/

/-- A strict linear order on a finite set is the natural order on ranks. -/
lemma order_rank {E : Finset ℕ} {L : ℕ → ℕ → Bool} (irr : ∀ i ∈ E, L i i = false)
    (anti : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → L i j = !L j i)
    (tr : ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, L i j → L j k → L i k) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ ↑E ↑(range E.card) ∧
      ∀ i ∈ E, ∀ j ∈ E, L i j = decide (σ i < σ j) := by
  let σ := fun x => (E.filter fun y => L y x).card
  have mono (i) (hi : i ∈ E) (j) (hj : j ∈ E) (h : L i j) : σ i < σ j := by
    refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,?_⟩)
    · intro y hy
      obtain ⟨hy,t⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,tr y hy i hi j hj t h⟩
    simp [irr i hi]
  have inj : Set.InjOn σ ↑E := by
    intro i hi j hj h
    by_contra ne
    have := anti i hi j hj ne
    cases e : L j i
    · have := mono i hi j hj (by simp [this,e]); omega
    have := mono j hj i hi e; omega
  have maps : Set.MapsTo σ ↑E ↑(range E.card) := by
    intro i hi
    exact mem_coe.mpr (mem_range.mpr (card_lt_card (filter_ssubset.mpr
      ⟨i,hi,by simp [irr i hi]⟩)))
  refine ⟨σ,⟨maps,inj,surjOn_of_injOn_of_card_le σ maps inj (by simp)⟩,?_⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j; simp [irr i hi]
  have a := anti i hi j hj e
  cases h : L i j
  · have := mono j hj i hi (by simpa [h] using a)
    simp [this.le]
  simp [mono i hi j hj h]

/-- The order of a frame on `E` is isomorphic to `range E.card`. -/
lemma frame_rank {E : Finset ℕ} {a b d : ℕ} {L : ℕ → ℕ → Bool} {u : ℕ → ZMod 2}
    (h : Frame E a b d L u) : ∃ σ : ℕ → ℕ, Set.BijOn σ ↑E ↑(range E.card) ∧
      ∀ i ∈ E, ∀ j ∈ E, L i j = decide (σ i < σ j) := order_rank h.1 h.2.1 h.2.2.1

theorem noncyclic_iff {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hn : 3 ≤ n) :
    Noncyclic (range n) r χ ↔ ¬ Sim (range n) (range n) r (fun _ => 0) χ := by
  constructor
  · intro nc h
    refine h.symm.nc nc 0 1 2 (by simp; omega) (by simp; omega) (by simp; omega) (by decide)
      (by decide) (by decide) ⟨fun i j => decide (i < j),fun _ => 0,0,
        ⟨by simp,?_,?_,?_,by decide,rfl⟩,fun B _ _ => (chart_natural B).symm⟩
    · exact decide_anti (σ := id) (Set.injOn_id _)
    · intro i _ j _ k _; simp only [decide_eq_true_eq]; omega
    intro i _ ne; simp only [decide_eq_true_eq]; omega
  rintro h a b d _ _ _ _ _ _ ⟨L,u,c,fr,eq⟩
  obtain ⟨σ,hb,ord⟩ := frame_rank fr
  rw [card_range] at hb
  refine h ⟨σ,u,c,hb,fun B hs sz => ?_⟩
  rw [eq B hs sz,zero_add]
  exact chart_congr (fun i hi j hj => ord i (hs hi) j (hs hj)) fun _ _ => rfl

/-! ### Topes and complete words without a labelling order -/

/-- The sign of `s` in the circuit on `S`, multiplied by the letter at `s`. -/
def cofactor (χ : Finset ℕ → ZMod 2) (w : ℕ → ZMod 2) (S : Finset ℕ) (s : ℕ) : ZMod 2 :=
  w s + χ (S.erase s) + ∑ t ∈ S, if t < s then 1 else 0

/-- A sign word orthogonal to every circuit. -/
def Good (r n : ℕ) (χ : Finset ℕ → ZMod 2) (w : ℕ → ZMod 2) : Prop :=
  ∀ S ⊆ range n, S.card = r+1 → ¬ ∃ k, ∀ s ∈ S, cofactor χ w S s = k

/-- A good word stays good after changing it by a constant. -/
lemma Good.shift {r n : ℕ} {χ : Finset ℕ → ZMod 2} {w v : ℕ → ZMod 2} (h : Good r n χ w)
    (t : ZMod 2) (e : ∀ i < n, v i = w i + t) : Good r n χ v := by
  rintro S hs sz ⟨k,hk⟩
  refine h S hs sz ⟨k-t,fun s hS => ?_⟩
  rw [← hk s hS,cofactor,cofactor,e s (mem_range.mp (hs hS))]
  abel

lemma increasing {r : ℕ} {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1)) {i j : ℕ} (ij : i < j)
    (hj : j ≤ r) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := inc j (by omega)
    by_cases e : i = j
    · rwa [e]
    exact (ih (by omega) (by omega)).trans this

lemma increasing_inj {r : ℕ} {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1)) :
    Set.InjOn f ↑(range (r+1)) := by
  intro x hx y hy e
  have hx := mem_range.mp hx
  have hy := mem_range.mp hy
  rcases lt_trichotomy x y with h|h|h
  · have := increasing inc h (by omega); omega
  · exact h
  have := increasing inc h (by omega); omega

lemma cofactor_image {r : ℕ} {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1))
    (χ : Finset ℕ → ZMod 2) (w : ℕ → ZMod 2) {i : ℕ} (hi : i ≤ r) :
    cofactor χ w ((range (r+1)).image f) (f i) =
      w (f i) + χ (((range (r+1)).erase i).image f) + i := by
  have lt (j) (hj : j ≤ r) : f j < f i ↔ j < i := by
    rcases lt_trichotomy j i with h|h|h
    · simp [h,increasing inc h hi]
    · simp [h]
    simp [not_lt_of_ge h.le,not_lt_of_ge (increasing inc h hj).le]
  have inj := increasing_inj inc
  have er : ((range (r+1)).image f).erase (f i) = ((range (r+1)).erase i).image f := by
    ext y
    simp only [mem_erase,mem_image]
    constructor
    · rintro ⟨ne,x,hx,rfl⟩; exact ⟨x,⟨fun e => ne (e ▸ rfl),hx⟩,rfl⟩
    rintro ⟨x,⟨ne,hx⟩,rfl⟩
    exact ⟨fun e => ne (inj hx (mem_coe.mpr (mem_range.mpr (by omega))) e),x,hx,rfl⟩
  have count : ∑ j ∈ range (r+1), (if f j < f i then (1 : ZMod 2) else 0) = i := by
    rw [sum_congr rfl fun j hj => if_congr
      (lt j (by have := mem_range.mp hj; omega)) rfl rfl,sum_boole,
      show (range (r+1)).filter (· < i) = range i by ext; simp; omega,card_range]
  rw [cofactor,er,sum_image inj,count]

lemma alternates_iff (r : ℕ) (g : ℕ → ZMod 2) :
    (∀ i < r, g i ≠ g (i+1)) ↔ ∃ k, ∀ i ≤ r, g i + i = k := by
  have step : ∀ a b m : ZMod 2, a ≠ b ↔ b + (m+1) = a + m := by decide
  constructor
  · intro h
    refine ⟨g 0,fun i hi => ?_⟩
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,(step _ _ _).mp (h i hi),ih (by omega)]
  rintro ⟨k,hk⟩ i hi
  rw [step _ _ i,← Nat.cast_succ,hk _ hi,hk i hi.le]

/-- Topes are the words orthogonal to every circuit, with circuits indexed by
their supports. -/
lemma mem_topes_iff {r n : ℕ} {χ : Finset ℕ → ZMod 2} {x : Finset ℕ} :
    x ∈ topes r n χ ↔ x ⊆ range (n-1) ∧ Good r n χ (letter x) := by
  classical
  rw [topes,mem_filter,mem_powerset]
  refine and_congr_right fun _ => ?_
  have test {f : ℕ → ℕ} (inc : ∀ i < r, f i < f (i+1)) :
      (∀ i < r, polarity r χ x f i ≠ polarity r χ x f (i+1)) ↔
      ∃ k, ∀ s ∈ (range (r+1)).image f,
        cofactor χ (letter x) ((range (r+1)).image f) s = k := by
    simp only [polarity_ne]
    rw [alternates_iff r fun i => letter x (f i) + χ (((range (r+1)).erase i).image f)]
    refine exists_congr fun k => ?_
    simp only [forall_mem_image,mem_range,Nat.lt_succ_iff]
    exact forall₂_congr fun i hi => by rw [cofactor_image inc _ _ hi]
  constructor
  · rintro h S hs sz bad
    apply h
    let f := fun i => if hi : i < r+1 then S.orderEmbOfFin sz ⟨i,hi⟩ else 0
    have val (i) (hi : i < r+1) : f i = S.orderEmbOfFin sz ⟨i,hi⟩ := dite_eq_left hi
    have inc (i) (hi : i < r) : f i < f (i+1) := by
      rw [val i (by omega),val (i+1) (by omega)]
      exact (S.orderEmbOfFin sz).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have mem (i) (hi : i ≤ r) : f i ∈ S := by
      rw [val i (by omega)]; exact orderEmbOfFin_mem ..
    have im : (range (r+1)).image f = S :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi =>
        mem i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        (by rw [sz,card_image_of_injOn (increasing_inj inc),card_range])
    refine ⟨f,fun i hi => mem_range.mp (hs (mem i hi)),inc,(test inc).mpr ?_⟩
    rwa [im]
  rintro h ⟨f,lt,inc,alt⟩
  exact h _ (image_subset_iff.mpr fun i hi => mem_range.mpr
    (lt i (Nat.lt_succ_iff.mp (mem_range.mp hi))))
    (by rw [card_image_of_injOn (increasing_inj inc),card_range]) ((test inc).mp alt)

/-- Complete words, normalized to begin with zero, are the good words all of
whose single reversals are good. -/
lemma mem_cells_iff {r n : ℕ} {χ : Finset ℕ → ZMod 2} {x : Finset ℕ} :
    x ∈ cells n (topes r n χ) ↔ x ⊆ range (n-1) ∧ Good r n χ (letter x) ∧
      ∀ j < n, Good r n χ fun i => letter x i + if i = j then 1 else 0 := by
  have flip (j) : Good r n χ (letter (x ∆ mask n j)) ↔
      Good r n χ fun i => letter x i + if i = j then 1 else 0 :=
    ⟨fun h => h.shift (if j = 0 then 1 else 0) fun i hi => by
        rw [letter_flip x n j i hi,add_assoc,two_zero,add_zero],
      fun h => h.shift (if j = 0 then 1 else 0) fun i hi => letter_flip x n j i hi⟩
  rw [mem_cells,ball,insert_subset_iff,mem_topes_iff,and_assoc]
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  simp only [image_subset_iff,mem_range,mem_topes_iff,flip]
  exact forall₂_congr fun j _ => and_iff_right
    (symmDiff_subset_union.trans (union_subset hx (filter_subset ..)))

/-- The gaps at which a sign word changes. -/
def changes (n : ℕ) (w : ℕ → ZMod 2) : Finset ℕ :=
  (range (n-1)).filter fun i => w i ≠ w (i+1)

lemma letter_changes (w : ℕ → ZMod 2) {n i : ℕ} (hi : i < n) :
    letter (changes n w) i = w i + w 0 := by
  induction i with
  | zero => rw [two_zero]; simp [letter,runIndex]
  | succ i ih =>
    have step : ∀ a b c : ZMod 2, a + c + (if a ≠ b then 1 else 0) = b + c := by decide
    rw [letter_step,ih (by omega)]
    simp only [changes,mem_filter,mem_range,show i < n-1 by omega,true_and]
    exact step ..

/-- Cofactors against the relabelled table differ by a constant. -/
lemma cofactor_transport {r n : ℕ} {χ η : Finset ℕ → ZMod 2} {σ : ℕ → ℕ} {u : ℕ → ZMod 2}
    {c : ZMod 2} (hb : Set.BijOn σ ↑(range n) ↑(range n))
    (h : ∀ B ⊆ range n, B.card = r →
      η B = χ (B.image σ) + chart (fun i j => decide (σ i < σ j)) u c B)
    (w : ℕ → ZMod 2) {S : Finset ℕ} (hs : S ⊆ range n) (sz : S.card = r+1) {s : ℕ}
    (hS : s ∈ S) :
    cofactor η (fun i => w (σ i) + u i) S s = cofactor χ w (S.image σ) (σ s) +
      chart (fun i j => decide (σ i < σ j)) u c S := by
  have inj : Set.InjOn σ ↑S := hb.injOn.mono (coe_subset.mpr hs)
  have er : (S.erase s).image σ = (S.image σ).erase (σ s) := by
    ext y
    simp only [mem_erase,mem_image]
    constructor
    · rintro ⟨x,⟨ne,hx⟩,rfl⟩; exact ⟨fun e => ne (inj hx hS e),x,hx,rfl⟩
    rintro ⟨ne,x,hx,rfl⟩; exact ⟨x,⟨fun e => ne (e ▸ rfl),hx⟩,rfl⟩
  have split := chart_insert (L := fun i j => decide (σ i < σ j)) (u := u) (c := c)
    (notMem_erase s S)
  rw [insert_erase hS] at split
  have bits : (∑ j ∈ S.erase s, pairBit (fun i j => decide (σ i < σ j)) s j) +
      (∑ t ∈ S, if t < s then (1 : ZMod 2) else 0) =
        ∑ t ∈ S, if σ t < σ s then (1 : ZMod 2) else 0 := by
    rw [← add_sum_erase S _ hS,← add_sum_erase S (fun t => if σ t < σ s then (1:ZMod 2) else 0) hS]
    simp only [lt_self_iff_false,ite_false,zero_add]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨ne,ht⟩ := mem_erase.mp ht
    have ns : σ t ≠ σ s := fun e => ne (inj ht hS e)
    unfold pairBit invBit
    rcases lt_or_gt_of_ne ne with a|a <;> rcases lt_or_gt_of_ne ns with b|b <;>
      simp only [a,b,not_lt_of_ge a.le,not_lt_of_ge b.le,decide_true,decide_false,true_and,
        false_and,ite_true,ite_false,Bool.false_eq_true] <;> decide
  rw [cofactor,cofactor,h _ ((erase_subset ..).trans hs) (by rw [card_erase_of_mem hS,sz]; rfl),
    er,sum_image inj,← bits,split]
  have a := two_zero (u s)
  have b := two_zero (∑ j ∈ S.erase s, pairBit (fun i j => decide (σ i < σ j)) s j)
  grind

lemma Good.transport {r n : ℕ} {χ η : Finset ℕ → ZMod 2} {σ : ℕ → ℕ} {u : ℕ → ZMod 2}
    {c : ZMod 2} (hb : Set.BijOn σ ↑(range n) ↑(range n))
    (h : ∀ B ⊆ range n, B.card = r →
      η B = χ (B.image σ) + chart (fun i j => decide (σ i < σ j)) u c B)
    {w : ℕ → ZMod 2} (g : Good r n χ w) : Good r n η fun i => w (σ i) + u i := by
  rintro S hs sz ⟨k,hk⟩
  refine g _ (image_sub hb hs) ((image_size hb hs).trans sz)
    ⟨k - chart (fun i j => decide (σ i < σ j)) u c S,forall_mem_image.mpr fun s hS => ?_⟩
  rw [← hk s hS,cofactor_transport hb h w hs sz hS,add_sub_cancel_right]

lemma Sim.number_le {r n : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : Sim (range n) (range n) r χ η) : number r n χ ≤ number r n η := by
  obtain ⟨σ,u,c,hb,h⟩ := h
  let w := fun (x : Finset ℕ) i => letter x (σ i) + u i
  have word (x) (i) (hi : i < n) : letter (changes n (w x)) i = w x i + w x 0 :=
    letter_changes _ hi
  refine card_le_card_of_injOn (fun x => changes n (w x)) ?_ ?_
  · intro x hx
    obtain ⟨_,g,f⟩ := mem_cells_iff.mp hx
    refine mem_cells_iff.mpr ⟨filter_subset ..,(g.transport hb h).shift (w x 0) (word x),?_⟩
    intro j hj
    refine ((f (σ j) (mem_range.mp (hb.mapsTo (mem_coe.mpr (mem_range.mpr hj))))).transport
      hb h).shift (w x 0) fun i hi => ?_
    have e : σ i = σ j ↔ i = j :=
      hb.injOn.eq_iff (mem_coe.mpr (mem_range.mpr hi)) (mem_coe.mpr (mem_range.mpr hj))
    rw [word x i hi]
    simp only [e,w]
    abel
  intro x hx y hy e
  have sx := (mem_cells_iff.mp hx).1
  have sy := (mem_cells_iff.mp hy).1
  dsimp only at e
  have gap (i) (hi : i < n) : letter x i = letter y i + (w y 0 - w x 0) := by
    obtain ⟨j,hj,rfl⟩ := hb.surjOn (mem_coe.mpr (mem_range.mpr hi))
    have hj := mem_range.mp hj
    have a := word x j hj
    rw [e,word y j hj] at a
    simp only [w] at a ⊢
    grind
  have mem (z : Finset ℕ) (i : ℕ) : i ∈ z ↔ letter z (i+1) - letter z i = 1 := by
    rw [letter_step,add_sub_cancel_left]; split_ifs with t <;> simp [t]
  have iff (i) (hi : i < n-1) : i ∈ x ↔ i ∈ y := by
    rw [mem x,mem y,gap i (by omega),gap (i+1) (by omega),add_sub_add_right_eq_sub]
  ext i
  exact ⟨fun t => (iff i (mem_range.mp (sx t))).mp t,fun t => (iff i (mem_range.mp (sy t))).mpr t⟩

theorem Sim.number {r n : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : Sim (range n) (range n) r χ η) : number r n χ = number r n η :=
  le_antisymm h.number_le h.symm.number_le

end RoudneffConjectureDim
