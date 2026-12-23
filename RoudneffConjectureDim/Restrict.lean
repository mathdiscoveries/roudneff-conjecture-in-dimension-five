/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Five

/-! # Restriction to at most `2d+1` hyperplanes

The last deletion and contraction of a uniform chirotope with more elements than
its rank are uniform chirotopes. From `2d+2` elements on, Pascal's rule adds up
their bounds. So the conjecture for all dimensions `d ≥ 2` and all sizes follows
from the sizes up to `2d+1` in all these dimensions. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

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

lemma update_cast (x : Fin r → Fin n) (p : Fin r) (a : Fin n) :
    Fin.castSucc ∘ Function.update x p a =
      Function.update (Fin.castSucc ∘ x) p (Fin.castSucc a) := by
  ext i
  by_cases h : i = p
  · subst h; simp
  · simp only [Function.comp_apply,Function.update_of_ne h]

lemma snoc_injective {x : Fin r → Fin n} (hx : Function.Injective x) :
    Function.Injective
      (Fin.snoc (α := fun _ => Fin (n+1)) (Fin.castSucc ∘ x) (Fin.last n)) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · intro h; simp at h; exact absurd h.symm (Fin.castSucc_lt_last _).ne
  · intro h; simp at h
  · intro h; simp at h; rw [hx h]

lemma snoc_strictMono {x : Fin r → Fin n} (hx : StrictMono x) :
    StrictMono (Fin.snoc (α := fun _ => Fin (n+1)) (Fin.castSucc ∘ x) (Fin.last n)) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · intro h; exact absurd h (Fin.le_last _).not_gt
  · intro _; simp [Fin.castSucc_lt_last]
  · intro h; simpa using hx (by simpa using h)

lemma delete_uniform {χ : (Fin r → Fin (n+1)) → SignType} (hu : Uniform χ) :
    Uniform (deleteLast χ) :=
  fun _ hx => hu _ ((Fin.castSucc_injective n).comp hx)

lemma quotient_uniform {χ : (Fin (r+1) → Fin (n+1)) → SignType} (hu : Uniform χ) :
    Uniform (quotientLast χ) :=
  fun _ hx => hu _ (snoc_injective hx)

lemma delete_chirotope {χ : (Fin r → Fin (n+1)) → SignType} (h : Chirotope χ)
    (hu : Uniform χ) (hn : r ≤ n) : Chirotope (deleteLast χ) := by
  refine ⟨⟨_,delete_uniform hu _ (Fin.castLE_injective hn)⟩,fun x i j ne => ?_,
    fun x y p hp => ?_⟩
  · exact h.alternating (Fin.castSucc ∘ x) i j ne
  · refine h.exchange _ _ p fun i => ?_
    have := hp i
    simpa only [deleteLast,update_cast,Function.comp_apply] using this

lemma quotient_chirotope {χ : (Fin (r+1) → Fin (n+1)) → SignType} (h : Chirotope χ)
    (hu : Uniform χ) (hn : r ≤ n) : Chirotope (quotientLast χ) := by
  refine ⟨⟨_,quotient_uniform hu _ (Fin.castLE_injective hn)⟩,fun x i j ne => ?_,
    fun x y p hp => ?_⟩
  · rw [quotientLast,quotientLast,← h.alternating _ i.castSucc j.castSucc (by simpa using ne)]
    congr 1
    ext1 k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
        (Fin.castSucc_lt_last _).ne']
      simp
    · have e : Equiv.swap i.castSucc j.castSucc k.castSucc = (Equiv.swap i j k).castSucc :=
        ((Fin.castSucc_injective r).map_swap i j k).symm
      simp only [Function.comp_apply,e,Fin.snoc_castSucc]
  · refine h.exchange _ _ p.castSucc fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have z : χ (Function.update (Fin.snoc (α := fun _ => Fin (n+1)) (Fin.castSucc ∘ x)
          (Fin.last n)) p.castSucc (Fin.last n)) = 0 := by
        refine repeat_zero h.alternating fun inj => ?_
        have := @inj p.castSucc (Fin.last r)
          (by simp [Function.update_of_ne (Fin.castSucc_lt_last p).ne'])
        exact (Fin.castSucc_lt_last p).ne this
      rw [Fin.snoc_last,z,zero_mul]
    · have := hp i
      simpa only [quotientLast,update_cast,Fin.snoc_update,Fin.snoc_castSucc,
        Function.comp_apply] using this

lemma delete_table (χ : (Fin r → Fin (n+1)) → SignType) {B : Finset ℕ}
    (hB : B ⊆ range n) (sz : B.card = r) : table (deleteLast χ) B = table χ B := by
  obtain ⟨x,hx,rfl⟩ := exists_mono hB sz
  have e : vals x = vals (Fin.castSucc ∘ x) := by ext i; simp [vals]
  rw [table_mono _ hx,deleteLast,e,table_mono _ ((Fin.strictMono_castSucc).comp hx)]

lemma quotient_table (χ : (Fin (r+1) → Fin (n+1)) → SignType) {B : Finset ℕ}
    (hB : B ⊆ range n) (sz : B.card = r) :
    table (quotientLast χ) B = contractLast n (table χ) B := by
  obtain ⟨x,hx,rfl⟩ := exists_mono hB sz
  have e : insert n (vals x) =
      vals (Fin.snoc (α := fun _ => Fin (n+1)) (Fin.castSucc ∘ x) (Fin.last n)) := by
    ext i; simp [vals,Fin.exists_fin_succ',eq_comm,or_comm]
  rw [table_mono _ hx,quotientLast,contractLast,e,table_mono _ (snoc_strictMono hx)]

lemma Sim.of_eq {E : Finset ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : ∀ B ⊆ E, B.card = r → η B = χ B) : Sim E E r χ η := by
  obtain ⟨σ,u,c,b,e⟩ := Sim.refl E r χ
  exact ⟨σ,u,c,b,fun B hB sz => (h B hB sz).trans (e B hB sz)⟩

/-- A uniform chirotope of rank at least two has no parallel elements. -/
lemma uniform_arrangement {χ : (Fin r → Fin n) → SignType} (hr : 2 ≤ r) (hn : r ≤ n)
    (h : Chirotope χ) (hu : Uniform χ) : Arrangement χ := by
  refine ⟨h,fun i j _ => ?_⟩
  obtain ⟨S,sub,size⟩ := exists_superset_card_eq (s := {i,j})
    (card_le_two.trans hr) (by simpa using hn)
  refine ⟨S.orderEmbOfFin size,hu _ (S.orderEmbOfFin size).injective,?_,?_⟩ <;>
    rw [range_orderEmbOfFin] <;> exact sub (by simp)

end

/-- In rank `r ≥ 4` and on more than `r` elements, the complete cells of a simple
arrangement are at most those of the deletion and the contraction of the last
element together. -/
theorem cells_recursion {s n : ℕ} (hs : 3 ≤ s) (hn : s+1 ≤ n)
    (χ : (Fin (s+1) → Fin (n+1)) → SignType) (h : Chirotope χ) (hu : Uniform χ) :
    completeCells χ ≤ completeCells (deleteLast χ) + completeCells (quotientLast χ) := by
  have cd := delete_chirotope h hu hn
  have cq := quotient_chirotope h hu (by omega)
  rw [cells_uniform (by omega) h hu,cells_uniform (by omega) cd (delete_uniform hu),
    cells_uniform hs cq (quotient_uniform hu)]
  have e₁ : number (s+1) n (table χ) = number (s+1) n (table (deleteLast χ)) :=
    (Sim.of_eq fun _ hB sz => delete_table χ hB sz).number
  have e₂ : number s n (contractLast n (table χ)) = number s n (table (quotientLast χ)) :=
    (Sim.of_eq fun _ hB sz => quotient_table χ hB sz).number
  have b : number (s+1) (n+1) (table χ) ≤
    number (s+1) n (table χ) + number s n (contractLast n (table χ)) := last_bound s n _ (by omega)
  omega

/-- In rank `r ≥ 4` a noncyclic simple arrangement of at least `r+4` elements either has
at least `r-2` complete cells fewer than the cyclic one, or some element has both
its deletion and its contraction noncyclic. -/
theorem noncyclic_minors {s n : ℕ} (hs : 3 ≤ s) (hn : s+4 ≤ n)
    (χ : (Fin (s+1) → Fin (n+1)) → SignType) (h : Chirotope χ) (hu : Uniform χ)
    (nc : ¬ Cyclic χ) : (completeCells χ : ℤ) ≤ cyclic (s+1) (n+1) - ((s:ℤ)-1) ∨
      ∃ ξ, Isomorphic χ ξ ∧ ¬ Cyclic (deleteLast ξ) ∧ ¬ Cyclic (quotientLast ξ) := by
  have nt : Noncyclic (range (n+1)) (s+1) (table χ) :=
    not_not.mp (mt (cyclic_iff (by omega) h hu).mpr nc)
  rcases split (by omega) (by omega) (table_gp h hu) nt with b | ⟨η,_,sim,_,_,n₁,n₂,_⟩
  · left
    rw [cells_uniform (by omega) h hu]
    push_cast at b; omega
  right
  obtain ⟨ξ,iso,eq⟩ := (sim_table h hu η).mp sim.symm
  have hξ := iso.chirotope h
  have uξ := iso.uniform hu
  have d (B) (hB : B ⊆ range n) (sz : B.card = s+1) : η B = table (deleteLast ξ) B := by
    rw [delete_table ξ hB sz,eq B (hB.trans (range_subset_range.mpr n.le_succ)) sz]
  have q (B) (hB : B ⊆ range n) (sz : B.card = s) :
      contractLast n η B = table (quotientLast ξ) B := by
    have out : n ∉ B := fun h => by simpa using hB h
    rw [quotient_table ξ hB sz,contractLast,contractLast,eq _ ?_ ?_]
    · exact insert_subset (by simp) (hB.trans (range_subset_range.mpr n.le_succ))
    · rw [card_insert_of_notMem out,sz]
  exact ⟨ξ,iso,
    fun k => (cyclic_iff (by omega) (delete_chirotope hξ uξ (by omega))
      (delete_uniform uξ)).mp k (nc_congr d n₁),
    fun k => (cyclic_iff hs (quotient_chirotope hξ uξ (by omega))
      (quotient_uniform uξ)).mp k (nc_congr (r := s) q n₂)⟩

/-- One more element, from `n ≥ 2s+1` to `n+1`, in rank `s+1 ≥ 4`. The bound in rank `s`
and the bound with cyclic uniqueness in rank `s+1`, both for simple arrangements of
`n` elements, add up by Pascal's rule to the strict bound for noncyclic ones. -/
theorem simple_step {s n : ℕ} (hs : 3 ≤ s) (hn : 2*s+1 ≤ n)
    (one : ∀ ψ : (Fin s → Fin n) → SignType, Arrangement ψ → Uniform ψ →
      (completeCells ψ : ℤ) ≤ cyclic s n)
    (two : ∀ ψ : (Fin (s+1) → Fin n) → SignType, Arrangement ψ → Uniform ψ →
      (completeCells ψ : ℤ) ≤ cyclic (s+1) n ∧
        ((completeCells ψ : ℤ) = cyclic (s+1) n → Cyclic ψ))
    (χ : (Fin (s+1) → Fin (n+1)) → SignType) (h : Chirotope χ) (hu : Uniform χ)
    (nc : ¬ Cyclic χ) : (completeCells χ : ℤ) < cyclic (s+1) (n+1) := by
  rcases noncyclic_minors hs (by omega) χ h hu nc with b | ⟨ξ,iso,k,_⟩
  · omega
  have hξ := iso.chirotope h
  have uξ := iso.uniform hu
  rw [iso.completeCells]
  have b := cells_recursion hs (by omega) ξ hξ uξ
  have ud := delete_uniform uξ
  have uq := quotient_uniform uξ
  have b₁ := two _ (uniform_arrangement (by omega) (by omega)
    (delete_chirotope hξ uξ (by omega)) ud) ud
  have b₂ := one _ (uniform_arrangement (by omega) (by omega)
    (quotient_chirotope hξ uξ (by omega)) uq) uq
  have ne := mt b₁.2 k
  have p := pascal (s+1) n (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at p
  omega

/-- Theorem B in rank `s+1 = d+1`, for `d ≥ 3`. The bound for simple arrangements in
rank `d` at every size `m ≥ 2d+1` and the bound with cyclic uniqueness for simple
arrangements in rank `d+1` at size `2d+1` give the conjecture in rank `d+1` at every
size `n ≥ 2d+1`. -/
theorem restriction {s : ℕ} (hs : 3 ≤ s)
    (one : ∀ m ≥ 2*s+1, ∀ ψ : (Fin s → Fin m) → SignType, Arrangement ψ → Uniform ψ →
      (completeCells ψ : ℤ) ≤ cyclic s m)
    (two : ∀ ψ : (Fin (s+1) → Fin (2*s+1)) → SignType, Arrangement ψ → Uniform ψ →
      (completeCells ψ : ℤ) ≤ cyclic (s+1) (2*s+1) ∧
        ((completeCells ψ : ℤ) = cyclic (s+1) (2*s+1) → Cyclic ψ))
    (n : ℕ) (hn : 2*s+1 ≤ n) : Conjecture (s+1) n := by
  suffices uni : ∀ η : (Fin (s+1) → Fin n) → SignType, Chirotope η → Uniform η →
      ¬ Cyclic η → (completeCells η : ℤ) < cyclic (s+1) n from
    conjecture_of_uniform (by omega) (by omega) fun _ => uni
  induction n, hn using Nat.le_induction with
  | base =>
    intro η h hu nc
    have b := two η (uniform_arrangement (by omega) (by omega) h hu) hu
    exact lt_of_le_of_ne b.1 (mt b.2 nc)
  | succ n hn ih =>
    refine simple_step hs hn (one n hn) fun ψ h hu => ?_
    by_cases k : Cyclic ψ
    · exact ⟨(cyclic_cells (by omega) h.toChirotope k).le,fun _ => k⟩
    · have := ih ψ h.toChirotope hu k
      exact ⟨this.le,fun e => absurd e this.ne⟩

/-- The conjecture for all `d ≥ 2` and `n ≥ d+1` is equivalent to its cases with
`n ≤ 2d+1`. The rank is `d+1`. -/
theorem restriction_iff :
    (∀ d n, 2 ≤ d → d+1 ≤ n → Conjecture (d+1) n) ↔
      ∀ d n, 2 ≤ d → d+1 ≤ n → n ≤ 2*d+1 → Conjecture (d+1) n := by
  refine ⟨fun h d n hd hn _ => h d n hd hn,fun h d n hd => ?_⟩
  induction d, hd using Nat.le_induction generalizing n with
  | base => exact conjecture_six 3 n le_rfl (by decide)
  | succ d hd ih =>
    intro hn
    by_cases small : n ≤ 2*(d+1)+1
    · exact h (d+1) n (by omega) hn small
    refine restriction (s := d+1) (by omega) (fun m hm ψ hψ _ => (ih m (by omega) ψ hψ).1)
      (fun ψ hψ _ => ?_) n (by omega)
    have := h (d+1) (2*(d+1)+1) (by omega) (by omega) le_rfl ψ hψ
    exact ⟨this.1,this.2.mp⟩

end RoudneffConjectureDim
