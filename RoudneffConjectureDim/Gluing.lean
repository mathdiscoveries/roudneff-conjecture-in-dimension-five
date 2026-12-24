/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Restrict
public import RoudneffConjectureDim.Recursion

/-! # Gluing cyclic deletions and contractions

A uniform oriented matroid all of whose deletions are cyclic is cyclic when it
has at least `r+4` elements, and dually for contractions in rank at least four.
The charts of the deletions are joined into one chart of the whole table. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

section
variable {r n : ℕ}

/-- The label in the whole of the `i`-th element after leaving out `e`. -/
def skip (e i : ℕ) : ℕ := if i < e then i else i+1

lemma skip_val (e : Fin (n+1)) (i : Fin n) : (e.succAbove i : ℕ) = skip e i := by
  unfold skip Fin.succAbove
  simp only [Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> rfl

lemma skip_lt (e i j : ℕ) : skip e i < skip e j ↔ i < j := by
  unfold skip; split_ifs <;> omega

lemma skip_bij (e : Fin (n+1)) :
    Set.BijOn (skip e) ↑(range n) ↑((range (n+1)).erase (e:ℕ)) := by
  have he := e.isLt
  refine ⟨fun i hi => ?_,fun i _ j _ h => ?_,fun j hj => ?_⟩
  · have := mem_range.mp hi
    refine mem_coe.mpr (mem_erase.mpr ⟨?_,mem_range.mpr ?_⟩) <;>
      (unfold skip; split_ifs <;> omega)
  · unfold skip at h; split_ifs at h <;> omega
  · obtain ⟨ne,lt⟩ := mem_erase.mp (mem_coe.mp hj)
    have := mem_range.mp lt
    refine ⟨if j < e then j else j-1,?_,?_⟩
    · simp only [coe_range,Set.mem_Iio]; split_ifs <;> omega
    · unfold skip; split_ifs <;> omega

lemma chart_linear (u : ℕ → ZMod 2) (B : Finset ℕ) :
    chart (fun i j => decide (i < j)) u 0 B = ∑ i ∈ B, u i := by
  unfold chart
  rw [zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_zero,add_zero]
  intro j _
  refine ite_eq_right ?_
  simp only [decide_eq_true_eq]
  omega

lemma vals_skip (e : Fin (n+1)) (x : Fin r → Fin n) :
    vals (e.succAbove ∘ x) = (vals x).image (skip e) := by
  simp only [vals,image_image]
  exact image_congr fun i _ => skip_val e (x i)

/-- The table of the restriction of `χ` to the elements other than `e`, at the same
rank `r`. This restriction is the deletion of `e` when `e` is not a coloop. -/
lemma restrict_sim (χ : (Fin r → Fin (n+1)) → SignType) (e : Fin (n+1)) :
    Sim ((range (n+1)).erase (e:ℕ)) (range n) r (table χ) (table (minor χ e r)) := by
  refine ⟨skip e,fun _ => 0,0,skip_bij e,fun B hB sz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := exists_mono hB sz
  simp only [skip_lt,chart_natural,add_zero]
  rw [table_mono _ hx,minor_self,← vals_skip,
    table_mono _ ((Fin.strictMono_succAbove e).comp hx)]

lemma turns_last (e : Fin (n+1)) {x : Fin r → Fin n} (hx : StrictMono x) :
    turns (Fin.snoc (α := fun _ => Fin (n+1)) (e.succAbove ∘ x) e) =
      ∑ i ∈ vals x, if (e:ℕ) < skip e i then 1 else 0 := by
  have add (f : ℕ → ZMod 2) : ∑ i ∈ vals x, f i = ∑ i, f (x i) :=
    sum_image fun i _ j _ e => hx.injective (Fin.val_injective e)
  rw [add,turns,Fin.sum_univ_castSucc]
  have z : ∑ j : Fin (r+1), (if Fin.last r < j ∧
      Fin.snoc (α := fun _ => Fin (n+1)) (e.succAbove ∘ x) e j <
        Fin.snoc (α := fun _ => Fin (n+1)) (e.succAbove ∘ x) e (Fin.last r)
      then (1 : ZMod 2) else 0) = 0 :=
    sum_eq_zero fun j _ => ite_eq_right fun h => (Fin.le_last j).not_gt h.1
  rw [z,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc,sum_eq_zero,zero_add]
  · simp only [Fin.castSucc_lt_last,true_and,Fin.snoc_last,Fin.snoc_castSucc,
      Function.comp_apply]
    simp only [Fin.lt_def,skip_val]
  · intro j _
    refine ite_eq_right ?_
    simp only [Fin.snoc_castSucc,Function.comp_apply,Fin.castSucc_lt_castSucc_iff]
    rintro ⟨a,b⟩
    exact absurd ((Fin.strictMono_succAbove e).lt_iff_lt.mp b) (hx a).le.not_gt

/-- The table of a contraction of a uniform chirotope. -/
lemma last_sim {χ : (Fin (r+1) → Fin (n+1)) → SignType} (c : Chirotope χ) (hu : Uniform χ)
    (e : Fin (n+1)) : Sim ((range (n+1)).erase (e:ℕ)) (range n) r
      (fun B => table χ (insert (e:ℕ) B)) (table (minor χ e r)) := by
  refine ⟨skip e,fun i => if (e:ℕ) < skip e i then 1 else 0,0,skip_bij e,fun B hB sz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := exists_mono hB sz
  have v : vals (Fin.snoc (α := fun _ => Fin (n+1)) (e.succAbove ∘ x) e) =
      insert (e:ℕ) ((vals x).image (skip e)) := by
    rw [← vals_skip]
    ext i; simp [vals,Fin.exists_fin_succ',eq_comm,or_comm]
  simp only [skip_lt,chart_linear]
  rw [table_mono _ hx,minor_last,table_inj c.alternating hu (snoc_skip_injective e hx.injective),
    v,turns_last e hx]

end

variable {E : Finset ℕ} {r n : ℕ} {χ : Finset ℕ → ZMod 2}

/-- In rank `r ≥ 3` and on at least `r+4` elements, if every deletion has a chart then
the whole table has one. -/
lemma join_deletions (hr : 3 ≤ r) (hm : r+4 ≤ E.card) (h : ∀ i ∈ E, AltDel E r χ i) :
    ¬ Noncyclic E r χ := by
  intro nc
  obtain ⟨W,hw,sz⟩ := exists_subset_card_eq (show r+1 ≤ E.card by omega)
  obtain ⟨a,b,d,L,u,c,ha,hb,hd,ba,da,bd,f,t⟩ :=
    join_charts (D := W) (r := r) (by omega) hm (by omega) hw (by omega)
      (fun i hi => h i (hw hi))
  exact nc a b d ha hb hd ba da bd ⟨L,u,c,f, fun B sb hB =>
    t B sb hB (fun s => by have := card_le_card s; omega)⟩

lemma altDel_of (z : ℕ) (h : ¬ Noncyclic (E.erase z) r χ) : AltDel E r χ z :=
  not_not.mp (mt failed_deletion h)

/-- **Gluing deletions.** A uniform oriented matroid of any rank `r` on at least
`r+4` elements is cyclic if all its deletions are. -/
theorem glue_deletions {r n : ℕ} {χ : (Fin r → Fin (n+1)) → SignType} (hn : r+4 ≤ n+1)
    (c : Chirotope χ) (hu : Uniform χ) (h : ∀ e, Cyclic (deletion χ e)) : Cyclic χ := by
  by_cases low : r ≤ 2
  · exact cyclic_low_rank low c hu
  refine (cyclic_iff (by omega) c hu).mpr (join_deletions (by omega) (by rwa [card_range])
    fun i hi => altDel_of i ?_)
  let e : Fin (n+1) := ⟨i,mem_range.mp hi⟩
  have nz : χ (e.succAbove ∘ Fin.castLE (show r ≤ n by omega)) ≠ 0 :=
    hu _ (Fin.succAbove_right_injective.comp (Fin.castLE_injective _))
  have k : Cyclic (minor χ e r) := by
    refine deletion_cases (χ := χ) (h := e) (P := fun k η => Cyclic η → Cyclic (minor χ e r))
      (fun _ k => k) (fun s _ z => (nz (z _)).elim) (h e)
  exact fun nc => (cyclic_iff (by omega) (restrict_chirotope c e ⟨_,by rwa [minor_self]⟩)
    (restrict_uniform hu e)).mp k ((restrict_sim χ e).nc nc)

/-- **Gluing contractions.** A uniform oriented matroid of rank at least four is
cyclic if all its contractions are. -/
theorem glue_contractions {r n : ℕ} {χ : (Fin r → Fin (n+1)) → SignType} (hr : 4 ≤ r)
    (c : Chirotope χ) (hu : Uniform χ) (h : ∀ e, Cyclic (contraction χ e)) : Cyclic χ := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  have le := c.le
  refine (cyclic_iff (by omega) c hu).mpr ?_
  by_cases small : n+1 ≤ s+1+2
  · exact corank_two (by omega) le small (table_gp c hu)
  have card : (range (n+1)).card - (s+1) = n-s := by rw [card_range]; omega
  rw [dual_ncyclic _ _ _ (by rwa [card_range]),card]
  refine join_deletions (by omega) (by rw [card_range]; omega) fun i hi => altDel_of i ?_
  let e : Fin (n+1) := ⟨i,mem_range.mp hi⟩
  have nz : χ (Fin.snoc (α := fun _ => Fin (n+1))
      (e.succAbove ∘ Fin.castLE (show s ≤ n by omega)) e) ≠ 0 :=
    hu _ (snoc_skip_injective e (Fin.castLE_injective _))
  have k : Cyclic (minor χ e s) := by
    have q := h e
    revert q
    refine contraction_cases (χ := χ) (h := e)
      (P := fun k η => Cyclic η → Cyclic (minor χ e s))
      (fun z => (nz (z _ ⟨Fin.last s,Fin.snoc_last ..⟩)).elim) ?_
    rintro t ht _ k
    obtain rfl : t = s := by omega
    exact k
  have con : ¬ Noncyclic ((range (n+1)).erase i) s fun B => table χ (insert i B) :=
    fun nc => (cyclic_iff (by omega) (last_chirotope c e ⟨_,by rwa [minor_last]⟩)
      (last_uniform hu e)).mp k ((last_sim c hu e).nc nc)
  have size : ((range (n+1)).erase i).card = n := by rw [card_erase_of_mem hi,card_range]; rfl
  rw [dual_ncyclic _ _ _ (by omega),size] at con
  refine fun nc => con (nc_congr (fun B hB _ => ?_) nc)
  simp only [complement]
  congr 1
  ext j
  have : j ∈ B → j ≠ i ∧ j ∈ range (n+1) := fun h => mem_erase.mp (hB h)
  simp only [mem_sdiff,mem_erase,mem_insert]
  grind

end RoudneffConjectureDim
