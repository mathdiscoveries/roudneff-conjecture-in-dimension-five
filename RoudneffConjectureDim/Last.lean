/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Topes
public import RoudneffConjectureDim.Minors
public import RoudneffConjectureDim.Dual
public import RoudneffConjectureDim.Pivot

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

def contractLast (m : ℕ) (χ : Finset ℕ → ZMod 2) (B : Finset ℕ) := χ (insert m B)

lemma prior_letters {m i : ℕ} (x : Finset ℕ) (b : Bool) (hi : i < m) :
    runIndex (extend m b x) i = runIndex x i := by
  cases b
  · rfl
  unfold runIndex
  congr 1
  ext j
  simp [extend]
  omega

lemma deletion_sub (r m : ℕ) (χ : Finset ℕ → ZMod 2) (b : Bool) :
    side m b (topes r (m+1) χ) ⊆ topes r m χ := by
  classical
  intro x h
  obtain ⟨sub,h⟩ := mem_side.mp h
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,?_⟩
  rintro ⟨f,bound,inc,bad⟩
  apply (mem_filter.mp h).2
  refine ⟨f,fun i hi => (bound i hi).trans (by omega),inc,?_⟩
  intro i hi
  have := bad i hi
  simpa only [polarity,prior_letters x b (bound i hi.le),prior_letters x b (bound (i+1) hi)] using this

lemma joint_sub (r m : ℕ) (χ : Finset ℕ → ZMod 2) (hm : 1 ≤ m) :
    side m false (topes (r+1) (m+1) χ) ∩ side m true (topes (r+1) (m+1) χ) ⊆
    topes r m (contractLast m χ) := by
  classical
  intro x h
  obtain ⟨sub,left⟩ := mem_side.mp (mem_inter.mp h).1
  have right := (mem_side.mp (mem_inter.mp h).2).2
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,?_⟩
  rintro ⟨f,bound,inc,bad⟩
  let g := fun i => if i ≤ r then f i else m
  have eq (i) (hi : i ≤ r) : g i = f i := ite_eq_left hi
  have last : g (r+1) = m := ite_eq_right (by omega)
  have pol (i) (hi : i ≤ r) (b : Bool) :
      polarity (r+1) χ (extend m b x) g i = polarity r (contractLast m χ) x f i := by
    have basis : ((range (r+1+1)).erase i).image g =
        insert m (((range (r+1)).erase i).image f) := by
      rw [range_add_one,erase_insert_of_ne (by omega),image_insert,last]
      congr 1
      exact image_congr fun j hj => eq j (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2))
    unfold polarity
    rw [basis,eq _ hi,prior_letters _ _ (bound _ hi)]
    rfl
  have force (b : Bool) (good : extend m b x ∈ topes (r+1) (m+1) χ) :
      polarity r (contractLast m χ) x f r = polarity (r+1) χ (extend m b x) g (r+1) := by
    by_contra ne
    apply (mem_filter.mp good).2
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      by_cases h : i ≤ r
      · rw [eq _ h]; exact (bound i h).trans (by omega)
      rw [show i = r+1 by omega,last]; omega
    · intro i hi
      rw [eq _ (by omega)]
      by_cases h : i < r
      · rw [eq _ h]; exact inc _ h
      rw [show i = r by omega,last]; exact bound _ le_rfl
    intro i hi
    rw [pol _ (by omega)]
    by_cases h : i < r
    · rw [pol _ h]; exact bad _ h
    rwa [show i = r by omega]
  have e := (force false left).symm.trans (force true right)
  have extra : runIndex (extend m true x) m = runIndex x m + 1 := by
    have off : m-1 ∉ x := fun h => (lt_irrefl _) (mem_range.mp (sub h))
    have eq : extend m true x ∩ range m = insert (m-1) (x ∩ range m) := by
      ext i; simp [extend]; grind
    rw [runIndex,eq,card_insert_of_notMem (by simp [off])]; rfl
  unfold polarity at e
  rw [last,extra] at e
  simp only [extend,ite_false,Bool.false_eq_true] at e
  split at e <;> omega

theorem last_bound (r m : ℕ) (χ : Finset ℕ → ZMod 2) (hm : 1 ≤ m) :
    (cells (m+1) (topes (r+1) (m+1) χ)).card ≤
      (cells m (topes (r+1) m χ)).card + (cells m (topes r m (contractLast m χ))).card := by
  classical
  have mono {A B : Finset (Finset ℕ)} (sub : A ⊆ B) : (cells m A).card ≤ (cells m B).card :=
    card_le_card fun _ h => mem_cells.mpr ((mem_cells.mp h).trans sub)
  exact (deletion_contraction m _ hm (filter_subset ..)).trans
    (Nat.add_le_add (mono (union_subset (deletion_sub _ _ _ _) (deletion_sub _ _ _ _)))
      (mono (joint_sub _ _ _ hm)))

lemma gp_minor (m r : ℕ) (χ : Finset ℕ → ZMod 2) (keep : Bool)
    (gp : UniformGP (range (m+1)) (if keep then r+1 else r) χ) :
    UniformGP (range m) r (if keep then contractLast m χ else χ) := by
  intro a b d L u c frame S sub sz i hi j hj k hk l hl ij jk kl
  let M := fun x y => if x = m+1 then true else if x = m then false else
    if y = m then true else L x y
  let v := fun x => if x < m then u x else 0
  have same (x) (hx : x ∈ range m) (y) (hy : y ∈ range m) : M x y = L x y := by
    simp only [mem_range] at hx hy; unfold M; split_ifs <;> first | rfl | omega
  have ord : Frame (range (m+1)) (m+1) i j M v := by
    refine ⟨?_,?_,?_,?_,(same _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1).trans ij,by simp [v]⟩
    · intro x hx
      rw [mem_range] at hx
      by_cases e : x = m
      · simp [M,e]
      have h : x ∈ range m := mem_range.mpr (by omega)
      exact (same _ h _ h).trans (frame.1 x h)
    · intro x hx y hy ne
      simp only [mem_range] at hx hy
      by_cases e : x = m
      · simp [M,e,show y ≠ m by omega,show y ≠ m+1 by omega]
      by_cases g : y = m
      · simp [M,g,show x ≠ m by omega,show x ≠ m+1 by omega]
      have a' : x ∈ range m := mem_range.mpr (by omega)
      have b' : y ∈ range m := mem_range.mpr (by omega)
      rw [same _ a' _ b',same _ b' _ a',frame.2.1 _ a' _ b' ne]
    · intro x hx y hy z hz xy yz
      simp only [mem_range] at hx hy hz
      have ex : x < m := by unfold M at xy; split_ifs at xy <;> omega
      have ey : y < m := by unfold M at yz; split_ifs at yz <;> omega
      by_cases e : z = m
      · simp [M,e,show x ≠ m by omega,show x ≠ m+1 by omega]
      have a' := mem_range.mpr ex
      have b' := mem_range.mpr ey
      have c' := mem_range.mpr (show z < m by omega)
      rw [same _ a' _ b'] at xy
      rw [same _ b' _ c'] at yz
      rw [same _ a' _ c']
      exact frame.2.2.1 _ a' _ b' _ c' xy yz
    intro x _ _; simp [M]
  let T := if keep then insert m S else S
  have out (B : Finset ℕ) (hs : B ⊆ range m) : m ∉ B :=
    fun h => (lt_irrefl _) (mem_range.mp (hs h))
  have st : T ⊆ range (m+1) := by
    unfold T; split
    · exact insert_subset (by simp) (sub.trans (range_mono (by omega)))
    exact sub.trans (range_mono (by omega))
  have size : T.card + 2 = if keep then r+1 else r := by
    unfold T; split
    · rw [card_insert_of_notMem (out _ sub)]; omega
    exact sz
  have mem (x) (hx : x ∈ range m \ S) : x ∈ range (m+1) \ T := by
    simp only [mem_sdiff,mem_range] at hx
    unfold T; split <;> simp [hx.2,show x ≠ m by omega,show x < m+1 by omega]
  have acc := gp _ _ _ _ _ c ord T st size i (mem _ hi) j (mem _ hj) k (mem _ hk) l (mem _ hl)
    ord.2.2.2.2.1 ((same _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hk).1).trans jk)
    ((same _ (mem_sdiff.mp hk).1 _ (mem_sdiff.mp hl).1).trans kl)
  have val (x y) (hx : x ∈ range m \ S) (hy : y ∈ range m \ S) :
      χ (insert x (insert y T)) - chart M v c (insert x (insert y T)) =
      (if keep then contractLast m χ else χ) (insert x (insert y S)) -
        chart L u c (insert x (insert y S)) := by
    let B := insert x (insert y S)
    have s : B ⊆ range m := insert_subset (mem_sdiff.mp hx).1 (insert_subset (mem_sdiff.mp hy).1 sub)
    have e : chart M v c B = chart L u c B :=
      chart_congr (fun i hi j hj => same _ (s hi) _ (s hj))
        (fun i hi => ite_eq_left (mem_range.mp (s hi)))
    unfold T
    split
    · rw [show insert x (insert y (insert m S)) = insert m B by ext; simp [B]; tauto]
      rw [chart_insert (out _ s),e,sum_eq_zero]
      · simp [contractLast,v,B]
      intro z hz
      have := mem_range.mp (s hz)
      simp [pairBit,invBit,M,show ¬ m < z by omega]
    rw [show chart M v c (insert x (insert y S)) = _ from e]
  dsimp only at acc ⊢
  rwa [val i j hi hj,val k l hk hl,val i k hi hk,val j l hj hl,val i l hi hl,val j k hj hk] at acc

theorem last_gp (r m : ℕ) (χ : Finset ℕ → ZMod 2) (gp : UniformGP (range (m+1)) (r+1) χ) :
    UniformGP (range m) (r+1) χ ∧ UniformGP (range m) r (contractLast m χ) := by
  exact ⟨gp_minor _ _ χ false gp,gp_minor _ _ χ true gp⟩

end RoudneffConjectureDim
