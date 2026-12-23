/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Charts

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- No alternating description, even for one choice of anchors. -/
def Noncyclic (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) : Prop :=
  ∀ a b d, a ∈ E → b ∈ E → d ∈ E → b ≠ a → d ≠ a → b ≠ d → ¬ Fits E r a b d χ

/-- Deletion admits the alternating description with arbitrary surviving
anchors. The origin fixes rotation and the pair fixes reversal. -/
def AltDel (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) (z : ℕ) : Prop :=
  ∀ a b d, a ∈ E.erase z → b ∈ E.erase z → d ∈ E.erase z →
    b ≠ a → d ≠ a → b ≠ d → Fits (E.erase z) r a b d χ

/-- Uniform three-term Grassmann-Plücker test in ordered, reoriented
coordinates. With negative signs encoded by one, the middle product
has its sign reversed. -/
def UniformGP (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) : Prop :=
  ∀ a b d L u c, Frame E a b d L u →
    ∀ S ⊆ E, S.card + 2 = r →
    ∀ i ∈ E \ S, ∀ j ∈ E \ S, ∀ k ∈ E \ S, ∀ l ∈ E \ S,
    L i j → L j k → L k l →
    let p := fun x y => χ (insert x (insert y S)) - chart L u c (insert x (insert y S))
    ¬ (p i j + p k l = p i k + p j l + 1 ∧ p i j + p k l = p i l + p j k)

/-- One exceptional basis with no alternating in/out quadruple in the order.
Both choices of starting color are tested. -/
def IntervalError (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) : Prop :=
  ∃ a b d L u c B, Frame E a b d L u ∧ B ⊆ E ∧ B.card = r ∧
    χ B ≠ chart L u c B ∧
    (∀ W ⊆ E, W.card = r → W ≠ B → χ W = chart L u c W) ∧
    ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, ∀ l ∈ E, L i j → L j k → L k l →
      ¬ ((i ∈ B ∧ j ∉ B ∧ k ∈ B ∧ l ∉ B) ∨ (i ∉ B ∧ j ∈ B ∧ k ∉ B ∧ l ∈ B))

variable {E D : Finset ℕ} {r : ℕ} {χ : Finset ℕ → ZMod 2}

lemma join_charts (hr : 2 ≤ r) (hm : r+4 ≤ E.card) (hs : 4 ≤ D.card)
    (sub : D ⊆ E) (room : D.card+3 ≤ E.card) (h : ∀ i ∈ D, AltDel E r χ i) :
    ∃ a b d L u c, a ∈ E ∧ b ∈ E ∧ d ∈ E ∧ b ≠ a ∧ d ≠ a ∧ b ≠ d ∧
      Frame E a b d L u ∧ ∀ B ⊆ E, B.card = r → ¬ D ⊆ B → χ B = chart L u c B := by
  obtain ⟨A,sa,hc⟩ := exists_subset_card_eq (s := E \ D) (n := 3)
    (by rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp hc
  have ha := sa (show a ∈ ({a,b,d} : Finset ℕ) by simp)
  have hb := sa (show b ∈ ({a,b,d} : Finset ℕ) by simp)
  have hd := sa (show d ∈ ({a,b,d} : Finset ℕ) by simp)
  have keep {x i} (hx : x ∈ E \ D) (hi : i ∈ D) : x ∈ E.erase i :=
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi),(mem_sdiff.mp hx).1⟩
  obtain ⟨L,u,c,f,t⟩ := glue E D r a b d χ hr hm hs ha hb hd ab.symm ad.symm bd
    (fun i hi => h i hi a b d (keep ha hi) (keep hb hi) (keep hd hi) ab.symm ad.symm bd)
  exact ⟨a,b,d,L,u,c,(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,(mem_sdiff.mp hd).1,
    ab.symm,ad.symm,bd,f,t⟩

lemma at_most_rank (hr : 4 ≤ r) (hm : r+4 ≤ E.card) (nc : Noncyclic E r χ)
    (sub : D ⊆ E) (h : ∀ i ∈ D, AltDel E r χ i) : D.card ≤ r := by
  by_contra! he
  obtain ⟨W,hw,sz⟩ := exists_subset_card_eq he
  obtain ⟨a,b,d,L,u,c,ha,hb,hd,ba,da,bd,f,t⟩ :=
    join_charts (D := W) (r := r) (by omega) hm (by omega) (hw.trans sub) (by omega)
      (fun i hi => h i (hw hi))
  exact nc a b d ha hb hd ba da bd ⟨L,u,c,f, fun B sb hB =>
    t B sb hB (fun s => by have := card_le_card s; omega)⟩

lemma uncross {a b d : ℕ} {L : ℕ → ℕ → Bool} {u : ℕ → ZMod 2} {c : ZMod 2}
    (gp : UniformGP E r χ) (f : Frame E a b d L u)
    (sub : D ⊆ E) (sz : D.card = r) (neg : χ D ≠ chart L u c D)
    (pos : ∀ W ⊆ E, W.card = r → W ≠ D → χ W = chart L u c W)
    (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (k : ℕ) (hk : k ∈ E)
    (l : ℕ) (hl : l ∈ E) (ij : L i j) (jk : L j k) (kl : L k l) :
    ¬ ((i ∈ D ∧ j ∉ D ∧ k ∈ D ∧ l ∉ D) ∨ (i ∉ D ∧ j ∈ D ∧ k ∉ D ∧ l ∈ D)) := by
  have neq (x y) (hx : x ∈ E) (h : L x y) : x ≠ y := by
    rintro rfl; rw [f.1 x hx] at h; contradiction
  have ik := f.2.2.1 i hi j hj k hk ij jk
  have jl := f.2.2.1 j hj k hk l hl jk kl
  have il := f.2.2.1 i hi k hk l hl ik kl
  have nij := neq i j hi ij
  have nik := neq i k hi ik
  have nil' := neq i l hi il
  have njk := neq j k hj jk
  have njl := neq j l hj jl
  have nkl := neq k l hk kl
  let S := D \ {i,j,k,l}
  have hs : S ⊆ E := sdiff_subset.trans sub
  have si : i ∉ S := by simp [S]
  have sj : j ∉ S := by simp [S]
  have sk : k ∉ S := by simp [S]
  have sl : l ∉ S := by simp [S]
  have nz : χ D - chart L u c D = 1 := by
    have hz := sub_ne_zero.mpr neg
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hz
  intro alt
  have size : S.card + 2 = r := by
    rcases alt with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
    · have h : insert i (insert k S) = D := by ext; simp [S]; grind
      rw [← sz,← h,card_insert_of_notMem (by simp [nik,si]),card_insert_of_notMem sk]
    have h : insert j (insert l S) = D := by ext; simp [S]; grind
    rw [← sz,← h,card_insert_of_notMem (by simp [njl,sj]),card_insert_of_notMem sl]
  have good (x y) (hx : x ∈ E) (hy : y ∈ E) (sx : x ∉ S) (sy : y ∉ S) (xy : x ≠ y)
      (bad : x ∉ D ∨ y ∉ D) :
      χ (insert x (insert y S)) - chart L u c (insert x (insert y S)) = 0 := by
    rw [pos _ (insert_subset hx (insert_subset hy hs))
      (by rw [card_insert_of_notMem (by simp [xy,sx]),card_insert_of_notMem sy]; omega)
      (by intro eh; rw [← eh] at bad; simp at bad), sub_self]
  apply gp a b d L u c f S hs size i (mem_sdiff.mpr ⟨hi,si⟩) j (mem_sdiff.mpr ⟨hj,sj⟩)
    k (mem_sdiff.mpr ⟨hk,sk⟩) l (mem_sdiff.mpr ⟨hl,sl⟩) ij jk kl
  dsimp only
  rw [good i j hi hj si sj nij (by tauto), good k l hk hl sk sl nkl (by tauto),
    good i l hi hl si sl nil' (by tauto),good j k hj hk sj sk njk (by tauto)]
  rcases alt with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  · have h : insert i (insert k S) = D := by ext; simp [S]; grind
    rw [h,nz,good j l hj hl sj sl njl (Or.inl a2)]; decide
  have h : insert j (insert l S) = D := by ext; simp [S]; grind
  rw [h,nz,good i k hi hk si sk nik (Or.inl a1)]; decide

/-- For two non-alternating sign tables of complementary ranks, both at
least four, a uniform primal table either has one interval error or
has a label at which neither deletion has all the normalized charts.
For the dual table that deletion is dual to a contraction. -/
theorem dichotomy (E : Finset ℕ) (r : ℕ) (χ ψ : Finset ℕ → ZMod 2)
    (hr : 4 ≤ r) (hn : r+4 ≤ E.card) :
    (UniformGP E r χ ∧ Noncyclic E r χ ∧ Noncyclic E (E.card-r) ψ) →
    IntervalError E r χ ∨
      ∃ z ∈ E, ¬ AltDel E r χ z ∧ ¬ AltDel E (E.card-r) ψ z := by
  classical
  rintro ⟨gp,nc,nd⟩
  let A := E.filter (AltDel E (E.card-r) ψ)
  have sub : A ⊆ E := filter_subset ..
  have ha := at_most_rank (by omega) (by omega) nd sub (fun i hi => (mem_filter.mp hi).2)
  by_cases both : ∃ z ∈ E, ¬ AltDel E r χ z ∧ ¬ AltDel E (E.card-r) ψ z
  · exact Or.inr both
  left
  obtain ⟨D,sd,sz⟩ := exists_subset_card_eq (s := E \ A) (n := r)
    (by rw [card_sdiff_of_subset sub]; omega)
  have hs : D ⊆ E := sd.trans sdiff_subset
  have alt (i) (hi : i ∈ D) : AltDel E r χ i := by
    by_contra bad
    exact both ⟨i,hs hi,bad,fun t => (mem_sdiff.mp (sd hi)).2 (mem_filter.mpr ⟨hs hi,t⟩)⟩
  obtain ⟨a,b,d,L,u,c,h₁,h₂,h₃,ba,da,bd,f,t⟩ :=
    join_charts (r := r) (by omega) hn (by omega) hs (by omega) alt
  have pos (W) (hw : W ⊆ E) (hc : W.card = r) (ne : W ≠ D) : χ W = chart L u c W :=
    t W hw hc (fun h => ne (eq_of_subset_of_card_le h (by omega)).symm)
  have neg : χ D ≠ chart L u c D := by
    intro he
    apply nc a b d h₁ h₂ h₃ ba da bd
    refine ⟨L,u,c,f,?_⟩
    intro W hw hc
    by_cases e : W = D
    · rwa [e]
    exact pos W hw hc e
  exact ⟨a,b,d,L,u,c,D,f,hs,sz,neg,pos,uncross gp f hs sz neg pos⟩

end RoudneffConjectureDim
