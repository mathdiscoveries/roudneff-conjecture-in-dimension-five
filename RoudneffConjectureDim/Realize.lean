/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Table
public import RoudneffConjectureDim.Sharp
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- The determinant signs of `n` real normal vectors. They form a chirotope when the
vectors span the space. -/
noncomputable def signs {r n : ℕ} (v : Fin n → Fin r → ℝ) (x : Fin r → Fin n) : SignType :=
  SignType.sign (Matrix.det (Matrix.of fun i => v (x i)))

/-- The exchange identity for two determinants. -/
lemma exchange_det {r : ℕ} (X Y : Matrix (Fin r) (Fin r) ℝ) (p : Fin r) :
    X.det * Y.det = ∑ i, (X.updateRow p (Y i)).det * (Y.updateRow i (X p)).det := by
  have e : Y.det • X p = ∑ i, (Y.updateRow i (X p)).det • Y i := by
    have := Matrix.mulVec_cramer Y.transpose (X p)
    rw [Matrix.det_transpose] at this
    rw [← this]
    ext j
    simp [Matrix.mulVec,dotProduct,Matrix.cramer_transpose_apply,mul_comm]
  have := congrArg (fun b => X.transpose.cramer b p) e
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at this
  simp only [Matrix.cramer_transpose_apply,Matrix.updateRow_eq_self] at this
  rw [mul_comm,this]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The determinant signs of real vectors spanning the space form a chirotope. -/
theorem signs_chirotope {r n : ℕ} (v : Fin n → Fin r → ℝ) (h : ∃ x, signs v x ≠ 0) :
    Chirotope (signs v) := by
  refine ⟨h,fun x i j hij => ?_,fun x y p hp => ?_⟩
  · have e := Matrix.det_permute (Equiv.swap i j) (Matrix.of fun k => v (x k))
    rw [Equiv.Perm.sign_swap hij] at e
    have e' : (Matrix.of fun k => v ((x ∘ Equiv.swap i j) k)).det =
        -(Matrix.of fun k => v (x k)).det := by
      refine Eq.trans ?_ (e.trans (by simp))
      rfl
    unfold signs
    rw [e',Left.sign_neg]
  have row (z : Fin r → Fin n) (q : Fin r) (a : Fin n) :
      (Matrix.of fun k => v (Function.update z q a k)) =
        (Matrix.of fun k => v (z k)).updateRow q (v a) := by
    ext k l
    by_cases e : k = q
    · subst e; simp
    simp [Matrix.updateRow_ne e,Function.update_of_ne e]
  unfold signs at *
  rw [← sign_mul,sign_nonneg_iff,exchange_det _ _ p]
  refine sum_nonneg fun i _ => ?_
  have := hp i
  rwa [← sign_mul,sign_nonneg_iff,row,row] at this

/-- The signed maximal minors of an `(r+1)`-tuple of normals. -/
noncomputable def cof {r n : ℕ} (v : Fin n → Fin r → ℝ) (f : Fin (r+1) → Fin n)
    (i : Fin (r+1)) : ℝ :=
  (-1)^(i:ℕ) * (Matrix.of fun j => v (f (i.succAbove j))).det

lemma circuit_sign {r n : ℕ} (v : Fin n → Fin r → ℝ) (f : Fin (r+1) → Fin n)
    (i : Fin (r+1)) : circuit (signs v) f i = SignType.sign (cof v f i) := by
  unfold cof
  rw [sign_mul,sign_pow,Left.sign_neg,sign_one]
  rfl

/-- The determinant with an extra first column, expanded along it. -/
lemma border_det {r n : ℕ} (v : Fin n → Fin r → ℝ) (w : Fin n → ℝ) (f : Fin (r+1) → Fin n) :
    (Matrix.of fun i => (Fin.cons (w (f i)) (v (f i)) : Fin (r+1) → ℝ)).det =
      ∑ i, w (f i) * cof v f i := by
  rw [Matrix.det_succ_column_zero]
  refine sum_congr rfl fun i _ => ?_
  have e : (Matrix.of fun i => (Fin.cons (w (f i)) (v (f i)) : Fin (r+1) → ℝ)).submatrix
      i.succAbove Fin.succ = Matrix.of fun j => v (f (i.succAbove j)) := by
    ext a b; simp
  rw [e,cof]
  simp only [Matrix.of_apply,Fin.cons_zero]
  ring

/-- Cramer's dependence, paired with a point. -/
lemma cof_point {r n : ℕ} (v : Fin n → Fin r → ℝ) (f : Fin (r+1) → Fin n) (y : Fin r → ℝ) :
    ∑ i, (∑ k, v (f i) k * y k) * cof v f i = 0 := by
  rw [← border_det v (fun e => ∑ k, v e k * y k),← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Fin.cons (-1) y,fun h => by simpa using congrFun h 0,?_⟩
  ext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- The real number `1` where `T` is positive, and `-1` where it is negative or zero. -/
noncomputable def unitOf {n : ℕ} (T : Fin n → SignType) (e : Fin n) : ℝ :=
  if T e = 1 then 1 else -1

lemma sign_unitOf {n : ℕ} {T : Fin n → SignType} {e : Fin n} (h : T e ≠ 0) :
    SignType.sign (unitOf T e) = T e := by
  unfold unitOf
  split_ifs with h1
  · rw [h1,sign_one]
  · rw [Left.sign_neg,sign_one]
    revert h h1
    generalize T e = s
    revert s
    decide

lemma unitOf_sq {n : ℕ} (T : Fin n → SignType) (e : Fin n) : unitOf T e * unitOf T e = 1 := by
  unfold unitOf; split <;> norm_num

/-- A vanishing real combination with the signs `T` has terms of both signs. -/
lemma both_signs {r n : ℕ} (v : Fin n → Fin r → ℝ) (T : Fin n → SignType)
    (hT : ∀ e, T e ≠ 0) (w : Fin n → ℝ) (hw : ∀ e, SignType.sign (w e) = T e)
    (f : Fin (r+1) → Fin n) (h0 : ∑ i, w (f i) * cof v f i = 0)
    (hc : ∃ i, circuit (signs v) f i ≠ 0) :
    (∃ i, T (f i) * circuit (signs v) f i = 1) ∧
      ∃ i, T (f i) * circuit (signs v) f i = -1 := by
  have e (i) : T (f i) * circuit (signs v) f i = SignType.sign (w (f i) * cof v f i) := by
    rw [sign_mul,hw,circuit_sign]
  simp only [e,sign_eq_one_iff,sign_eq_neg_one_iff]
  obtain ⟨i,hi⟩ := hc
  have hi' : w (f i) * cof v f i ≠ 0 := by
    rw [← sign_ne_zero,← e]; exact mul_ne_zero (hT _) hi
  obtain ⟨a,_,ha⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ h0 ⟨i,mem_univ _,hi'⟩
  obtain ⟨b,_,hb⟩ := exists_pos_of_sum_zero_of_exists_nonzero
    (fun i => -(w (f i) * cof v f i)) (by rw [sum_neg_distrib,h0,neg_zero])
    ⟨i,mem_univ _,neg_ne_zero.mpr hi'⟩
  exact ⟨⟨a,ha⟩,b,neg_pos.mp hb⟩

/-- Reordering an injective tuple reorders its signed minors, up to one sign. -/
lemma cof_perm {r n : ℕ} (v : Fin n → Fin r → ℝ) {g : Fin (r+1) → Fin n}
    (hg : Function.Injective g) (τ : Equiv.Perm (Fin (r+1))) (i : Fin (r+1)) :
    cof v (g ∘ τ) i = ((Equiv.Perm.sign τ : ℤ) : ℝ) * cof v g (τ i) := by
  let w : Fin n → ℝ := fun e => if e = g (τ i) then 1 else 0
  have a : ∑ j, w ((g ∘ τ) j) * cof v (g ∘ τ) j = cof v (g ∘ τ) i := by
    rw [sum_eq_single i] <;> simp +contextual [w,hg.eq_iff]
  have b : ∑ j, w (g j) * cof v g j = cof v g (τ i) := by
    rw [sum_eq_single (τ i)] <;> simp +contextual [w,hg.eq_iff]
  rw [← a,← b,← border_det,← border_det,← Matrix.det_permute τ]
  rfl

/-- For real normals the tope axiom need only be tested on increasing tuples. -/
lemma tope_increasing {r n : ℕ} (v : Fin n → Fin r → ℝ) (T : Fin n → SignType) :
    Tope (signs v) T ↔ (∀ e, T e ≠ 0) ∧ ∀ f : Fin (r+1) → Fin n, StrictMono f →
      (∃ i, circuit (signs v) f i ≠ 0) →
        (∃ i, T (f i) * circuit (signs v) f i = 1) ∧
          ∃ i, T (f i) * circuit (signs v) f i = -1 := by
  refine and_congr_right fun hT => ⟨fun h f _ => h f,fun h f hf => ?_⟩
  by_cases inj : Function.Injective f
  · let τ := (Tuple.sort f)⁻¹
    let g := f ∘ Tuple.sort f
    have gm : StrictMono g :=
      (Tuple.monotone_sort f).strictMono_of_injective (inj.comp (Tuple.sort f).injective)
    have fg : f = g ∘ τ := by ext i; simp [g,τ]
    have c (i) : circuit (signs v) f i =
        SignType.sign ((Equiv.Perm.sign τ : ℤ) : ℝ) * circuit (signs v) g (τ i) := by
      rw [circuit_sign,circuit_sign,← sign_mul,← cof_perm v gm.injective,← fg]
    have ft (i) : f i = g (τ i) := congrFun fg i
    obtain ⟨⟨a,ha⟩,b,hb⟩ := h g gm (by
      obtain ⟨i,hi⟩ := hf
      exact ⟨τ i,fun e => hi (by rw [c,e,mul_zero])⟩)
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;>
      simp only [e,Units.val_one,Units.val_neg,Int.cast_one,Int.cast_neg,sign_one,
        Left.sign_neg,one_mul,neg_mul] at c
    · exact ⟨⟨τ.symm a,by rw [c,ft,Equiv.apply_symm_apply,ha]⟩,
        τ.symm b,by rw [c,ft,Equiv.apply_symm_apply,hb]⟩
    · exact ⟨⟨τ.symm b,by rw [c,ft,Equiv.apply_symm_apply,mul_neg,hb,neg_neg]⟩,
        τ.symm a,by rw [c,ft,Equiv.apply_symm_apply,mul_neg,ha]⟩
  obtain ⟨a,b,e,ne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa [Function.Injective] using inj
  refine both_signs v T hT (unitOf T) (fun e => sign_unitOf (hT e)) f ?_ hf
  rw [← border_det]
  exact Matrix.det_zero_of_row_eq ne (by ext j; simp only [Matrix.of_apply,e])

/-- A tope admits no positive dependence among its signed normals. -/
lemma no_dependence {r n : ℕ} (v : Fin n → Fin r → ℝ) (h : ∃ x, signs v x ≠ 0)
    (T : Fin n → SignType) (ht : Tope (signs v) T) :
    (0 : Fin r → ℝ) ∉ convexHull ℝ (Set.range fun e => unitOf T e • v e) := by
  classical
  intro h0
  obtain ⟨ι,_,z,w,hz,ind,wp,w1,wz⟩ := eq_pos_convex_span_of_mem_convexHull h0
  choose e he using fun i => hz ⟨i,rfl⟩
  dsimp only at he
  have line (u : ι → ℝ) (hu : ∑ i, u i • z i = 0) (i : ι) : u i = (∑ j, u j) * w i := by
    have := affineIndependent_iff.mp ind univ (fun i => u i - (∑ j, u j) * w i)
      (by rw [sum_sub_distrib,← mul_sum,w1,mul_one,sub_self])
      (by simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,wz,hu,smul_zero,sub_self])
      i (mem_univ _)
    linarith
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra e
    rw [not_nonempty_iff] at e
    simp at w1
  have li : LinearIndependent ℝ (fun i : {i // i ≠ i₀} => v (e i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let u : ι → ℝ := fun i => if h : i ≠ i₀ then g ⟨i,h⟩ * unitOf T (e i) else 0
    have u0 : u i₀ = 0 := dite_eq_right (by simp)
    have us (i : {i // i ≠ i₀}) : u i = g i * unitOf T (e i) := dite_eq_left i.2
    have hu := line u (by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀,← hg,u0,zero_smul,zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [us,← he,smul_smul,mul_assoc,unitOf_sq,mul_one])
    have s0 : ∑ j, u j = 0 :=
      (mul_eq_zero.mp ((hu i₀).symm.trans u0)).resolve_right (wp i₀).ne'
    have := hu i
    rw [s0,zero_mul,us] at this
    refine (mul_eq_zero.mp this).resolve_right fun z => ?_
    have := unitOf_sq T (e i)
    rw [z,zero_mul] at this
    exact zero_ne_one this
  have inj : Function.Injective (fun i : {i // i ≠ i₀} => e i) :=
    fun a b h => li.injective (congrArg v h)
  obtain ⟨b,_,sb,sp,bi⟩ := exists_linearIndepOn_extension
    ((linearIndepOn_range_iff inj v).mpr li) (Set.subset_univ _)
  have top : ⊤ ≤ Submodule.span ℝ (Set.range fun i : b => v i) := by
    obtain ⟨x,hx⟩ := h
    have hx' : LinearIndependent ℝ (fun i => v (x i)) :=
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (sign_ne_zero.mp hx)))
    rw [← hx'.span_eq_top_of_card_eq_finrank' (by simp),Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have := sp ⟨x i,Set.mem_univ _,rfl⟩
    rwa [Set.image_eq_range] at this
  let B := Module.Basis.mk bi top
  have card : Fintype.card b = r := by simpa using (Module.finrank_eq_card_basis B).symm
  let q := (Fintype.equivFinOfCardEq card).symm
  let x : Fin r → Fin n := fun j => q j
  have xi : LinearIndependent ℝ (fun j => v (x j)) := bi.comp q q.injective
  let f : Fin (r+1) → Fin n := Fin.cons (e i₀) x
  have c0 : cof v f 0 ≠ 0 := by
    have : IsUnit (Matrix.of fun j => v (x j)) := Matrix.linearIndependent_row_iff_isUnit.mp xi
    simpa [cof,f] using ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  have cr : cof v f 0 • v (e i₀) + ∑ j : Fin r, cof v f j.succ • v (x j) = 0 := by
    ext k
    have := cof_point v f (Pi.single k 1)
    rw [Fin.sum_univ_succ] at this
    simpa [f,Pi.single_apply,mul_comm] using this
  have mem (i : {i // i ≠ i₀}) : ∃ j, x j = e i := by
    refine ⟨q.symm ⟨e i,sb ⟨i,rfl⟩⟩,?_⟩
    simp [x]
  choose k hk using mem
  let p : Fin r → ℝ := fun j => ∑ i : {i // i ≠ i₀}, if k i = j then w i * unitOf T (e i) else 0
  have hp : (w i₀ * unitOf T (e i₀)) • v (e i₀) + ∑ j, p j • v (x j) = 0 := by
    rw [← wz,Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    congr 1
    · rw [← he,smul_smul]
    simp only [p,sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (k i),ite_eq_left rfl,hk,← he,smul_smul]
    · intro j _ hj; rw [ite_eq_right hj.symm,zero_smul]
    simp
  have eq (j : Fin r) : cof v f j.succ * (w i₀ * unitOf T (e i₀)) = cof v f 0 * p j := by
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp xi
      (fun j => cof v f j.succ * (w i₀ * unitOf T (e i₀)) - cof v f 0 * p j) ?_ j)
    have h1 := congrArg (fun a => (w i₀ * unitOf T (e i₀)) • a) cr
    have h2 := congrArg (fun a => cof v f 0 • a) hp
    simp only [smul_add,smul_sum,smul_smul,smul_zero] at h1 h2
    simp only [sub_smul,sum_sub_distrib]
    rw [mul_comm (cof v f 0) (w i₀ * unitOf T (e i₀))] at h2
    have := h1.trans h2.symm
    rw [add_right_inj] at this
    rw [← this,sub_eq_zero]
    exact sum_congr rfl fun j _ => by rw [mul_comm]
  have same (i : Fin (r+1)) :
      0 ≤ (unitOf T (f i) * cof v f i) * (cof v f 0 * unitOf T (e i₀)) := by
    induction i using Fin.cases with
    | zero =>
      have : (unitOf T (f 0) * cof v f 0) * (cof v f 0 * unitOf T (e i₀)) =
          (unitOf T (e i₀) * unitOf T (e i₀)) * (cof v f 0 * cof v f 0) := by
        simp only [f,Fin.cons_zero]; ring
      rw [this,unitOf_sq,one_mul]
      exact mul_self_nonneg _
    | succ j =>
      have pos : 0 ≤ p j * unitOf T (x j) := by
        simp only [p,sum_mul]
        refine sum_nonneg fun i _ => ?_
        split_ifs with hi
        · rw [← hi,hk,mul_assoc,unitOf_sq,mul_one]; exact (wp i).le
        simp
      have : w i₀ * ((unitOf T (f j.succ) * cof v f j.succ) * (cof v f 0 * unitOf T (e i₀))) =
          (cof v f 0 * cof v f 0) * (p j * unitOf T (x j)) := by
        simp only [f,Fin.cons_succ]
        linear_combination (unitOf T (x j) * cof v f 0) * eq j
      refine nonneg_of_mul_nonneg_right ?_ (wp i₀)
      rw [this]
      exact mul_nonneg (mul_self_nonneg _) pos
  obtain ⟨⟨a,ha⟩,b,hb⟩ := ht.2 f ⟨0,by rw [circuit_sign]; exact sign_ne_zero.mpr c0⟩
  rw [circuit_sign,← sign_unitOf (ht.1 _),← sign_mul] at ha hb
  have ha := sign_eq_one_iff.mp ha
  have hb := sign_eq_neg_one_iff.mp hb
  have u0 : unitOf T (e i₀) ≠ 0 := fun z => by simpa [z] using unitOf_sq T (e i₀)
  rcases lt_or_gt_of_ne (mul_ne_zero c0 u0) with s | s
  · nlinarith [same a,mul_pos ha (neg_pos.mpr s)]
  · nlinarith [same b,mul_pos (neg_pos.mpr hb) s]

/-- For spanning normals, the topes are the sign vectors of the points off all
the hyperplanes. -/
theorem tope_iff_point {r n : ℕ} (v : Fin n → Fin r → ℝ) (h : ∃ x, signs v x ≠ 0)
    (T : Fin n → SignType) :
    Tope (signs v) T ↔ (∀ e, T e ≠ 0) ∧
      ∃ y : Fin r → ℝ, ∀ e, SignType.sign (∑ i, v e i * y i) = T e := by
  constructor
  · intro ht
    refine ⟨ht.1,?_⟩
    obtain ⟨φ,u,hu,hb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Set.finite_range _).isClosed_convexHull ℝ) (no_dependence v h T ht)
    refine ⟨fun i => φ (Pi.single i 1),fun e => ?_⟩
    have hs : ∑ i, v e i * φ (Pi.single i 1) = φ (v e) := by
      have : v e = ∑ i, v e i • Pi.single i (1:ℝ) := by
        ext j; simp [Finset.sum_apply,Pi.single_apply]
      conv_rhs => rw [this]
      simp only [map_sum,map_smul,smul_eq_mul]
    have pos := hb _ (subset_convexHull ℝ _ ⟨e,rfl⟩)
    rw [map_zero] at hu
    simp only [map_smul,smul_eq_mul] at pos
    rw [hs,← sign_unitOf (ht.1 e)]
    have pos : 0 < unitOf T e * φ (v e) := hu.trans pos
    unfold unitOf at pos ⊢
    split_ifs at pos ⊢
    · rw [sign_one]; exact sign_pos (by linarith)
    · rw [Left.sign_neg,sign_one]; exact sign_neg (by linarith)
  rintro ⟨hT,y,hy⟩
  exact ⟨hT,fun f hf => both_signs v T hT _ hy f (cof_point v f y) hf⟩

/-- The explicit normals: the moment vectors at `1,…,n`, the last entry of the
first one incremented by `(-1)^r (r-1)! a`. -/
noncomputable def normals (r n : ℕ) (a : ℝ) (j : Fin n) (i : Fin r) : ℝ :=
  ((j:ℕ)+1 : ℝ)^(i:ℕ) +
    if (j:ℕ) = 0 ∧ (i:ℕ)+1 = r then (-1)^r * ((r-1).factorial : ℝ) * a else 0

/-- Bases starting at the first label are the perturbed moment determinants. -/
lemma normals_first (k n : ℕ) (b : ℚ) (x : Fin (k+2) → Fin n) (hx : StrictMono x)
    (h0 : (x 0 : ℕ) = 0) :
    (Matrix.of fun i => normals (k+2) n b (x i)).det =
      (((perturbed (k+1) (fun i => (x i.succ : ℕ)) ((k+1).factorial * b)).det : ℚ) : ℝ) := by
  rw [← Rat.coe_castHom,RingHom.map_det]
  congr 1
  ext i j
  have l : ((j:ℕ)+1 = k+2) ↔ j = Fin.last (k+1) := by
    rw [Fin.ext_iff,Fin.val_last]; omega
  induction i using Fin.cases with
  | zero =>
    simp only [Matrix.of_apply,normals,h0,l,perturbed,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.updateRow_self,Pi.add_apply,Matrix.vandermonde_apply,Fin.cons_zero,true_and]
    split_ifs <;> simp [mul_assoc]
  | succ i =>
    have : (x i.succ : ℕ) ≠ 0 := by
      have := hx (Fin.succ_pos i)
      rw [Fin.lt_def] at this; omega
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,perturbed,
      Matrix.updateRow_ne (Fin.succ_ne_zero i),Matrix.vandermonde_apply,Fin.cons_succ]
    simp [normals,this]

/-- Bases missing the first label are positive moment determinants. -/
lemma normals_later (r n : ℕ) (a : ℝ) (x : Fin r → Fin n) (hx : StrictMono x)
    (h0 : ∀ i, (x i : ℕ) ≠ 0) : 0 < (Matrix.of fun i => normals r n a (x i)).det := by
  have e : (Matrix.of fun i => normals r n a (x i)) =
      Matrix.vandermonde fun i => ((x i : ℕ) : ℝ) + 1 := by
    ext i j; simp [normals,h0 i,Matrix.vandermonde_apply]
  rw [e,Matrix.det_vandermonde]
  refine prod_pos fun i _ => prod_pos fun j hj => sub_pos.mpr ?_
  have := hx (mem_Ioi.mp hj)
  rw [Fin.lt_def] at this
  exact_mod_cast Nat.succ_lt_succ this

/-- Both parameters at once: only the initial basis is not positive. -/
lemma normals_signs (r n : ℕ) (hr : 3 ≤ r) (x : Fin r → Fin n) (hx : StrictMono x) :
    ((∀ i, (x i : ℕ) = i) → signs (normals r n 1) x = 0 ∧
      signs (normals r n (1 + 1/(2*((r:ℝ)-1)))) x = -1) ∧
    (¬ (∀ i, (x i : ℕ) = i) → signs (normals r n 1) x = 1 ∧
      signs (normals r n (1 + 1/(2*((r:ℝ)-1)))) x = 1) := by
  obtain ⟨k,rfl⟩ : ∃ k, r = k+2 := ⟨r-2,by omega⟩
  by_cases h0 : (x 0 : ℕ) = 0
  · have mono : StrictMono fun i : Fin (k+1) => (x i.succ : ℕ) :=
      fun i j h => hx (Fin.succ_lt_succ_iff.mpr h)
    have pos : 0 < (x (Fin.succ 0) : ℕ) := by
      have := hx (Fin.succ_pos (0 : Fin (k+1)))
      rw [Fin.lt_def] at this; omega
    have pre : (∀ i, (x i : ℕ) = i) ↔ ∀ i : Fin (k+1), (x i.succ : ℕ) = i.val+1 := by
      rw [Fin.forall_fin_succ]; simp [h0]
    have a1 := normals_first k n 1 x hx h0
    have a2 := normals_first k n (1 + 1/(2*(k+1 : ℚ))) x hx h0
    have p : ((1 + 1/(2*(k+1 : ℚ)) : ℚ) : ℝ) = 1 + 1/(2*(((k+2:ℕ):ℝ)-1)) := by
      push_cast; ring_nf
    rw [p] at a2
    rw [Rat.cast_one,mul_one] at a1
    have ext := extremal_signs k _ mono pos
    dsimp only at ext
    unfold signs
    rw [a1,a2,pre,sign_eq_zero_iff,sign_eq_one_iff,sign_eq_one_iff,sign_eq_neg_one_iff]
    exact_mod_cast ext
  have hn (i) : (x i : ℕ) ≠ 0 := by
    have := hx.monotone (Fin.zero_le i)
    rw [Fin.le_def] at this; omega
  exact ⟨fun h => (h0 (by simpa using h 0)).elim,fun _ =>
    ⟨sign_pos (normals_later _ n _ x hx hn),sign_pos (normals_later _ n _ x hx hn)⟩⟩

theorem normals_simple (r n : ℕ) (hr : 3 ≤ r) (x : Fin r → Fin n) (hx : StrictMono x) :
    signs (normals r n (1 + 1/(2*((r:ℝ)-1)))) x = if ∀ i, (x i : ℕ) = i then -1 else 1 := by
  split_ifs with h
  · exact ((normals_signs r n hr x hx).1 h).2
  · exact ((normals_signs r n hr x hx).2 h).2

theorem normals_flat (r n : ℕ) (hr : 3 ≤ r) (x : Fin r → Fin n) (hx : StrictMono x) :
    signs (normals r n 1) x = if ∀ i, (x i : ℕ) = i then 0 else 1 := by
  split_ifs with h
  · exact ((normals_signs r n hr x hx).1 h).1
  · exact ((normals_signs r n hr x hx).2 h).1

theorem normals_arrangement (r n : ℕ) (hr : 3 ≤ r) (hn : r < n) (a : ℝ)
    (ha : a = 1 ∨ a = 1 + 1/(2*((r:ℝ)-1))) : Arrangement (signs (normals r n a)) := by
  have pairs (i j : Fin n) : ∃ x, signs (normals r n a) x ≠ 0 ∧
      i ∈ Set.range x ∧ j ∈ Set.range x := by
    obtain ⟨l,hl⟩ : ∃ l : Fin n, r ≤ (l:ℕ) ∧ (r ≤ (i:ℕ) → l = i) := by
      by_cases h : r ≤ (i:ℕ)
      · exact ⟨i,h,fun _ => rfl⟩
      · exact ⟨⟨r,hn⟩,le_rfl,fun e => (h e).elim⟩
    obtain ⟨s,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ ({i,j,l} : Finset (Fin n)))
      (card_le_three.trans hr) (by rw [card_univ,Fintype.card_fin]; exact hn.le)
    have rg : Set.range (s.orderEmbOfFin card) = s := range_orderEmbOfFin s card
    refine ⟨s.orderEmbOfFin card,?_,?_,?_⟩
    · have ne : ¬ ∀ i, (s.orderEmbOfFin card i : ℕ) = i := by
        intro h
        obtain ⟨m,hm⟩ : l ∈ Set.range (s.orderEmbOfFin card) := by
          rw [rg]; exact sub (by simp)
        have := h m
        rw [hm] at this
        have := m.isLt
        omega
      have := (normals_signs r n hr _ (s.orderEmbOfFin card).strictMono).2 ne
      rcases ha with rfl | rfl
      · rw [this.1]; decide
      · rw [this.2]; decide
    · rw [rg]; exact sub (by simp)
    · rw [rg]; exact sub (by simp)
  obtain ⟨x,hx,_⟩ := pairs ⟨0,by omega⟩ ⟨0,by omega⟩
  exact ⟨signs_chirotope _ ⟨x,hx⟩,fun i j _ => pairs i j⟩

/-- An increasing tuple is initial after a deletion only if its last entry is deleted. -/
lemma delete_initial {r n : ℕ} {f : Fin (r+1) → Fin n} (hf : StrictMono f) (i : Fin (r+1)) :
    (∀ j, (f (i.succAbove j) : ℕ) = j) ↔
      i = Fin.last r ∧ ∀ j : Fin r, (f j.castSucc : ℕ) = j := by
  have low (j : Fin (r+1)) : (j:ℕ) ≤ f j := by
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := hf (Fin.castSucc_lt_succ : j.castSucc < j.succ)
      simp only [Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *
      omega
  constructor
  · intro h
    have e : i = Fin.last r := by
      by_contra ne
      obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr ne
      have a := h j
      rw [Fin.succAbove_castSucc_self] at a
      have := low j.succ
      rw [Fin.val_succ] at this
      omega
    subst e
    exact ⟨rfl,fun j => by simpa using h j⟩
  rintro ⟨rfl,h⟩ j
  simpa using h j

/-- The tope test on an increasing tuple for the flat normals: the shifted run
parities must not be constant, the last one being ignored on the prefix. -/
lemma flat_test (r n : ℕ) (hr : 3 ≤ r) (x : Finset ℕ) {f : Fin (r+1) → Fin n}
    (hf : StrictMono f) :
    ((∃ i, (if letter x (f i) = 0 then 1 else -1) * circuit (signs (normals r n 1)) f i = 1) ∧
      ∃ i, (if letter x (f i) = 0 then 1 else -1) * circuit (signs (normals r n 1)) f i = -1) ↔
    ¬ ∃ c, ∀ i, ¬ (i = Fin.last r ∧ ∀ j : Fin r, (f j.castSucc : ℕ) = j) →
      (runIndex x (f i) + i) % 2 = c := by
  have val (i : Fin (r+1)) :
      (if letter x (f i) = 0 then 1 else -1) * circuit (signs (normals r n 1)) f i =
        if i = Fin.last r ∧ ∀ j : Fin r, (f j.castSucc : ℕ) = j then 0 else
          if (runIndex x (f i) + i) % 2 = 0 then 1 else -1 := by
    have c := normals_flat r n hr (f ∘ i.succAbove) (hf.comp (Fin.strictMono_succAbove i))
    simp only [Function.comp_apply,delete_initial hf i] at c
    rw [circuit,c]
    by_cases p : i = Fin.last r ∧ ∀ j : Fin r, (f j.castSucc : ℕ) = j
    · rw [ite_eq_left p,ite_eq_left p,mul_zero,mul_zero]
    rw [ite_eq_right p,ite_eq_right p,mul_one]
    have l : letter x (f i) = 0 ↔ runIndex x (f i) % 2 = 0 := by unfold letter; split <;> simp_all
    simp only [l]
    rcases Nat.even_or_odd (i:ℕ) with e | e
    · rw [e.neg_one_pow,mul_one]
      have := Nat.even_iff.mp e
      congr 1; exact propext (by omega)
    · rw [e.neg_one_pow]
      have := Nat.odd_iff.mp e
      split_ifs <;> first | rfl | omega
  simp only [val]
  constructor
  · rintro ⟨⟨a,ha⟩,b,hb⟩ ⟨c,h⟩
    have h1 := h a
    have h2 := h b
    split_ifs at ha hb; simp_all
  intro h
  by_contra! g
  by_cases e : ∃ i, (if i = Fin.last r ∧ ∀ j : Fin r, (f j.castSucc : ℕ) = j then 0 else
      if (runIndex x (f i) + i) % 2 = 0 then (1 : SignType) else -1) = 1
  · refine h ⟨0,fun i hi => ?_⟩
    by_contra o
    exact g e i (by rw [ite_eq_right hi,ite_eq_right o])
  refine h ⟨1,fun i hi => ?_⟩
  by_contra o
  exact e ⟨i,by rw [ite_eq_right hi,ite_eq_left (by omega)]⟩

/-- The projective topes of the flat arrangement are the flat words. -/
theorem normals_flat_topes (r n : ℕ) (hr : 3 ≤ r) (hn : r < n) :
    projTopes (signs (normals r n 1)) = flatTopes r n := by
  classical
  ext x
  simp only [projTopes,flatTopes,mem_filter,mem_powerset]
  refine and_congr_right fun _ => ?_
  rw [tope_increasing]
  constructor
  · rintro ⟨_,H⟩
    have H (f : Fin (r+1) → Fin n) (hf : StrictMono f) :=
      (flat_test r n hr x hf).mp (H f hf ⟨0,by
        have c := normals_flat r n hr (f ∘ Fin.succAbove 0) (hf.comp (Fin.strictMono_succAbove 0))
        simp only [Function.comp_apply,delete_initial hf 0] at c
        rw [circuit,c,ite_eq_right (fun h => by
          have := congrArg Fin.val h.1
          rw [Fin.val_zero,Fin.val_last] at this; omega)]
        simp⟩)
    constructor
    · rintro ⟨F,bd,inc,alt,ne⟩
      refine H (fun i => ⟨F i,bd i (by omega)⟩) (Fin.strictMono_iff_lt_succ.mpr fun i => by
        simpa [Fin.lt_def] using inc i i.isLt) ⟨runIndex x (F 0) % 2,fun i _ => ?_⟩
      have all (m : ℕ) (hm : m ≤ r) : (runIndex x (F m) + m) % 2 = runIndex x (F 0) % 2 := by
        induction m with
        | zero => rfl
        | succ m ih =>
          have := ih (by omega)
          have := alt m (by omega)
          omega
      exact all i (by omega)
    intro sub
    refine H (fun i => ⟨i,by omega⟩) (fun i j h => h) ⟨0,fun i hi => ?_⟩
    have lt : (i:ℕ) < r := by
      by_contra ge
      exact hi ⟨Fin.ext (by rw [Fin.val_last]; omega),fun j => by simp⟩
    have : runIndex x i = i := by
      unfold runIndex
      rw [inter_eq_right.mpr ((range_mono (by omega)).trans sub),card_range]
    dsimp only
    rw [this]; omega
  rintro ⟨old,pre⟩
  refine ⟨fun e => by split <;> decide,fun f hf _ => (flat_test r n hr x hf).mpr ?_⟩
  rintro ⟨c,h⟩
  by_cases p : ∀ j : Fin r, (f j.castSucc : ℕ) = j
  · refine pre fun i hi => (run_change x i).mp ?_
    rw [mem_range] at hi
    have val (m : ℕ) (hm : m < r) : (runIndex x m + m) % 2 = c := by
      have := h (Fin.castSucc ⟨m,hm⟩) (fun e => (Fin.castSucc_lt_last _).ne e.1)
      rwa [p] at this
    have := val i (by omega)
    have := val (i+1) (by omega)
    omega
  let F : ℕ → ℕ := fun m => if hm : m < r+1 then f ⟨m,hm⟩ else 0
  have Fv (m : ℕ) (hm : m < r+1) : F m = f ⟨m,hm⟩ := dite_eq_left hm
  refine old ⟨F,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun q => p fun j => ?_⟩
  · rw [Fv i (by omega)]; exact (f _).isLt
  · rw [Fv i (by omega),Fv (i+1) (by omega)]
    exact hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  · rw [Fv i (by omega),Fv (i+1) (by omega)]
    have := h ⟨i,by omega⟩ (fun e => p e.2)
    have := h ⟨i+1,by omega⟩ (fun e => p e.2)
    simp only at *
    omega
  · have := q j j.isLt
    rwa [Fv j (by omega)] at this

end RoudneffConjectureDim
