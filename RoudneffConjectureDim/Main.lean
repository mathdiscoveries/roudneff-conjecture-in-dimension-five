/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Uniform
public import RoudneffConjectureDim.Perturb
public import RoudneffConjectureDim.Realize
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
namespace RoudneffConjectureDim
open Finset

variable {r n : ℕ} {χ : (Fin r → Fin n) → SignType}

lemma Chirotope.injective (h : Chirotope χ) {x : Fin r → Fin n} (hx : χ x ≠ 0) :
    Function.Injective x := by
  intro i j e
  by_contra ne
  have s := h.alternating x i j ne
  have : x ∘ Equiv.swap i j = x := by
    ext k
    simp only [Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [this] at s
  revert s hx
  generalize χ x = s
  revert s
  decide

lemma Chirotope.le (h : Chirotope χ) : r ≤ n := by
  obtain ⟨x,hx⟩ := h.nonzero
  simpa using Fintype.card_le_of_injective x (h.injective hx)

lemma Chirotope.perm (h : Chirotope χ) (s : Equiv.Perm (Fin r)) :
    ∀ x, χ (x ∘ s) = 0 ↔ χ x = 0 := by
  induction s using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul s i j ne ih =>
    intro x
    have e : x ∘ ⇑(Equiv.swap i j * s) = (x ∘ Equiv.swap i j) ∘ s := rfl
    rw [e,ih,h.alternating x i j ne]
    generalize χ x = t
    revert t; decide

lemma Chirotope.uniform_of_increasing (h : Chirotope χ)
    (inc : ∀ x, StrictMono x → χ x ≠ 0) : Uniform χ := by
  intro x hx z
  exact inc (x ∘ Tuple.sort x)
    ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective))
    ((h.perm _ x).mpr z)

lemma cyclic_iff (hr : 3 ≤ r) (h : Chirotope χ) (hu : Uniform χ) :
    Cyclic χ ↔ ¬ Noncyclic (range n) r (table χ) := by
  rw [noncyclic_iff (hr.trans h.le),not_not,cyclic_table h hu]

/-- In rank at most two every uniform chirotope is cyclic. -/
lemma cyclic_low_rank (hr : r ≤ 2) (h : Chirotope χ) (hu : Uniform χ) : Cyclic χ := by
  obtain ⟨a,b,d,L,u,c,fr,eq⟩ := rank_two hr (table_gp h hu)
  obtain ⟨σ,hb,ord⟩ := frame_rank fr
  rw [card_range] at hb
  refine (cyclic_table h hu).mpr ⟨σ,u,c,hb,fun B hs sz => ?_⟩
  rw [eq B hs sz,zero_add]
  exact chart_congr (fun i hi j hj => ord i (hs hi) j (hs hj)) fun _ _ => rfl

lemma cells_uniform (hr : 3 ≤ r) (h : Chirotope χ) (hu : Uniform χ) :
    completeCells χ = number r n (table χ) := by
  have := h.le
  rw [completeCells_eq χ (by omega),projTopes_uniform h hu,number]

/-- A cyclic arrangement of rank at least three has the cyclic number of complete cells. -/
theorem cyclic_cells {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (hr : 3 ≤ r) (h : Chirotope χ) (k : Cyclic χ) :
    (completeCells χ : ℤ) = cyclic r n := by
  have hu := k.uniform h
  rw [cells_uniform hr h hu,cyclic_number hr h.le ((cyclic_iff hr h hu).mp k)]

lemma cells_mono {η : (Fin r → Fin n) → SignType} (hn : 1 ≤ n)
    (h : ∀ T, Tope χ T → Tope η T) : completeCells χ ≤ completeCells η := by
  classical
  rw [completeCells_eq χ hn,completeCells_eq η hn]
  apply card_le_card
  intro x hx
  rw [mem_cells] at hx ⊢
  refine hx.trans fun y hy => ?_
  simp only [projTopes,mem_filter] at hy ⊢
  exact ⟨hy.1,h _ hy.2⟩

/-- If every increasing basis of a nonuniform chirotope is zero or positive,
its topes avoid one sign pattern on `r` labels, read off a short circuit. -/
lemma avoided (hr : 3 ≤ r) (h : Chirotope χ) (hu : ¬ Uniform χ)
    (pos : ∀ x, StrictMono x → χ x ≠ 0 → χ x = 1) :
    ∃ (x : Finset ℕ) (f : ℕ → ℕ), x ⊆ range (r-1) ∧ StrictMonoOn f ↑(range r) ∧
      (∀ i < r, f i < n) ∧ ∀ y ∈ projTopes χ, projectWord r f y ≠ x := by
  classical
  obtain ⟨f,inc,⟨i₀,hi₀⟩,j,hj⟩ := short_circuit h hu
  -- a sign vector which on the retained labels is `(-1)^i` agrees with the whole circuit
  let g : ℕ → ℕ := fun a => if a < j then a else a+1
  let F : ℕ → ℕ := fun a => if h : g a < r+1 then f ⟨g a,h⟩ else 0
  have hg (a) (ha : a < r) : g a < r+1 := by dsimp [g]; split_ifs <;> omega
  have gm {a b : ℕ} (hab : a < b) : g a < g b := by dsimp [g]; split_ifs <;> omega
  have hF (a) (ha : a < r) : F a = f ⟨g a,hg a ha⟩ := dite_eq_left (hg a ha)
  refine ⟨(range (r-1)).filter fun a => g a % 2 ≠ g (a+1) % 2,F,filter_subset ..,?_,?_,?_⟩
  · intro a ha b hb hab
    simp only [coe_range,Set.mem_Iio] at ha hb
    rw [hF a ha,hF b hb]
    exact inc (Fin.mk_lt_mk.mpr (gm hab))
  · intro a ha; rw [hF a ha]; exact Fin.isLt _
  intro y hy eq
  have ht := (mem_filter.mp hy).2
  have step (a) (ha : a+1 < r) :
      letter y (F a) + letter y (F (a+1)) = (g a : ZMod 2) + g (a+1) := by
    have m := Finset.ext_iff.mp eq a
    simp only [projectWord,mem_filter,mem_range,show a < r-1 by omega,true_and] at m
    have two (s t : ZMod 2) : s ≠ t ↔ s+t = 1 := by revert s t; decide
    have par (s t : ℕ) : s % 2 ≠ t % 2 ↔ (s:ZMod 2)+t = 1 := by
      rw [← two,Ne,Ne,← ZMod.natCast_eq_natCast_iff']
    rw [two,par] at m
    revert m
    generalize letter y (F a) + letter y (F (a+1)) = s
    generalize (g a : ZMod 2) + g (a+1) = t
    revert s t; decide
  have const (a) (ha : a < r) : letter y (F a) + g a = letter y (F 0) + g 0 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [← ih (by omega)]
      have := step a ha
      revert this
      generalize letter y (F a) = s₁
      generalize letter y (F (a+1)) = s₂
      generalize (g a : ZMod 2) = s₃
      generalize (g (a+1) : ZMod 2) = s₄
      revert s₁ s₂ s₃ s₄; decide
  set c := letter y (F 0) + g 0
  have all (i : Fin (r+1)) (hi : circuit χ f i ≠ 0) :
      (if letter y (f i) = 0 then (1:SignType) else -1) * circuit χ f i =
        if c = 0 then 1 else -1 := by
    have ne : i ≠ j := by rintro rfl; exact hi hj
    have nz : χ (f ∘ i.succAbove) ≠ 0 := by
      intro z; exact hi (by rw [circuit,z,mul_zero])
    rw [circuit,pos _ (inc.comp i.strictMono_succAbove) nz,mul_one]
    obtain ⟨a,ha,hi'⟩ : ∃ a < r, g a = i := by
      have := i.isLt
      have : (i:ℕ) ≠ j := fun h => ne (Fin.ext h)
      by_cases lt : (i:ℕ) < j
      · exact ⟨i,by omega,by simp [g,lt]⟩
      · refine ⟨i-1,by omega,?_⟩
        dsimp [g]; rw [ite_eq_right (by omega)]; omega
    have e := const a ha
    rw [hF a ha,show (⟨g a,hg a ha⟩ : Fin (r+1)) = i from Fin.ext hi',hi'] at e
    rw [← e]
    have hp : (-1:SignType)^(i:ℕ) = if ((i:ℕ):ZMod 2) = 0 then 1 else -1 := by
      rcases Nat.even_or_odd (i:ℕ) with ev|od
      · rw [ev.neg_one_pow,ite_eq_left ((ZMod.natCast_eq_zero_iff_even).mpr ev)]
      · rw [od.neg_one_pow,ite_eq_right]
        rw [ZMod.natCast_eq_zero_iff_even]; exact Nat.not_even_iff_odd.mpr od
    rw [hp]
    generalize letter y (f i) = s
    generalize ((i:ℕ):ZMod 2) = t
    revert s t; decide
  obtain ⟨⟨a,ha⟩,b,hb⟩ := ht.2 f ⟨i₀,hi₀⟩
  have ha' := all a (by intro z; rw [z,mul_zero] at ha; exact absurd ha (by decide))
  have hb' := all b (by intro z; rw [z,mul_zero] at hb; exact absurd hb (by decide))
  rw [ha] at ha'
  rw [hb] at hb'
  exact absurd (ha'.trans hb'.symm) (by decide)

/-- A nonuniform chirotope with a cyclic uniform perturbation loses at least
`r-2` complete cells. -/
lemma nonuniform_loss {η : (Fin r → Fin n) → SignType} (hr : 3 ≤ r) (h : Chirotope χ)
    (hu : ¬ Uniform χ) (hη : Chirotope η) (k : Cyclic η)
    (ext : ∀ x, χ x ≠ 0 → η x = χ x) (sub : ∀ T, Tope χ T → Tope η T) :
    (completeCells χ : ℤ) ≤ cyclic r n - ((r:ℤ)-2) := by
  classical
  have hn := h.le
  have uη := k.uniform hη
  obtain ⟨θ,iso,pos⟩ := k
  have iso' := iso
  obtain ⟨σ,u,c,nu,nc,rfl⟩ := iso
  have isoχ : Isomorphic χ (act σ u c χ) := ⟨σ,u,c,nu,nc,rfl⟩
  have hχ := isoχ.chirotope h
  have hθ := iso'.chirotope hη
  have uθ := iso'.uniform uη
  have nuχ : ¬ Uniform (act σ u c χ) := fun g => hu (isoχ.symm.uniform g)
  have posχ (x) (hx : StrictMono x) (nz : act σ u c χ x ≠ 0) : act σ u c χ x = 1 := by
    rw [← pos x hx,act,act,ext]
    intro z; exact nz (by rw [act,z,mul_zero])
  have table0 : topes r n (table (act σ u c η)) = words n r := by
    rw [← positive_topes r n (by omega)]
    congr 1
    funext B
    rw [table,ite_eq_right]
    rintro ⟨x,hx,_,e⟩
    rw [pos x hx] at e
    exact absurd e (by decide)
  have inside : projTopes (act σ u c χ) ⊆ words n r := by
    rw [← table0,← projTopes_uniform hθ uθ]
    intro x hx
    simp only [projTopes,mem_filter] at hx ⊢
    exact ⟨hx.1,(tope_act nu nc _).mpr (sub _ ((tope_act nu nc _).mp hx.2))⟩
  obtain ⟨x,f,hx,inc,bounds,absent⟩ := avoided hr hχ nuχ posχ
  rw [isoχ.completeCells,completeCells_eq _ (by omega)]
  exact pattern_loss r n _ hr hn inside x f hx inc bounds absent

/-- In rank `r ≥ 3` and corank at most two, a noncyclic chirotope has at least `r-2`
complete cells fewer than the cyclic count. -/
theorem low_corank {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (hr : 3 ≤ r) (hn : n ≤ r+2) (h : Chirotope χ) (nc : ¬ Cyclic χ) :
    (completeCells χ : ℤ) ≤ cyclic r n - ((r:ℤ)-2) := by
  have all {η : (Fin r → Fin n) → SignType} (hη : Chirotope η) (hu : Uniform η) : Cyclic η :=
    (cyclic_iff hr hη hu).mpr (corank_two hr h.le hn (table_gp hη hu))
  by_cases hu : Uniform χ
  · exact absurd (all h hu) nc
  obtain ⟨η,hη,uη,ext,sub⟩ := uniform_perturbation h
  exact nonuniform_loss hr h hu hη (all hη uη) ext sub

/-- In rank `r ≥ 3` and on at least `r+3` elements, every noncyclic arrangement loses at
least `gap r n` complete cells. The hypothesis `small` is the strict bound for
noncyclic uniform tables of corank three in ranks five to seven; it is void for
`r ≤ 4`, and the module `Five` proves it for `r ≤ 6`. -/
theorem perturbation_bound {r n : ℕ} {χ : (Fin r → Fin n) → SignType}
    (hr : 3 ≤ r) (hn : r+3 ≤ n)
    (small : ∀ s ≤ r, ∀ c, 5 ≤ s → s ≤ 7 → Attains s (s+3) c → (c:ℤ) < cyclic s (s+3))
    (h : Arrangement χ) (nc : ¬ Cyclic χ) :
    gap r n ≤ cyclic r n - completeCells χ := by
  have uni {η : (Fin r → Fin n) → SignType} (hη : Chirotope η) (hu : Uniform η)
      (nc : ¬ Cyclic η) : gap r n ≤ cyclic r n - completeCells η := by
    rw [cells_uniform hr hη hu]
    exact deficit_induction r n _ small hr hn
      ⟨_,table_gp hη hu,not_not.mp (mt (cyclic_iff hr hη hu).mpr nc),rfl⟩
  by_cases hu : Uniform χ
  · exact uni h.toChirotope hu nc
  obtain ⟨η,hη,uη,ext,sub⟩ := uniform_perturbation h.toChirotope
  by_cases k : Cyclic η
  · have := nonuniform_loss hr h.toChirotope hu hη k ext sub
    have := gap_cap r n hr hn
    omega
  have := uni hη uη k
  have := cells_mono (by omega) sub
  omega

/-- The bound and the uniqueness assertion of Conjecture 4.4 of
arXiv:2303.14212, for one rank and number of elements. -/
def Conjecture (r n : ℕ) : Prop :=
  ∀ χ : (Fin r → Fin n) → SignType, Arrangement χ →
    (completeCells χ : ℤ) ≤ cyclic r n ∧
    ((completeCells χ : ℤ) = cyclic r n ↔ Cyclic χ)

lemma conjecture_of_gap (hr : 3 ≤ r) (hn : r ≤ n)
    (small : ∀ s ≤ r, ∀ c, 5 ≤ s → s ≤ 7 → Attains s (s+3) c → (c:ℤ) < cyclic s (s+3))
    (hg : r+3 ≤ n → 0 < gap r n) : Conjecture r n := by
  intro χ h
  by_cases k : Cyclic χ
  · have := cyclic_cells hr h.toChirotope k
    exact ⟨this.le,by simp [this,k]⟩
  have lt : (completeCells χ : ℤ) < cyclic r n := by
    by_cases big : r+3 ≤ n
    · have := perturbation_bound hr big small h k
      have := hg big
      omega
    · have := low_corank hr (by omega) h.toChirotope k
      omega
  exact ⟨lt.le,by simp [k,lt.ne]⟩

/-- In projective dimensions two and three the conjecture holds for every size. -/
theorem conjecture_low (r n : ℕ) (hr : r = 3 ∨ r = 4) (hn : r ≤ n) : Conjecture r n :=
  conjecture_of_gap (by omega) hn (by intros; omega)
    fun h => positive_ranges r n (by omega) h (by omega)

/-- Assume the strict bound `small` for noncyclic tables of corank three in
ranks five to seven, as far as they are at most `r`. Then the conjecture holds
for every size in dimensions two to four, from thirteen hyperplanes in dimension
five and from twenty-three in dimension six. -/
theorem conjecture_ranges (r n : ℕ) (hr : 3 ≤ r) (hn : r ≤ n)
    (small : ∀ s ≤ r, ∀ c, 5 ≤ s → s ≤ 7 → Attains s (s+3) c → (c:ℤ) < cyclic s (s+3))
    (size : r ≤ 5 ∨ (r = 6 ∧ 13 ≤ n) ∨ (r = 7 ∧ 23 ≤ n)) : Conjecture r n :=
  conjecture_of_gap hr hn small fun h => positive_ranges r n hr h size

/-- The moment vectors at `1,…,n` give a real cyclic arrangement, so the
cyclic count is attained at every admissible size. -/
theorem cyclic_example (r n : ℕ) (hr : 3 ≤ r) (hn : r ≤ n) :
    Arrangement (signs (normals r n 0)) ∧ Cyclic (signs (normals r n 0)) ∧
    (completeCells (signs (normals r n 0)) : ℤ) = cyclic r n := by
  have pos (x : Fin r → Fin n) (hx : StrictMono x) : signs (normals r n 0) x = 1 := by
    have e : (Matrix.of fun i => normals r n 0 (x i)) =
        Matrix.vandermonde fun i => ((x i:ℕ):ℝ)+1 := by
      ext i j; simp [normals,Matrix.vandermonde_apply]
    rw [signs,e,sign_eq_one_iff,Matrix.det_vandermonde]
    refine prod_pos fun i _ => prod_pos fun j hj => ?_
    have := hx (mem_Ioi.mp hj)
    have : ((x i:ℕ):ℝ) < ((x j:ℕ):ℝ) := Nat.cast_lt.mpr this
    linarith
  have ch : Chirotope (signs (normals r n 0)) :=
    signs_chirotope _ ⟨_,by rw [pos _ (Fin.strictMono_castLE hn)]; decide⟩
  have cy : Cyclic (signs (normals r n 0)) :=
    ⟨_,⟨1,fun _ => 1,1,fun _ => (by decide : (1:SignType) ≠ 0),by decide,
      by funext x; simp [act]⟩,pos⟩
  refine ⟨⟨ch,fun i j _ => ?_⟩,cy,cyclic_cells hr ch cy⟩
  obtain ⟨S,sub,size⟩ := exists_superset_card_eq (s := {i,j})
    (card_le_two.trans (by omega : 2 ≤ r)) (by simpa using hn)
  refine ⟨S.orderEmbOfFin size,by rw [pos _ (S.orderEmbOfFin size).strictMono]; decide,?_,?_⟩ <;>
    rw [range_orderEmbOfFin] <;> exact sub (by simp)

/-- In rank `r ≥ 3` and on at least `r+3` elements, a uniform chirotope is not cyclic if
some relabelling, reorientation and choice of global sign makes the first `r` elements
its only negative increasing basis. -/
theorem OneNegative.noncyclic (hr : 3 ≤ r) (hn : r+3 ≤ n) (h : Chirotope χ) (hu : Uniform χ)
    (k : OneNegative χ) : ¬ Cyclic χ := by
  rw [cyclic_iff hr h hu,not_not]
  exact ((oneNegative_table h hu).mp k).nc (single_nc _ _ (by omega) (by omega))

/-- The explicit simple normals: an arrangement with exactly one negative
increasing basis, the first one. -/
theorem simple_example (r n : ℕ) (hr : 3 ≤ r) (hn : r < n) :
    Arrangement (signs (normals r n (1 + 1/(2*((r:ℝ)-1))))) ∧
    Uniform (signs (normals r n (1 + 1/(2*((r:ℝ)-1))))) ∧
    OneNegative (signs (normals r n (1 + 1/(2*((r:ℝ)-1))))) := by
  have hs := normals_simple r n hr
  have ha := normals_arrangement r n hr hn _ (Or.inr rfl)
  refine ⟨ha,ha.toChirotope.uniform_of_increasing ?_,_,
    ⟨1,fun _ => 1,1,fun _ => (by decide : (1:SignType) ≠ 0),by decide,?_⟩,hs⟩
  · intro x hx
    rw [hs x hx]
    split_ifs <;> decide
  · funext x; simp [act]

/-- The explicit nonsimple normals: the first `r` of them are dependent. -/
theorem flat_example (r n : ℕ) (hr : 3 ≤ r) (hn : r < n) :
    Arrangement (signs (normals r n 1)) ∧ ¬ Uniform (signs (normals r n 1)) := by
  refine ⟨normals_arrangement r n hr hn _ (Or.inl rfl),fun hu => ?_⟩
  have mono : StrictMono (Fin.castLE hn.le) := Fin.strictMono_castLE hn.le
  apply hu _ mono.injective
  rw [normals_flat r n hr _ mono]
  simp

end RoudneffConjectureDim
