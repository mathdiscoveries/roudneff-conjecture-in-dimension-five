/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Reduce
public import RoudneffConjectureDim.Seven
public import Batteries.Data.Nat.Lemmas

@[expose] public section
namespace RoudneffConjectureDim
open Finset
open scoped symmDiff

/-! ### Normalizing the dual table -/

/-- A strict total order on an initial segment is the natural order after
relabelling. -/
lemma sort_order {n : ℕ} {L : ℕ → ℕ → Bool} (irr : ∀ i ∈ range n, L i i = false)
    (anti : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → L i j = !L j i)
    (trans : ∀ i ∈ range n, ∀ j ∈ range n, ∀ k ∈ range n, L i j → L j k → L i k) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ ↑(range n) ↑(range n) ∧
      ∀ i ∈ range n, ∀ j ∈ range n, i < j → L (σ i) (σ j) := by
  classical
  let ρ := fun i => ((range n).filter (fun k => L k i)).card
  have mono (i) (hi : i ∈ range n) (j) (hj : j ∈ range n) (h : L i j) : ρ i < ρ j := by
    apply card_lt_card
    refine ⟨fun k hk => ?_,fun s => ?_⟩
    · obtain ⟨a,b⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨a,trans k a i hi j hj b h⟩
    have := (mem_filter.mp (s (mem_filter.mpr ⟨hi,h⟩))).2
    simp [irr i hi] at this
  have maps : Set.MapsTo ρ (range n) (range n) := by
    intro i hi
    have hi' := mem_coe.mp hi
    have : (range n).filter (fun k => L k i) ⊂ range n := ⟨filter_subset ..,fun s => by
      have := (mem_filter.mp (s hi')).2
      simp [irr i hi'] at this⟩
    exact mem_coe.mpr (mem_range.mpr (by simpa using card_lt_card this))
  have inj : Set.InjOn ρ (range n) := by
    intro i hi j hj e
    by_contra ne
    by_cases h : L i j = true
    · exact (mono i hi j hj h).ne e
    exact (mono j hj i hi (by rw [anti j hj i hi (Ne.symm ne)]; simpa using h)).ne' e
  have sur : Set.SurjOn ρ (range n) (range n) := surjOn_of_injOn_of_card_le ρ maps inj le_rfl
  let σ := Function.invFunOn ρ ↑(range n)
  have mem (i) (hi : i ∈ range n) : σ i ∈ range n := Function.invFunOn_mem (sur hi)
  have val (i) (hi : i ∈ range n) : ρ (σ i) = i := Function.invFunOn_eq (sur hi)
  refine ⟨σ,⟨mem,?_,?_⟩,?_⟩
  · intro i hi j hj e
    rw [← val i hi,← val j hj,e]
  · intro i hi
    exact ⟨ρ i,maps hi,inj (mem _ (maps hi)) hi (val _ (maps hi))⟩
  intro i hi j hj ij
  by_contra h
  have ne : σ i ≠ σ j := fun e => by have := val i hi; rw [e,val j hj] at this; omega
  have := mono _ (mem j hj) _ (mem i hi)
    (by rw [anti _ (mem j hj) _ (mem i hi) ne.symm]; simpa using h)
  rw [val i hi,val j hj] at this
  omega

/-- Relabelling and reorienting the dual comes from the same operations on
the table itself. -/
lemma lift_dual (E : Finset ℕ) (r : ℕ) (χ : Finset ℕ → ZMod 2) {σ : ℕ → ℕ}
    (hσ : Set.BijOn σ ↑E ↑E) (w : ℕ → ZMod 2) :
    ∃ χ', Sim E E r χ χ' ∧ ∀ B ⊆ E, complement E χ' B =
      complement E χ (B.image σ) + chart (fun i j => decide (σ i < σ j)) w 0 B := by
  let M := fun i j => decide (σ i < σ j)
  let v := fun i => -w i - ∑ j ∈ E, pairBit M i j
  let c := -chart M v 0 E
  refine ⟨fun B => χ (B.image σ) + chart M v c B,⟨σ,v,c,hσ,fun B _ _ => rfl⟩,?_⟩
  intro B hB
  have im : (E \ B).image σ = E \ B.image σ := by
    ext y
    simp only [mem_image,mem_sdiff]
    constructor
    · rintro ⟨x,⟨hx,nx⟩,rfl⟩
      exact ⟨hσ.mapsTo hx,fun ⟨z,hz,e⟩ => nx (hσ.injOn (hB hz) hx e ▸ hz)⟩
    rintro ⟨hy,ny⟩
    obtain ⟨x,hx,rfl⟩ := hσ.surjOn hy
    exact ⟨x,⟨hx,fun h => ny ⟨x,h,rfl⟩⟩,rfl⟩
  have zero : chart M v c E = 0 := by
    have : chart M v c E = c + chart M v 0 E := by simp [chart]
    rw [this]; exact neg_add_cancel _
  have back : (fun i => -v i - ∑ j ∈ E, pairBit M i j) = w := by funext i; simp [v]
  simp only [complement]
  rw [im,dual_chart E M v c B hB,zero,back]

lemma swap_last (a b c : ℕ) : ({a,b,c} : Finset ℕ) = {a,c,b} := by ext; simp; tauto
lemma last_first (a b c : ℕ) : ({a,b,c} : Finset ℕ) = {c,a,b} := by ext; simp; tauto

/-- The three-term relation of a rank three table in the natural order. -/
lemma gp_natural {ψ : Finset ℕ → ZMod 2} {n : ℕ} (gp : UniformGP (range n) 3 ψ)
    (s i j k l : ℕ) (hs : s < n) (ij : i < j) (jk : j < k) (kl : k < l) (hl : l < n)
    (si : i ≠ s) (sj : j ≠ s) (sk : k ≠ s) (sl : l ≠ s) :
    ¬ (ψ {i,j,s} + ψ {k,l,s} = ψ {i,k,s} + ψ {j,l,s} + 1 ∧
      ψ {i,j,s} + ψ {k,l,s} = ψ {i,l,s} + ψ {j,k,s}) := by
  have h := gp 0 1 2 _ _ 0 (natural_frame _) {s} (by simpa using hs) (by simp)
    i (by simp [si]; omega) j (by simp [sj]; omega) k (by simp [sk]; omega)
    l (by simp [sl]; omega) (by simpa using ij) (by simpa using jk) (by simpa using kl)
  simpa only [natural_zero,sub_zero] using h

/-- Every table has an equivalent one whose dual is positive on all triples
through the label zero. -/
lemma normalize_dual {χ : Finset ℕ → ZMod 2} (gp : UniformGP (range 7) 4 χ) :
    ∃ χ', Sim (range 7) (range 7) 4 χ χ' ∧
      ∀ i j, 0 < i → i < j → j < 7 → complement (range 7) χ' {0,i,j} = 0 := by
  have g : UniformGP (range 7) 3 (complement (range 7) χ) := by
    simpa using dual_gp (by simp) gp
  let ψ := complement (range 7) χ
  let u : ℕ → ZMod 2 := fun i => if i ≤ 1 then 0 else ψ {0,1,i}
  let p : ℕ → ℕ → ZMod 2 := fun i j => ψ {0,i,j} + u i + u j
  let b : ℕ → ℕ → Bool := fun i j => decide (i = 0 ∨ p i j = 0)
  let L : ℕ → ℕ → Bool := fun i j => if i < j then b i j else if j < i then !b j i else false
  have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have two : ∀ t : ZMod 2, t + t = 0 := by decide
  have refl (i : ℕ) : L i i = false := by simp [L]
  have anti (i j : ℕ) (ne : i ≠ j) : L i j = !L j i := by
    rcases lt_or_gt_of_ne ne with g|g <;> simp [L,g,not_lt_of_ge g.le]
  have one (j : ℕ) (hj : 1 < j) : p 1 j = 0 := by
    simp only [p,u,le_refl,ite_true,show ¬ j ≤ 1 by omega,ite_false,add_zero,two]
  have sorted (i j k : ℕ) (ij : i < j) (jk : j < k) (hk : k ∈ range 7) :
      L i j = L j k → L i k = L i j := by
    rw [mem_range] at hk
    simp only [L,ij,jk,ij.trans jk,ite_true,b,show j ≠ 0 by omega,false_or]
    by_cases e : i = 0
    · simp [e]
    by_cases e' : i = 1
    · subst i; simp [one j ij,one k (by omega)]
    have h := gp_natural g 0 1 i j k (by omega) (by omega) ij jk hk
      (by omega) (by omega) (by omega) (by omega)
    rw [last_first 1 i,last_first j k,last_first 1 j,last_first i k,last_first 1 k,
      last_first i j] at h
    change ¬ (ψ _ + ψ _ = ψ _ + ψ _ + 1 ∧ ψ _ + ψ _ = ψ _ + ψ _) at h
    simp only [e,false_or,p,u,show ¬ i ≤ 1 by omega,show ¬ j ≤ 1 by omega,
      show ¬ k ≤ 1 by omega,ite_false]
    generalize ψ {0,1,i} = a1 at *
    generalize ψ {0,1,j} = a2 at *
    generalize ψ {0,1,k} = a3 at *
    generalize ψ {0,i,j} = a4 at *
    generalize ψ {0,i,k} = a5 at *
    generalize ψ {0,j,k} = a6 at *
    revert h
    revert a1 a2 a3 a4 a5 a6
    decide
  have trans (i) (hi : i ∈ range 7) (j) (hj : j ∈ range 7) (k) (hk : k ∈ range 7) :
      L i j → L j k → L i k := by
    by_cases a : i = j
    · subst i; simp [refl]
    by_cases b : j = k
    · subst j; simp [refl]
    by_cases c : i = k
    · subst i; rw [anti k j a]; grind
    have := anti i j a
    have := anti j k b
    have := anti i k c
    rcases lt_or_gt_of_ne a with a|a <;> rcases lt_or_gt_of_ne b with b|b <;>
      rcases lt_or_gt_of_ne c with c|c <;>
      first | omega | have := sorted i j k a b hk; grind
            | have := sorted i k j c b hj; grind
            | have := sorted k i j c a hj; grind
            | have := sorted j i k a c hk; grind
            | have := sorted j k i b c hi; grind
            | have := sorted k j i b a hi; grind
  obtain ⟨σ,hσ,inc⟩ := sort_order (n := 7) (fun i _ => refl i) (fun i _ j _ => anti i j) trans
  have h0 : (0 : ℕ) ∈ range 7 := by decide
  have z : σ 0 = 0 := by
    obtain ⟨k,hk,e⟩ := hσ.surjOn (mem_coe.mpr h0)
    by_cases hk0 : k = 0
    · rwa [hk0] at e
    have := inc 0 h0 k hk (by omega)
    rw [e] at this
    by_contra ne
    simp [L,b,Nat.pos_of_ne_zero ne] at this
  obtain ⟨χ',s,h⟩ := lift_dual (range 7) 4 χ hσ (fun i => u (σ i))
  refine ⟨χ',s,?_⟩
  intro i j hi ij hj
  have mi : i ∈ range 7 := mem_range.mpr (by omega)
  have mj : j ∈ range 7 := mem_range.mpr hj
  have ni : σ i ≠ 0 := fun e => hi.ne (hσ.injOn h0 mi (z.trans e.symm))
  have nj : σ j ≠ 0 := fun e => (hi.trans ij).ne (hσ.injOn h0 mj (z.trans e.symm))
  have nij : σ i ≠ σ j := fun e => ij.ne (hσ.injOn mi mj e)
  have l := inc i mi j mj ij
  rw [h _ (by simp [insert_subset_iff]; omega),image_insert,image_insert,image_singleton,z,
    chart_insert (by simp; omega),chart_insert (by simp; omega),
    sum_insert (by simp; omega),sum_singleton,sum_singleton]
  have c : chart (fun i j => decide (σ i < σ j)) (fun i => u (σ i)) 0 {j} = u (σ j) := by
    simp only [chart,sum_singleton,lt_self_iff_false,false_and,ite_false,add_zero,zero_add]
  have u0 : u 0 = 0 := by simp [u]
  have p0 (k) (hk : 0 < k) : pairBit (fun i j => decide (σ i < σ j)) 0 k = 0 := by
    simp [pairBit,invBit,z]
  rw [c,p0 i hi,p0 j (hi.trans ij),z,u0]
  change ψ _ + _ = 0
  rcases lt_or_gt_of_ne nij with g|g
  · have q : p (σ i) (σ j) = 0 := by simpa [L,b,g,ni] using l
    have : pairBit (fun i j => decide (σ i < σ j)) i j = 0 := by
      simp [pairBit,invBit,not_lt_of_ge g.le,not_lt_of_ge ij.le]
    rw [this]
    simp only [p] at q
    exact Eq.trans (by ring) q
  have q : p (σ j) (σ i) ≠ 0 := by simpa [L,b,g,not_lt_of_ge g.le,nj] using l
  have : pairBit (fun i j => decide (σ i < σ j)) i j = 1 := by
    simp [pairBit,invBit,g,ij,not_lt_of_ge ij.le]
  have q := (bit _).resolve_left q
  simp only [p,swap_last 0 (σ j)] at q
  rw [this]
  have := two 1
  grind

/-! ### The code of a normalized table -/

def signOf (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Bit t of the code x records the sign of the t-th triple; triples through
zero have index 20 and positive sign. -/
def Encodes (x : ℕ) (ψ : Finset ℕ → ZMod 2) : Prop :=
  ∀ k < 7, ∀ j < k, ∀ i < j, ψ {i,j,k} = signOf (x.testBit (triples.idxOf (i,j,k)))

set_option synthInstance.maxSize 1024 in
lemma triple_index : ∀ k < 7, ∀ j < k, ∀ i < j,
    (i = 0 ∧ triples.idxOf (i,j,k) = 20) ∨
    (0 < i ∧ triples.idxOf (i,j,k) < 20 ∧ triples[triples.idxOf (i,j,k)]! = (i,j,k)) := by
  decide +kernel

lemma exists_code (ψ : Finset ℕ → ZMod 2)
    (norm : ∀ i j, 0 < i → i < j → j < 7 → ψ {0,i,j} = 0) :
    ∃ x < 2^20, Encodes x ψ := by
  let f : Fin 20 → Bool := fun t =>
    decide (ψ {triples[t.val]!.1,triples[t.val]!.2.1,triples[t.val]!.2.2} = 1)
  refine ⟨Nat.ofBits f,Nat.ofBits_lt_two_pow f,?_⟩
  intro k hk j jk i ij
  rcases triple_index k hk j jk i ij with ⟨rfl,e⟩|⟨_,lt,e⟩
  · rw [e,Nat.testBit_ofBits_ge _ _ le_rfl,norm j k ij jk hk]; rfl
  rw [Nat.testBit_ofBits_lt _ _ lt]
  simp only [f,e]
  generalize ψ {i,j,k} = z
  revert z
  decide

lemma check_index : ∀ t < 20, ∀ v ∈ checksAt t, v.1 < t ∧ v.2.1 < t ∧ v.2.2 < t ∧
    ∃ l < 7, ∃ k < l, ∃ j < k, ∃ b < j, 0 < b ∧ v.1 = triples.idxOf (b,j,k) ∧
      v.2.1 = triples.idxOf (b,j,l) ∧ v.2.2 = triples.idxOf (b,k,l) ∧
      t = triples.idxOf (j,k,l) := by
  decide +kernel

lemma shift_bit (x i : ℕ) : (x >>> i) &&& 1 = (x.testBit i).toNat := by
  rw [Nat.toNat_testBit,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]

set_option synthInstance.maxSize 1024 in
/-- On five labels through zero at most one sign change occurs. -/
lemma one_change {ψ : Finset ℕ → ZMod 2} {x : ℕ} (gp : UniformGP (range 7) 3 ψ)
    (hx : x < 2^20) (h : Encodes x ψ) (t : ℕ) (ht : t < 20) :
    admissible t (x % 2^(t+1)) = true := by
  unfold admissible
  refine List.all_eq_true.mpr fun v hv => ?_
  obtain ⟨h₁,h₂,h₃,l,hl,k,kl,j,jk,b,bj,hb,e₁,e₂,e₃,e₄⟩ := check_index t ht v hv
  have zero (i j) (hi : 0 < i) (ij : i < j) (hj : j < 7) : ψ {0,i,j} = 0 := by
    rw [h j hj i ij 0 hi]
    rcases triple_index j hj i ij 0 hi with ⟨_,e⟩|⟨e,_⟩
    · rw [e,Nat.testBit_lt_two_pow hx]; rfl
    omega
  have gb := gp_natural gp b 0 j k l (by omega) (by omega) jk kl hl
    (by omega) (by omega) (by omega) (by omega)
  have gj := gp_natural gp j 0 b k l (by omega) hb (by omega) kl hl
    (by omega) (by omega) (by omega) (by omega)
  have gk := gp_natural gp k 0 b j l (by omega) hb bj (by omega) hl
    (by omega) (by omega) (by omega) (by omega)
  have gl := gp_natural gp l 0 b j k (by omega) hb bj jk (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [swap_last 0 j b,last_first k l b,swap_last 0 k b,last_first j l b,swap_last 0 l b,
    last_first j k b] at gb
  rw [last_first k l j,swap_last 0 k j,swap_last b l j,swap_last 0 l j,swap_last b k j] at gj
  rw [swap_last j l k,swap_last b l k,swap_last 0 l k] at gk
  rw [zero b j hb bj (by omega),zero b k hb (by omega) (by omega),zero b l hb (by omega) hl,
    h l hl k kl b (by omega),h l hl j (by omega) b bj,h k (by omega) j jk b bj,
    ← e₁,← e₂,← e₃] at gb
  rw [zero b j hb bj (by omega),zero j k (by omega) jk (by omega),
    zero j l (by omega) (by omega) hl,
    h l hl k kl j jk,h l hl j (by omega) b bj,h k (by omega) j jk b bj,
    ← e₁,← e₂,← e₄] at gj
  rw [zero b k hb (by omega) (by omega),zero j k (by omega) jk (by omega),
    zero k l (by omega) kl hl,
    h l hl k kl j jk,h l hl k kl b (by omega),h k (by omega) j jk b bj,
    ← e₁,← e₃,← e₄] at gk
  rw [zero b l hb (by omega) hl,zero j l (by omega) (by omega) hl,zero k l (by omega) kl hl,
    h l hl k kl j jk,h l hl k kl b (by omega),h l hl j (by omega) b bj,
    ← e₂,← e₃,← e₄] at gl
  simp only [shift_bit,Nat.testBit_mod_two_pow,show v.1 < t+1 by omega,
    show v.2.1 < t+1 by omega,show v.2.2 < t+1 by omega,show t < t+1 by omega,
    decide_true,Bool.true_and]
  generalize x.testBit v.1 = p at *
  generalize x.testBit v.2.1 = q at *
  generalize x.testBit v.2.2 = r at *
  generalize x.testBit t = s at *
  clear e₁ e₂ e₃ e₄ h₁ h₂ h₃ hv
  revert gb gj gk gl
  revert p q r s
  decide

lemma code_listed {ψ : Finset ℕ → ZMod 2} {x : ℕ} (gp : UniformGP (range 7) 3 ψ)
    (hx : x < 2^20) (h : Encodes x ψ) : x ∈ assignments 20 := by
  have step (t : ℕ) (ht : t ≤ 20) : x % 2^t ∈ assignments t := by
    induction t with
    | zero => simp [assignments,Nat.mod_one]
    | succ t ih =>
      change _ ∈ (assignments t).flatMap fun y => [y,y + (1 <<< t)].filter (admissible t)
      refine List.mem_flatMap.mpr ⟨x % 2^t,ih (by omega),List.mem_filter.mpr
        ⟨?_,one_change gp hx h t (by omega)⟩⟩
      rw [Nat.mod_pow_succ,Nat.one_shiftLeft]
      rcases Nat.mod_two_eq_zero_or_one (x / 2^t) with e|e <;> simp [e]
  have := step 20 le_rfl
  rwa [Nat.mod_eq_of_lt hx] at this

/-! ### Cyclic codes -/

/-- The order 1, …, t, 0, t+1, …, 6. -/
def cutOrder (t i j : ℕ) : Bool :=
  let key := fun i => if i = 0 then 2*t+1 else 2*i
  decide (key i < key j)

def cutSign (t : ℕ) (s : ZMod 2) (i : ℕ) : ZMod 2 :=
  if i = 0 then if t = 0 then 0 else 1+s
  else (if i ≤ t then 1 else 0) + if t = 0 then s else 1

set_option synthInstance.maxSize 1024 in
lemma cut_frame : ∀ t < 6, ∀ s : ZMod 2,
    Frame (range 7) (if t = 0 then 0 else 1) (if t = 0 then 1 else 0) (if t = 0 then 2 else 6)
      (cutOrder t) (cutSign t s) := by
  unfold Frame
  decide +kernel

lemma cut_values : ∀ t < 6, ∀ s : ZMod 2, ∀ k < 7, ∀ j < k, ∀ i < j,
    signOf ((cyclicLists[2*t+s.val]!).testBit (triples.idxOf (i,j,k))) =
      chart (cutOrder t) (cutSign t s) (if t = 0 then 0 else 1+s) {i,j,k} := by
  decide +kernel

lemma cut_cover : ∀ x ∈ cyclicLists, ∃ t < 6, ∃ s : ZMod 2, x = cyclicLists[2*t+s.val]! := by
  decide +kernel

lemma code_noncyclic {ψ : Finset ℕ → ZMod 2} {x : ℕ} (h : Encodes x ψ)
    (nc : Noncyclic (range 7) 3 ψ) : x ∉ cyclicLists := by
  intro hx
  obtain ⟨t,ht,s,rfl⟩ := cut_cover x hx
  refine nc _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ⟨_,_,if t = 0 then 0 else 1+s,cut_frame t ht s,?_⟩
  any_goals split_ifs <;> decide
  intro B hB sz
  obtain ⟨i,j,k,ij,jk,rfl⟩ := ordered_triple B sz
  have hk := mem_range.mp (hB (by simp : k ∈ ({i,j,k} : Finset ℕ)))
  rw [h k hk j jk i ij,cut_values t ht s k hk j jk i ij]

/-! ### Circuits as rows of the support list -/

/-- Index of the triple complementary to a basis. -/
def slot (B : Finset ℕ) : ℕ :=
  match (List.range 7).filter (· ∉ B) with
  | [i,j,k] => triples.idxOf (i,j,k)
  | _ => 20

def row (a b c d e : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(a,0,slot {b,c,d,e}),(b,1,slot {a,c,d,e}),(c,0,slot {a,b,d,e}),
    (d,1,slot {a,b,c,e}),(e,0,slot {a,b,c,d})]

set_option synthInstance.maxSize 1024 in
lemma row_mem : ∀ e < 7, ∀ d < e, ∀ c < d, ∀ b < c, ∀ a < b, row a b c d e ∈ supports := by
  decide +kernel

lemma mem_row : ∀ S ∈ supports, ∃ e < 7, ∃ d < e, ∃ c < d, ∃ b < c, ∃ a < b,
    S = row a b c d e := by
  decide +kernel

lemma slot_triple : ∀ k < 7, ∀ j < k, ∀ i < j,
    slot (range 7 \ {i,j,k}) = triples.idxOf (i,j,k) := by
  decide +kernel

lemma basis_sign {χ : Finset ℕ → ZMod 2} {x : ℕ} (h : Encodes x (complement (range 7) χ))
    {B : Finset ℕ} (hB : B ⊆ range 7) (sz : B.card = 4) : χ B = signOf (x.testBit (slot B)) := by
  obtain ⟨i,j,k,ij,jk,e⟩ := ordered_triple (range 7 \ B)
    (by rw [card_sdiff_of_subset hB,sz,card_range])
  have hk : k < 7 := by
    have : k ∈ range 7 \ B := e ▸ (by simp : k ∈ ({i,j,k} : Finset ℕ))
    exact mem_range.mp (mem_sdiff.mp this).1
  have c := h k hk j jk i ij
  rw [← slot_triple k hk j jk i ij,← e,complement,_root_.sdiff_sdiff_eq_self hB] at c
  exact c

/-! ### Bits of the masks -/

lemma negative_bit : ∀ i < 7, ∀ w < 256,
    (negativeAt i).testBit w = (decide (w < 128) && w.testBit i) := by
  decide +kernel

lemma positive_bit : ∀ i < 7, ∀ w < 256,
    (fullCube - negativeAt i).testBit w = (decide (w < 128) && !w.testBit i) := by
  decide +kernel

lemma mask_double : ∀ i < 7, fullCube - (fullCube - negativeAt i) = negativeAt i ∧
    negativeAt i < 2^128 := by
  decide +kernel

lemma full_bit (w : ℕ) : fullCube.testBit w = decide (w < 128) :=
  Nat.testBit_two_pow_sub_one 128 w

lemma full_sub {y : ℕ} (hy : y < 2^128) (w : ℕ) :
    (fullCube - y).testBit w = (decide (w < 128) && !y.testBit w) := by
  rw [← Nat.testBit_two_pow_sub_succ hy,fullCube]
  congr 1
  omega

/-- The signed value at one label of a circuit. -/
def sense (p : ℕ) (s l : Bool) : Bool := if s.toNat = p then !l else l

/-- A word is allowed when its signed values on the circuit are not constant. -/
def mixed (a b c d e : Bool) : Bool :=
  !((a && b && c && d && e) || (!a && !b && !c && !d && !e))

lemma allowed_row (x a b c d e w : ℕ) (ha : a < 7) (hb : b < 7) (hc : c < 7) (hd : d < 7)
    (he : e < 7) (hw : w < 128) :
    (allowed x (row a b c d e)).testBit w = mixed
      (sense 0 (x.testBit (slot {b,c,d,e})) (w.testBit a))
      (sense 1 (x.testBit (slot {a,c,d,e})) (w.testBit b))
      (sense 0 (x.testBit (slot {a,b,d,e})) (w.testBit c))
      (sense 1 (x.testBit (slot {a,b,c,e})) (w.testBit d))
      (sense 0 (x.testBit (slot {a,b,c,d})) (w.testBit e)) := by
  let m := fun k p t : ℕ =>
    if (x.testBit t).toNat = p then fullCube - negativeAt k else negativeAt k
  have on (k p t) (hk : k < 7) : (m k p t).testBit w = sense p (x.testBit t) (w.testBit k) := by
    unfold m sense
    split_ifs
    · simp [positive_bit k hk w (by omega),hw]
    simp [negative_bit k hk w (by omega),hw]
  have size (k p t) (hk : k < 7) : m k p t < 2^128 := by
    unfold m
    split_ifs
    · exact lt_of_le_of_lt (Nat.sub_le ..) (by decide +kernel)
    exact (mask_double k hk).2
  have off (k p t) (hk : k < 7) :
      (fullCube - m k p t).testBit w = !sense p (x.testBit t) (w.testBit k) := by
    rw [full_sub (size k p t hk),on k p t hk]; simp [hw]
  have small (k p t) : fullCube - m k p t < 2^128 :=
    lt_of_le_of_lt (Nat.sub_le ..) (by decide +kernel)
  simp only [allowed,row,List.foldl_cons,List.foldl_nil,shift_bit]
  change (fullCube - ((fullCube &&& m a 0 _ &&& m b 1 _ &&& m c 0 _ &&& m d 1 _ &&& m e 0 _) |||
    (fullCube &&& (fullCube - m a 0 _) &&& (fullCube - m b 1 _) &&& (fullCube - m c 0 _) &&&
      (fullCube - m d 1 _) &&& (fullCube - m e 0 _)))).testBit w = _
  rw [full_sub (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (size _ _ _ he))
    (Nat.and_lt_two_pow _ (small _ _ _)))]
  simp only [Nat.testBit_or,Nat.testBit_and,on _ _ _ ha,on _ _ _ hb,on _ _ _ hc,on _ _ _ hd,
    on _ _ _ he,off _ _ _ ha,off _ _ _ hb,off _ _ _ hc,off _ _ _ hd,off _ _ _ he,
    full_bit,hw,decide_true,Bool.true_and,mixed]

/-- All circuit tests at a full sign word. -/
def fits (x w : ℕ) : Bool := supports.all fun S => (allowed x S).testBit w

lemma fold_and {α : Type*} (l : List α) (g : α → ℕ) (y w : ℕ) :
    (l.foldl (fun y s => y &&& g s) y).testBit w =
      (y.testBit w && l.all fun s => (g s).testBit w) := by
  induction l generalizing y with
  | nil => simp
  | cons s l ih => simp [ih,Bool.and_assoc]

set_option synthInstance.maxSize 1024 in
lemma flip_index : ∀ w < 128, ∀ i < 7, w ^^^ 2^i < 128 ∧
    (w.testBit i = true → 2^i ≤ w ∧ (w - 2^i).testBit i = false ∧ w - 2^i = w ^^^ 2^i ∧
      ¬ (2^i+w < 128 ∧ (2^i+w).testBit i = true)) ∧
    (w.testBit i = false → 2^i+w < 128 ∧ (2^i+w).testBit i = true ∧ 2^i+w = w ^^^ 2^i ∧
      ¬ (2^i ≤ w ∧ (w - 2^i).testBit i = false)) := by
  decide +kernel

lemma complete_bit (x w : ℕ) : (completeMask x).testBit w =
    (decide (w < 128) && fits x w && (List.range 7).all fun i => fits x (w ^^^ 2^i)) := by
  let T := supports.foldl (fun y s => y &&& allowed x s) fullCube
  have ht (v : ℕ) : T.testBit v = (decide (v < 128) && fits x v) := by
    rw [fold_and,full_bit]; rfl
  change ((List.range 7).foldl (fun y i => y &&&
    (((T &&& negativeAt i) >>> (1 <<< i)) |||
      ((T &&& (fullCube - negativeAt i)) <<< (1 <<< i)))) T).testBit w = _
  rw [fold_and,ht]
  by_cases hw : w < 128
  · congr 1
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    refine forall₂_congr fun i hi => ?_
    rw [List.mem_range] at hi
    obtain ⟨lt,on,off⟩ := flip_index w hw i hi
    have hp : 2^i ≤ 2^6 := Nat.pow_le_pow_right (by omega) (by omega)
    have pos := Nat.two_pow_pos i
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_and,Nat.one_shiftLeft,negative_bit i hi _ (by omega),
      positive_bit i hi _ (by omega),ht,ht]
    cases e : w.testBit i
    · obtain ⟨_,_,c,d⟩ := off e
      by_cases le : 2^i ≤ w
      · have k : (w - 2^i).testBit i = true := by simpa [le] using d
        simp [k,c,lt,e]
      simp [le,c,lt,e]
    obtain ⟨a,_,c,d⟩ := on e
    by_cases small : 2^i+w < 128
    · have k : (2^i+w).testBit i = false := by simpa [small] using d
      simp [k,a,c,lt,e]
    simp [small,a,c,lt,e]
  simp [hw]

/-! ### Words, gap sets and the count -/

/-- The full sign word of a gap set, starting with a plus. -/
def word (y : Finset ℕ) : ℕ := ∑ i ∈ range 7, if letter y i = 1 then 2^i else 0

def gaps (w : ℕ) : Finset ℕ := (range 6).filter fun i => w.testBit i ≠ w.testBit (i+1)

lemma word_spec : ∀ y ∈ (range 6).powerset, word y < 128 ∧ (word y).testBit 0 = false ∧
    gaps (word y) = y ∧ (∀ k < 7, letter y k = signOf ((word y).testBit k)) := by
  decide +kernel

lemma word_flip : ∀ y ∈ (range 6).powerset, ∀ j < 7, y ∆ mask 7 j ∈ (range 6).powerset ∧
    word (y ∆ mask 7 j) = if j = 0 then 127 - (word y ^^^ 2^j) else word y ^^^ 2^j := by
  decide +kernel

lemma gaps_spec : ∀ w < 128, gaps w ∈ (range 6).powerset ∧
    (w.testBit 0 = false → word (gaps w) = w) := by
  decide +kernel

lemma antipode : ∀ w < 128, ∀ i < 7, (127 - w).testBit i = (!w.testBit i) ∧
    (127 - w) ^^^ 2^i = 127 - (w ^^^ 2^i) := by
  decide +kernel

lemma fits_antipode (x w : ℕ) (hw : w < 128) : fits x (127-w) = fits x w := by
  unfold fits
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  refine forall₂_congr fun S hS => ?_
  obtain ⟨e,he,d,hd,c,hc,b,hb,a,ha,rfl⟩ := mem_row S hS
  have flip (p : ℕ) (s l : Bool) : sense p s (!l) = !sense p s l := by
    unfold sense; split <;> rfl
  have mix (a b c d e : Bool) : mixed (!a) (!b) (!c) (!d) (!e) = mixed a b c d e := by
    revert a b c d e; decide
  rw [allowed_row x a b c d e _ (by omega) (by omega) (by omega) (by omega) he (by omega),
    allowed_row x a b c d e w (by omega) (by omega) (by omega) (by omega) he hw,
    (antipode w hw a (by omega)).1,(antipode w hw b (by omega)).1,(antipode w hw c (by omega)).1,
    (antipode w hw d (by omega)).1,(antipode w hw e he).1,flip,flip,flip,flip,flip,mix]

lemma complete_antipode (x w : ℕ) (hw : w < 128) :
    (completeMask x).testBit (127-w) = (completeMask x).testBit w := by
  rw [complete_bit,complete_bit,fits_antipode x w hw]
  have : ((List.range 7).all fun i => fits x ((127-w) ^^^ 2^i)) =
      (List.range 7).all fun i => fits x (w ^^^ 2^i) := by
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    refine forall₂_congr fun i hi => ?_
    rw [List.mem_range] at hi
    rw [(antipode w hw i hi).2,fits_antipode x _ (flip_index w hw i hi).1]
  rw [this]
  simp [hw,show 127-w < 128 by omega]

/-- A forbidden alternation on a circuit is a failed row test. -/
lemma alternation {χ : Finset ℕ → ZMod 2} {x : ℕ} (h : Encodes x (complement (range 7) χ))
    {y : Finset ℕ} (hy : y ∈ (range 6).powerset) (f : ℕ → ℕ) (h₁ : f 0 < f 1) (h₂ : f 1 < f 2)
    (h₃ : f 2 < f 3) (h₄ : f 3 < f 4) (h₅ : f 4 < 7) :
    (∀ i < 4, polarity 4 χ y f i ≠ polarity 4 χ y f (i+1)) ↔
      (allowed x (row (f 0) (f 1) (f 2) (f 3) (f 4))).testBit (word y) = false := by
  have e₀ : ((range (4+1)).erase 0).image f = {f 1,f 2,f 3,f 4} := by
    rw [show (range (4+1)).erase 0 = {1,2,3,4} by decide]; simp [image_insert]
  have e₁ : ((range (4+1)).erase 1).image f = {f 0,f 2,f 3,f 4} := by
    rw [show (range (4+1)).erase 1 = {0,2,3,4} by decide]; simp [image_insert]
  have e₂ : ((range (4+1)).erase 2).image f = {f 0,f 1,f 3,f 4} := by
    rw [show (range (4+1)).erase 2 = {0,1,3,4} by decide]; simp [image_insert]
  have e₃ : ((range (4+1)).erase 3).image f = {f 0,f 1,f 2,f 4} := by
    rw [show (range (4+1)).erase 3 = {0,1,2,4} by decide]; simp [image_insert]
  have e₄ : ((range (4+1)).erase 4).image f = {f 0,f 1,f 2,f 3} := by
    rw [show (range (4+1)).erase 4 = {0,1,2,3} by decide]; simp [image_insert]
  have val (a b c d : ℕ) (ab : a < b) (bc : b < c) (cd : c < d) (hd : d < 7) :
      χ {a,b,c,d} = signOf (x.testBit (slot {a,b,c,d})) := by
    apply basis_sign h
    · simp only [insert_subset_iff,singleton_subset_iff,mem_range]; omega
    rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),card_singleton]
  obtain ⟨hw,_,_,l⟩ := word_spec y hy
  have split (P : ℕ → Prop) : (∀ i < 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
    ⟨fun h => ⟨h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega)⟩,
      fun ⟨a,b,c,d⟩ i hi => by interval_cases i <;> assumption⟩
  rw [split,allowed_row x _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) h₅ hw]
  simp only [polarity_ne,Nat.reduceAdd] at e₀ e₁ e₂ e₃ e₄ ⊢
  rw [e₀,e₁,e₂,e₃,e₄,l _ (by omega),l _ (by omega),l _ (by omega),l _ (by omega),l _ h₅,
    val _ _ _ _ h₂ h₃ h₄ h₅,val _ _ _ _ (h₁.trans h₂) h₃ h₄ h₅,
    val _ _ _ _ h₁ (h₂.trans h₃) h₄ h₅,val _ _ _ _ h₁ h₂ (h₃.trans h₄) h₅,
    val _ _ _ _ h₁ h₂ h₃ (by omega)]
  generalize x.testBit _ = a
  generalize x.testBit _ = b
  generalize x.testBit _ = c
  generalize x.testBit _ = d
  generalize x.testBit _ = e
  generalize (word y).testBit _ = a'
  generalize (word y).testBit _ = b'
  generalize (word y).testBit _ = c'
  generalize (word y).testBit _ = d'
  generalize (word y).testBit _ = e'
  revert a b c d e a' b' c' d' e'
  decide +kernel

lemma tope_word {χ : Finset ℕ → ZMod 2} {x : ℕ} (h : Encodes x (complement (range 7) χ))
    {y : Finset ℕ} (hy : y ∈ (range 6).powerset) : y ∈ topes 4 7 χ ↔ fits x (word y) = true := by
  classical
  unfold fits
  rw [List.all_eq_true]
  constructor
  · intro t S hS
    obtain ⟨e,he,d,hd,c,hc,b,hb,a,ha,rfl⟩ := mem_row S hS
    by_contra bad
    let f := fun t : ℕ => if t = 0 then a else if t = 1 then b else if t = 2 then c else
      if t = 3 then d else e
    apply (mem_filter.mp t).2
    refine ⟨f,?_,?_,(alternation h hy f ha hb hc hd he).mpr (by simpa [f] using bad)⟩
    · intro i _; unfold f; split_ifs <;> omega
    intro i hi; interval_cases i <;> simpa [f]
  intro t
  refine mem_filter.mpr ⟨hy,?_⟩
  rintro ⟨f,hf,inc,alt⟩
  have h₁ := inc 0 (by omega)
  have h₂ := inc 1 (by omega)
  have h₃ := inc 2 (by omega)
  have h₄ := inc 3 (by omega)
  have h₅ := hf 4 le_rfl
  have bad := (alternation h hy f h₁ h₂ h₃ h₄ h₅).mp alt
  rw [t _ (row_mem _ h₅ _ h₄ _ h₃ _ h₂ _ h₁)] at bad
  contradiction

lemma cell_word {χ : Finset ℕ → ZMod 2} {x : ℕ} (h : Encodes x (complement (range 7) χ))
    {y : Finset ℕ} (hy : y ∈ (range 6).powerset) :
    y ∈ cells 7 (topes 4 7 χ) ↔ (completeMask x).testBit (word y) = true := by
  have hw := (word_spec y hy).1
  rw [mem_cells,ball,insert_subset_iff,image_subset_iff,complete_bit,Bool.and_eq_true,
    Bool.and_eq_true,List.all_eq_true,tope_word h hy]
  simp only [hw,decide_true,true_and,List.mem_range,mem_range]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  obtain ⟨hs,e⟩ := word_flip y hy j hj
  rw [tope_word h hs,e]
  split_ifs
  · rw [fits_antipode x _ (flip_index _ hw j hj).1]
  rfl

lemma lowest_bit (m : ℕ) (hm : m ≠ 0) : ∃ k, m.testBit k = true ∧
    ∀ i, (m &&& (m-1)).testBit i = (m.testBit i && decide (i ≠ k)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨a,rfl|rfl⟩
    · obtain ⟨k,hk,h⟩ := ih a (by omega) (by omega)
      refine ⟨k+1,by rw [Nat.testBit_add_one,Nat.mul_div_cancel_left _ (by omega)]; exact hk,?_⟩
      intro i
      cases i with
      | zero => simp
      | succ i =>
        have := h i
        rw [Nat.testBit_and] at this ⊢
        rw [Nat.testBit_add_one,Nat.testBit_add_one,Nat.mul_div_cancel_left _ (by omega),
          show (2*a-1)/2 = a-1 by omega,this]
        simp
    refine ⟨0,by simp,?_⟩
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_and,Nat.testBit_add_one,Nat.testBit_add_one,
        show (2*a+1)/2 = a by omega,show (2*a+1-1)/2 = a by omega]
      simp

lemma count_bits (n m : ℕ) (high : ∀ i, 128 ≤ i → m.testBit i = false)
    (hn : ((range 128).filter fun i => m.testBit i).card ≤ n) :
    countBits n m = ((range 128).filter fun i => m.testBit i).card := by
  induction n generalizing m with
  | zero => exact (Nat.le_zero.mp hn).symm
  | succ n ih =>
    change (if m = 0 then 0 else 1 + countBits n (m &&& (m-1))) = _
    by_cases h : m = 0
    · simp [h]
    obtain ⟨k,hk,low⟩ := lowest_bit m h
    have lt : k < 128 := by by_contra g; rw [high k (by omega)] at hk; contradiction
    have e : ((range 128).filter fun i => (m &&& (m-1)).testBit i) =
        ((range 128).filter fun i => m.testBit i).erase k := by
      ext i; simp only [mem_filter,mem_erase,low]; simp; tauto
    have mem : k ∈ (range 128).filter fun i => m.testBit i :=
      mem_filter.mpr ⟨mem_range.mpr lt,hk⟩
    have c := card_erase_add_one mem
    rw [ite_eq_right h,ih _ (fun i hi => by rw [low,high i hi]; rfl) (by rw [e]; omega),e]
    omega

/-- Complete projective cells are the complete full words up to antipody. -/
lemma number_code {χ : Finset ℕ → ZMod 2} {x : ℕ} (h : Encodes x (complement (range 7) χ)) :
    number 4 7 χ = sevenCount x := by
  classical
  let M := completeMask x
  let A := (range 128).filter fun i => M.testBit i
  have c : countBits 128 M = A.card := by
    apply count_bits
    · intro i hi; rw [complete_bit]; simp [show ¬ i < 128 by omega]
    exact (card_filter_le ..).trans (by simp)
  have even : (cells 7 (topes 4 7 χ)).card = (A.filter fun w => w.testBit 0 = false).card := by
    have sub {y} (hy : y ∈ cells 7 (topes 4 7 χ)) : y ∈ (range 6).powerset :=
      (mem_filter.mp (mem_filter.mp hy).1).1
    refine card_bij' (fun y _ => word y) (fun w _ => gaps w) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨a,b,_⟩ := word_spec y (sub hy)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr a,(cell_word h (sub hy)).mp hy⟩,b⟩
    · intro w hw
      obtain ⟨hw,z⟩ := mem_filter.mp hw
      obtain ⟨lt,t⟩ := mem_filter.mp hw
      obtain ⟨s,e⟩ := gaps_spec w (mem_range.mp lt)
      exact (cell_word h s).mpr (by rw [e z]; exact t)
    · intro y hy; exact (word_spec y (sub hy)).2.2.1
    intro w hw
    obtain ⟨hw,z⟩ := mem_filter.mp hw
    exact (gaps_spec w (mem_range.mp (mem_filter.mp hw).1)).2 z
  have odd : (A.filter fun w => w.testBit 0 = false).card =
      (A.filter fun w => ¬ w.testBit 0 = false).card := by
    have maps (w) (hw : w ∈ A) : 127-w ∈ A ∧ (127-w).testBit 0 = !w.testBit 0 := by
      obtain ⟨lt,t⟩ := mem_filter.mp hw
      rw [mem_range] at lt
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),(complete_antipode x w lt).trans t⟩,
        (antipode w lt 0 (by omega)).1⟩
    have back (w) (hw : w ∈ A) : 127-(127-w) = w := by
      have := mem_range.mp (mem_filter.mp hw).1
      omega
    refine card_bij' (fun w _ => 127-w) (fun w _ => 127-w) ?_ ?_
      (fun w hw => back w (mem_filter.mp hw).1) (fun w hw => back w (mem_filter.mp hw).1)
    · intro w hw
      obtain ⟨a,b⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(maps w a).1,by rw [(maps w a).2,b]; decide⟩
    intro w hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(maps w a).1,by rw [(maps w a).2]; simpa using b⟩
  have all := card_filter_add_card_filter_not (s := A) (fun w => w.testBit 0 = false)
  change _ = countBits 128 M / 2
  rw [number,c,even]
  omega

/-- Every uniform noncyclic rank four table on seven labels has the count of a
listed noncyclic code. -/
theorem rank_four (χ : Finset ℕ → ZMod 2) (gp : UniformGP (range 7) 4 χ)
    (nc : Noncyclic (range 7) 4 χ) :
    ∃ x ∈ assignments 20, x ∉ cyclicLists ∧ number 4 7 χ = sevenCount x := by
  obtain ⟨η,s,norm⟩ := normalize_dual gp
  have g : UniformGP (range 7) 3 (complement (range 7) η) := by
    simpa using dual_gp (by simp) (s.gp gp)
  have n : Noncyclic (range 7) 3 (complement (range 7) η) := by
    simpa using dual_nc _ _ _ (s.nc nc)
  obtain ⟨x,hx,h⟩ := exists_code _ norm
  exact ⟨x,code_listed g hx h,code_noncyclic h n,s.number.trans (number_code h)⟩

end RoudneffConjectureDim
