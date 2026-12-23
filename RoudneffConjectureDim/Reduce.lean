/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Relabel
public import RoudneffConjectureDim.Transfer

@[expose] public section
namespace RoudneffConjectureDim
open Finset

lemma chart_add (L : ℕ → ℕ → Bool) (u w : ℕ → ZMod 2) (c : ZMod 2) (B : Finset ℕ) :
    chart L (fun i => u i + w i) c B = chart L u c B + ∑ i ∈ B, w i := by
  simp only [chart,sum_add_distrib]
  abel

/-- On sets of fixed size a constant reorientation is a global sign. -/
lemma chart_addend (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c t : ZMod 2) (B : Finset ℕ) :
    chart L (fun i => u i - t) (c + B.card * t) B = chart L u c B := by
  simp only [chart,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma frame_ne {E : Finset ℕ} {a b d i j : ℕ} {L : ℕ → ℕ → Bool} {u : ℕ → ZMod 2}
    (f : Frame E a b d L u) (hi : i ∈ E) (h : L i j) : i ≠ j := by
  rintro rfl; rw [f.1 i hi] at h; contradiction

/-- Dual pair terms are the pair terms of the complementary pair. -/
lemma dual_pair {E S : Finset ℕ} {r x y z w : ℕ} (χ : Finset ℕ → ZMod 2)
    (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c t : ZMod 2) (hS : S ⊆ E)
    (hx : x ∈ E \ S) (hy : y ∈ E \ S) (hz : z ∈ E \ S) (hw : w ∈ E \ S)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (sz : S.card + 2 + r = E.card) :
    let T := E \ (S ∪ {x,y,z,w})
    let v := fun i => -u i - ∑ j ∈ E, pairBit L i j
    complement E χ (insert x (insert y S)) - chart L u c (insert x (insert y S)) =
      χ (insert z (insert w T)) - chart L (fun i => v i - t)
        (chart L u c E + r * t) (insert z (insert w T)) := by
  intro T v
  rw [mem_sdiff] at hx hy hz hw
  have sub : insert x (insert y S) ⊆ E := insert_subset hx.1 (insert_subset hy.1 hS)
  have e : E \ insert x (insert y S) = insert z (insert w T) := by
    unfold T
    ext i
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton,not_or]
    grind
  have size : (insert z (insert w T)).card = r := by
    rw [← e,card_sdiff_of_subset sub,card_insert_of_notMem (by simp [xy,hx.2]),
      card_insert_of_notMem hy.2]
    omega
  have g := dual_chart E L u c _ (sdiff_subset (s := E) (t := insert x (insert y S)))
  rw [_root_.sdiff_sdiff_eq_self sub] at g
  have s := chart_addend L v (chart L u c E) t (insert z (insert w T))
  rw [size] at s
  rw [complement,g,e,s]

theorem dual_gp {E : Finset ℕ} {r : ℕ} {χ : Finset ℕ → ZMod 2} (hr : r ≤ E.card)
    (gp : UniformGP E r χ) : UniformGP E (E.card - r) (complement E χ) := by
  intro a b d L u c f S hS sz i hi j hj k hk l hl ij jk kl
  have iE := (mem_sdiff.mp hi).1
  have jE := (mem_sdiff.mp hj).1
  have kE := (mem_sdiff.mp hk).1
  have lE := (mem_sdiff.mp hl).1
  have ik := f.2.2.1 i iE j jE k kE ij jk
  have jl := f.2.2.1 j jE k kE l lE jk kl
  have il := f.2.2.1 i iE k kE l lE ik kl
  have nij := frame_ne f iE ij
  have nik := frame_ne f iE ik
  have nil' := frame_ne f iE il
  have njk := frame_ne f jE jk
  have njl := frame_ne f jE jl
  have nkl := frame_ne f kE kl
  let T := E \ (S ∪ {i,j,k,l})
  let v := fun i => -u i - ∑ j ∈ E, pairBit L i j
  have sum : S.card + 2 + r = E.card := by omega
  have sub : S ∪ {i,j,k,l} ⊆ E := union_subset hS (by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨iE,jE,kE,lE⟩)
  have dis : Disjoint S {i,j,k,l} := by
    simp only [disjoint_insert_right,disjoint_singleton_right]
    exact ⟨(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2,(mem_sdiff.mp hk).2,(mem_sdiff.mp hl).2⟩
  have four : ({i,j,k,l} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp [nij,nik,nil']),
      card_insert_of_notMem (by simp [njk,njl]),card_pair nkl]
  have size : T.card + 2 = r := by
    have h := card_le_card sub
    unfold T
    rw [card_sdiff_of_subset sub]
    rw [card_union_of_disjoint dis,four] at h ⊢
    omega
  have out (x : ℕ) (hx : x ∈ E) (h : x ∈ ({i,j,k,l} : Finset ℕ)) : x ∈ E \ T :=
    mem_sdiff.mpr ⟨hx,fun t => (mem_sdiff.mp t).2 (mem_union_right _ h)⟩
  have g := gp a b d L (fun i => v i - v a) (chart L u c E + r * v a)
    ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,sub_self _⟩ T sdiff_subset size
    i (out i iE (by simp)) j (out j jE (by simp)) k (out k kE (by simp)) l (out l lE (by simp))
    ij jk kl
  let p := fun x y => complement E χ (insert x (insert y S)) - chart L u c (insert x (insert y S))
  let q := fun x y => χ (insert x (insert y T)) - chart L (fun i => v i - v a)
    (chart L u c E + r * v a) (insert x (insert y T))
  have key {x y z w : ℕ} (h : ({x,y,z,w} : Finset ℕ) = {i,j,k,l}) (hx : x ∈ E \ S)
      (hy : y ∈ E \ S) (hz : z ∈ E \ S) (hw : w ∈ E \ S) (xy : x ≠ y) (xz : x ≠ z)
      (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) : p x y = q z w := by
    have e := dual_pair χ L u c (v a) hS hx hy hz hw xy xz xw yz yw sum
    rw [h] at e
    exact e
  change ¬ (q i j + q k l = q i k + q j l + 1 ∧ q i j + q k l = q i l + q j k) at g
  change ¬ (p i j + p k l = p i k + p j l + 1 ∧ p i j + p k l = p i l + p j k)
  rw [key rfl hi hj hk hl nij nik nil' njk njl,
    key (by ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm]) hk hl hi hj nkl nik.symm njk.symm nil'.symm njl.symm,
    key (by ext; simp only [mem_insert,mem_singleton,or_left_comm]) hi hk hj hl nik nij nil' njk.symm nkl,
    key (by ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm]) hj hl hi hk njl nij.symm njk nil'.symm nkl.symm,
    key (by ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm]) hi hl hj hk nil' nij nik njl.symm nkl.symm,
    key (by ext; simp only [mem_insert,mem_singleton,or_left_comm]) hj hk hi hl njk nij.symm njl nik.symm nkl]
  rwa [add_comm (q k l),add_comm (q j l),add_comm (q j k)]

/-- The order with inversion bits t on increasing pairs. -/
def bitOrder (t : ℕ → ℕ → ZMod 2) (i j : ℕ) : Bool :=
  if i < j then decide (t i j = 0) else if j < i then !decide (t j i = 0) else false

lemma bit_frame {n : ℕ} {t : ℕ → ℕ → ZMod 2} {u : ℕ → ZMod 2} (hu : u 0 = 0)
    (first : ∀ j, 0 < j → t 0 j = 0)
    (h : ∀ i j k, 0 < i → i < j → j < k → k < n → t i j = t j k → t i k = t i j) :
    Frame (range n) 0 0 1 (bitOrder t) u := by
  let L := bitOrder t
  have refl (a : ℕ) : L a a = false := by simp [L,bitOrder]
  have anti (i j : ℕ) (ne : i ≠ j) : L i j = !L j i := by
    rcases lt_or_gt_of_ne ne with g|g <;> simp [L,bitOrder,g,not_lt_of_ge g.le]
  refine ⟨fun i _ => refl i,fun i _ j _ => anti i j,?_,?_,by simp [bitOrder,first],hu⟩
  · intro i hi j hj k hk
    change L i j → L j k → L i k
    have sorted (a b c : ℕ) (ab : a < b) (bc : b < c) (hc : c ∈ range n) :
        L a b = L b c → L a c = L a b := by
      simp only [L,bitOrder,ab,bc,ab.trans bc,ite_true]
      rcases Nat.eq_zero_or_pos a with rfl|ha
      · simp [first b ab,first c (ab.trans bc)]
      have := h a b c ha ab bc (mem_range.mp hc)
      have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      have := bit (t a b)
      have := bit (t a c)
      have := bit (t b c)
      grind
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
  intro i _ ne
  have : 0 < i := by omega
  simp [bitOrder,this,first i this]

lemma bit_pair (t : ℕ → ℕ → ZMod 2) {i j : ℕ} (lt : i < j) :
    pairBit (bitOrder t) i j = t i j := by
  have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases bit (t i j) with e|e <;> simp [pairBit,invBit,bitOrder,lt,not_lt_of_ge lt.le,e]

lemma chart_single (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c : ZMod 2) (i : ℕ) :
    chart L u c {i} = c + u i := by
  simp only [chart,sum_singleton,lt_self_iff_false,false_and,ite_false,add_zero]

lemma chart_pair (L : ℕ → ℕ → Bool) (u : ℕ → ZMod 2) (c : ZMod 2) {i j : ℕ} (ne : i ≠ j) :
    chart L u c {i,j} = c + u j + u i + pairBit L i j := by
  rw [chart_insert (by simpa using ne),sum_singleton,chart_single]

/-- Uniform tables of rank at most two are alternating. -/
lemma rank_two {n q : ℕ} {ψ : Finset ℕ → ZMod 2} (hq : q ≤ 2)
    (gp : UniformGP (range n) q ψ) : ∃ a b d, Fits (range n) q a b d ψ := by
  let N := bitOrder fun _ _ => 0
  have nat (u : ℕ → ZMod 2) (hu : u 0 = 0) : Frame (range n) 0 0 1 N u :=
    bit_frame hu (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  interval_cases q
  · refine ⟨0,0,1,N,fun _ => 0,ψ ∅,nat _ rfl,?_⟩
    intro B _ sz
    rw [card_eq_zero.mp sz]; simp [chart]
  · refine ⟨0,0,1,N,fun i => ψ {i} - ψ {0},ψ {0},nat _ (sub_self _),?_⟩
    intro B _ sz
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    rw [chart_single]; ring
  let u := fun j => if j = 0 then 0 else ψ {0,j}
  let t := fun i j => if i = 0 then 0 else ψ {i,j} + u i + u j
  have two : ∀ z : ZMod 2, z+z = 0 := by decide
  refine ⟨0,0,1,bitOrder t,u,0,bit_frame (by simp [u]) (by simp [t]) ?_,?_⟩
  · intro i j k hi ij jk hk e
    have g := gp 0 0 1 N u 0 (nat u (by simp [u])) ∅ (empty_subset _) rfl
      0 (by simp; omega) i (by simp; omega) j (by simp; omega) k (by simp; omega)
      (by simp [N,bitOrder,hi]) (by simp [N,bitOrder,ij]) (by simp [N,bitOrder,jk])
    have zero (x : ℕ) (hx : 0 < x) : u x = ψ {0,x} := by simp [u,hx.ne']
    have pair (x y : ℕ) (h : x < y) : chart N u 0 {x,y} = u y + u x := by
      rw [chart_pair _ _ _ h.ne,bit_pair _ h]; ring
    have u0 : u 0 = 0 := by simp [u]
    simp only [insert_empty_eq] at g
    rw [pair 0 i hi,pair 0 j (by omega),pair 0 k (by omega),pair i j ij,pair j k jk,
      pair i k (by omega),u0,zero i hi,zero j (by omega),zero k (by omega)] at g
    simp only [t,hi.ne',(hi.trans ij).ne',ite_false,zero i hi,zero j (by omega),
      zero k (by omega)] at e ⊢
    have test : ∀ a b c x y z : ZMod 2,
      ¬ (x-(x+0) + (c-(z+y)) = y-(y+0) + (b-(z+x)) + 1 ∧
        x-(x+0) + (c-(z+y)) = z-(z+0) + (a-(y+x))) →
      a+x+y = c+y+z → b+x+z = a+x+y := by decide
    exact test _ _ _ _ _ _ g e
  intro B _ sz
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
  have main (i j : ℕ) (h : i < j) : ψ {i,j} = chart (bitOrder t) u 0 {i,j} := by
    rw [chart_pair _ _ _ h.ne,bit_pair _ h]
    by_cases e : i = 0
    · subst i; simp [t,u,h.ne']
    simp only [t,e,ite_false]
    grind
  rcases lt_or_gt_of_ne ne with h|h
  · exact main i j h
  rw [pair_comm]; exact main j i h

/-- Uniform tables of rank at least three and corank at most two are cyclic. -/
theorem corank_two {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 3 ≤ r) (h₁ : r ≤ n)
    (h₂ : n ≤ r+2) (gp : UniformGP (range n) r χ) : ¬ Noncyclic (range n) r χ := by
  intro nc
  have g := dual_gp (by rwa [card_range]) gp
  have h := dual_nc _ _ _ nc
  rw [card_range] at g h
  obtain ⟨a,b,d,f⟩ := rank_two (by omega) g
  have m (i : ℕ) (hi : i < 3) : i ∈ range n := mem_range.mpr (by omega)
  exact h 0 1 2 (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide))
    (by decide) (by decide) (by decide)
    (reanchor _ _ _ _ _ _ _ _ _ f (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide))
      (by decide) (by decide) (by decide))

lemma nc_congr {E : Finset ℕ} {r : ℕ} {χ η : Finset ℕ → ZMod 2}
    (h : ∀ B ⊆ E, B.card = r → χ B = η B) (nc : Noncyclic E r χ) : Noncyclic E r η := by
  rintro a b d ha hb hd ba da bd ⟨L,u,c,f,e⟩
  exact nc a b d ha hb hd ba da bd ⟨L,u,c,f,fun B hs sz => (h B hs sz).trans (e B hs sz)⟩

theorem move_last {s m : ℕ} {χ : Finset ℕ → ZMod 2} (hs : 4 ≤ s) (hm : s+4 ≤ m)
    (gp : UniformGP (range m) s χ) (z : ℕ) (hz : z ∈ range m)
    (del : Noncyclic ((range m).erase z) s χ)
    (con : Noncyclic ((range m).erase z) (m-s) (complement (range m) χ)) :
    ∃ η, UniformGP (range m) s η ∧ Sim (range m) (range m) s χ η ∧
      Noncyclic (range (m-1)) s η ∧
      Noncyclic (range (m-1)) (s-1) (contractLast (m-1) η) := by
  let σ := Equiv.swap z (m-1)
  let L := fun i j => decide (σ i < σ j)
  let η := fun B : Finset ℕ => χ (B.image σ) + chart L (fun _ => 0) 0 B
  have hz' := mem_range.mp hz
  have last : σ (m-1) = z := Equiv.swap_apply_right ..
  have maps (i : ℕ) (hi : i < m) : σ i < m := by
    simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega
  have invol (i : ℕ) : σ (σ i) = i := Equiv.swap_apply_self ..
  have whole : Set.BijOn σ ↑(range m) ↑(range m) := by
    refine ⟨fun i hi => ?_,σ.injective.injOn,fun i hi => ⟨σ i,?_,invol i⟩⟩ <;>
      simpa using maps i (by simpa using hi)
  have part : Set.BijOn σ ↑(range (m-1)) ↑((range m).erase z) := by
    refine ⟨fun i hi => ?_,σ.injective.injOn,fun i hi => ⟨σ i,?_,invol i⟩⟩
    · have hi : i < m-1 := by simpa using hi
      have ne : σ i ≠ z := fun e => by
        have := σ.injective (e.trans last.symm); omega
      simpa [ne] using maps i (by omega)
    have hi : i ≠ z ∧ i < m := by simpa [and_comm] using hi
    have ne : σ i ≠ m-1 := fun e => hi.1 (by rw [← invol i,e,last])
    have := maps i hi.2
    simp; omega
  have sim : Sim (range m) (range m) s χ η := ⟨σ,_,0,whole,fun _ _ _ => rfl⟩
  have simd : Sim ((range m).erase z) (range (m-1)) s χ η := ⟨σ,_,0,part,fun _ _ _ => rfl⟩
  have simc : Sim ((range m).erase z) (range (m-1)) (s-1) (fun C => χ (insert z C))
      (contractLast (m-1) η) := by
    refine ⟨σ,fun i => 0 + pairBit L (m-1) i,0,part,?_⟩
    intro B hB _
    have out : m-1 ∉ B := fun h => by simpa using hB h
    simp only [contractLast,η]
    rw [image_insert,last,chart_insert out,chart_add]
    ring
  refine ⟨η,sim.gp gp,sim,simd.nc del,simc.nc ?_⟩
  have h := dual_nc _ _ _ con
  rw [card_erase_of_mem hz,card_range,show m-1-(m-s) = s-1 by omega] at h
  refine nc_congr (fun B hB _ => ?_) h
  simp only [complement]
  congr 1
  ext i
  have : i ∈ B → i ≠ z ∧ i ∈ range m := fun h => mem_erase.mp (hB h)
  simp only [mem_sdiff,mem_erase,mem_insert]
  grind

lemma exists_first {E A : Finset ℕ} {a b d : ℕ} {L : ℕ → ℕ → Bool} {u : ℕ → ZMod 2}
    (f : Frame E a b d L u) (hA : A ⊆ E) (ne : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, x ≠ m → L m x := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨i,by simp,by simp⟩
  | cons i A hi _ ih =>
    rw [cons_eq_insert] at hA ⊢
    have iE := hA (mem_insert_self ..)
    obtain ⟨m,hm,h⟩ := ih ((subset_insert ..).trans hA)
    have mE := hA (mem_insert_of_mem hm)
    have im : i ≠ m := by rintro rfl; contradiction
    by_cases e : L m i
    · exact ⟨m,mem_insert_of_mem hm,fun x hx ne => by
        rcases mem_insert.mp hx with rfl|hx
        · exact e
        exact h x hx ne⟩
    have e' : L i m := by rw [f.2.1 i iE m mE im]; simp [e]
    refine ⟨i,mem_insert_self ..,fun x hx ne => ?_⟩
    have hx := (mem_insert.mp hx).resolve_left ne
    by_cases g : x = m
    · rwa [g]
    exact f.2.2.1 i iE m mE x (hA (mem_insert_of_mem hx)) e' (h x hx g)

/-- A set without an alternating quadruple is an initial segment after
rotating the order to a suitable member. -/
lemma interval_start {E B : Finset ℕ} {a b d : ℕ} {L : ℕ → ℕ → Bool} {u : ℕ → ZMod 2}
    (f : Frame E a b d L u) (hB : B ⊆ E) (ne : B.Nonempty)
    (alt : ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, ∀ l ∈ E, L i j → L j k → L k l →
      ¬ ((i ∈ B ∧ j ∉ B ∧ k ∈ B ∧ l ∉ B) ∨ (i ∉ B ∧ j ∈ B ∧ k ∉ B ∧ l ∈ B))) :
    ∃ s ∈ B, ∀ x ∈ B, ∀ y ∈ E, y ∉ B → rotateOrder L s x y := by
  classical
  have tr (x y z : ℕ) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) := f.2.2.1 x hx y hy z hz
  have anti (x y : ℕ) (hx : x ∈ E) (hy : y ∈ E) := f.2.1 x hx y hy
  let C := B.filter fun x => ∃ p ∈ B, ∃ q ∈ E, q ∉ B ∧ L p q ∧ L q x
  by_cases hC : C.Nonempty
  · obtain ⟨s,hs,first⟩ := exists_first f ((filter_subset _ _).trans hB) hC
    obtain ⟨sB,p,pB,q,qE,qB,pq,qs⟩ := mem_filter.mp hs
    have sE := hB sB
    have pE := hB pB
    refine ⟨s,sB,fun x xB y yE yB => ?_⟩
    have xE := hB xB
    have ys : y ≠ s := by rintro rfl; contradiction
    have xy : x ≠ y := by rintro rfl; contradiction
    have xq : x ≠ q := by rintro rfl; contradiction
    have yL : L y s := by
      by_contra h
      have sy : L s y := by rw [anti s y sE yE ys.symm]; simpa using h
      exact alt p pE q qE s sE y yE pq qs sy (Or.inl ⟨pB,qB,sB,yB⟩)
    have eq : L x y = L x s := by
      by_cases h : L x y
      · rw [h,tr x y s xE yE sE h yL]
      by_cases g : L x s
      · exfalso
        have yx : L y x := by rw [anti y x yE xE xy.symm]; simp [h]
        by_cases e : L q x
        · have hx : x ∈ C := mem_filter.mpr ⟨xB,p,pB,q,qE,qB,pq,e⟩
          have xs : x ≠ s := frame_ne f xE g
          have sx := first x hx xs
          rw [anti x s xE sE xs,sx] at g
          contradiction
        have xq' : L x q := by rw [anti x q xE qE xq]; simp [e]
        exact alt y yE x xE q qE s sE yx xq' qs (Or.inr ⟨yB,xB,qB,sB⟩)
      simp [h,g]
    simp [rotateOrder,eq,yL]
  obtain ⟨s,sB,first⟩ := exists_first f hB ne
  have sE := hB sB
  refine ⟨s,sB,fun x xB y yE yB => ?_⟩
  have xE := hB xB
  have ys : y ≠ s := by rintro rfl; contradiction
  have xy : x ≠ y := by rintro rfl; contradiction
  have xs : L x s = false := by
    by_cases e : x = s
    · rw [e,f.1 s sE]
    rw [anti x s xE sE e,first x xB e]; rfl
  by_cases h : L y s
  · have yx : L y x := by
      by_cases e : x = s
      · rwa [e]
      exact tr y s x yE sE xE h (first x xB e)
    simp [rotateOrder,xs,h,anti x y xE yE xy,yx]
  have sy : L s y := by rw [anti s y sE yE ys.symm]; simpa using h
  have yx : ¬ L y x := fun g => hC ⟨x,mem_filter.mpr ⟨xB,s,sB,y,yE,yB,sy,g⟩⟩
  simp [rotateOrder,xs,h,anti x y xE yE xy,yx]

/-- Number of predecessors of x in the order M on range n. -/
def place (n : ℕ) (M : ℕ → ℕ → Bool) (x : ℕ) : ℕ := ((range n).filter (M · x)).card

variable {n a b d : ℕ} {M : ℕ → ℕ → Bool} {u : ℕ → ZMod 2}

lemma place_lt (f : Frame (range n) a b d M u) {i j : ℕ} (hi : i ∈ range n)
    (hj : j ∈ range n) (h : M i j) : place n M i < place n M j := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (fun k hk => by
    obtain ⟨kE,ki⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨kE,f.2.2.1 k kE i hi j hj ki h⟩)]
  exact ⟨i,mem_filter.mpr ⟨hi,h⟩,by simp [f.1 i hi]⟩

lemma place_order (f : Frame (range n) a b d M u) {i j : ℕ} (hi : i ∈ range n)
    (hj : j ∈ range n) : M i j = decide (place n M i < place n M j) := by
  by_cases h : M i j
  · simp [h,place_lt f hi hj h]
  by_cases e : i = j
  · subst j; simp [f.1 i hi]
  have g : M j i := by rw [f.2.1 j hj i hi (Ne.symm e)]; simp [h]
  simp [h,(place_lt f hj hi g).le]

lemma place_bij (f : Frame (range n) a b d M u) :
    Set.BijOn (place n M) ↑(range n) ↑(range n) := by
  have maps : Set.MapsTo (place n M) ↑(range n) ↑(range n) := by
    intro i hi
    have hi : i ∈ range n := hi
    have h : place n M i < (range n).card :=
      card_lt_card ((filter_ssubset).mpr ⟨i,hi,by simp [f.1 i hi]⟩)
    simpa using h
  have inj : Set.InjOn (place n M) ↑(range n) := by
    intro i hi j hj e
    by_contra ne
    have a := place_order f hi hj
    have b := place_order f hj hi
    have := f.2.1 i hi j hj ne
    simp [a,b,e] at this
  exact ⟨maps,inj,surjOn_of_injOn_of_card_le _ maps inj le_rfl⟩

lemma place_initial (f : Frame (range n) a b d M u) {B : Finset ℕ} (hB : B ⊆ range n)
    (h : ∀ x ∈ B, ∀ y ∈ range n, y ∉ B → M x y) :
    B.image (place n M) = range B.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    refine mem_range.mpr (card_lt_card ((ssubset_iff_of_subset ?_).mpr
      ⟨x,hx,by simp [f.1 x (hB hx)]⟩))
    intro y hy
    obtain ⟨yE,yx⟩ := mem_filter.mp hy
    by_contra yB
    have := h x hx y yE yB
    rw [f.2.1 x (hB hx) y yE (by rintro rfl; contradiction),yx] at this
    contradiction
  rw [card_range,card_image_of_injOn ((place_bij f).2.1.mono hB)]

/-- A single wrong basis on a cyclic interval is the single flip up to
relabelling, reorientation and global sign. -/
theorem interval_sim {r n : ℕ} {χ : Finset ℕ → ZMod 2} (hr : 3 ≤ r) (hn : r < n)
    (err : IntervalError (range n) r χ) :
    Sim (range n) (range n) r (singleFlip r) χ := by
  obtain ⟨a,b,d,L,u,c,B,f,hB,sz,neg,pos,alt⟩ := err
  obtain ⟨s,sB,init⟩ := interval_start f hB (card_pos.mp (by omega)) alt
  have sE := hB sB
  obtain ⟨y,yE,yB⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := range n)
    (by rw [card_range]; omega)
  have g := rotated f sE (init s sB y yE yB)
  let M := rotateOrder L s
  let K : ZMod 2 := ((r-1 : ℕ) : ZMod 2)
  let w := fun i => if L i s then (1 : ZMod 2) else 0
  have im : B.image (place n M) = range r := by rw [place_initial g hB init,sz]
  have two : ∀ z : ZMod 2, z+z = 0 := by decide
  refine ⟨place n M,fun i => u i + K * w i,c,place_bij g,?_⟩
  intro W hW hc
  rw [← chart_congr (L := M) (u := fun i => u i + K * w i)
    (fun i hi j hj => place_order g (hW hi) (hW hj)) (fun _ _ => rfl),chart_add,← mul_sum,
    pair_delta (L := L) (w := w) (z := 0) (fun i _ j _ ne => rotate_delta L s i j ne) hW,hc]
  have flip : singleFlip r (W.image (place n M)) = if W = B then 1 else 0 := by
    unfold singleFlip
    congr 1
    apply propext
    constructor
    · intro h
      refine eq_of_subset_of_card_le (fun i hi => ?_) (by omega)
      have := h (mem_image_of_mem _ hi)
      rw [← im] at this
      obtain ⟨j,hj,e⟩ := mem_image.mp this
      rwa [← (place_bij g).2.1 (hB hj) (hW hi) e]
    rintro rfl
    rw [im]
  rw [flip]
  have t := two (K * ∑ i ∈ W, w i)
  change _ = _ + (chart L u c W + K * _ + _ * 0 + K * _)
  rw [mul_zero,add_zero,add_assoc,t,add_zero]
  by_cases e : W = B
  · subst W
    have test : ∀ x y : ZMod 2, x ≠ y → x = 1 + y := by decide
    simpa using test _ _ neg
  simpa [e] using pos W hW hc e

end RoudneffConjectureDim
