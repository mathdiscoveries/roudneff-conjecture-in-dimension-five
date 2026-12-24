/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Binary
public import RoudneffConjectureDim.Last
public import RoudneffConjectureDim.Relabel

/-! # A checker for one-element extension searches

Subsets of the ground set are numbers below `2^n`, sets of bases and sets of
words are numbers below `2^(2^n)`. A certificate is a stream of tokens read by
`run`. Nothing about the certificate is trusted: `run_sound` holds for every
stream. -/

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-! ### Control operations -/

/-- Lazy choice. -/
noncomputable def sel {α : Type} (b : Bool) (x y : α) : α := @Bool.rec (fun _ => α) y x b

/-- Evaluate a number before continuing. -/
noncomputable def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x

lemma sel_eq {α : Type} (b : Bool) (x y : α) : sel b x y = if b then x else y := by
  cases b <;> rfl

lemma sel_iff {b x y : Bool} :
    sel b x y = true ↔ b = true ∧ x = true ∨ b = false ∧ y = true := by
  cases b <;> simp [sel_eq]

lemma force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- Exclusive or. -/
noncomputable def bx (a b : Bool) : Bool := sel a (sel b false true) b

/-- Conjunction. -/
noncomputable def both (a b : Bool) : Bool := sel a b false

lemma both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  revert a b; unfold both; simp [sel_eq]

/-- A Boolean as a sign bit. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bx_eq : ∀ a b, bx a b = (a ^^ b) := by intro a b; cases a <;> cases b <;> rfl
lemma bit_bx (a b : Bool) : bit (bx a b) = bit a + bit b := by
  rw [bx_eq]; revert a b; decide
lemma bit_injective : ∀ {a b : Bool}, bit a = bit b → a = b := by decide
lemma bit_decide : ∀ z : ZMod 2, bit (decide (z = 1)) = z := by decide

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := Nat.beq_eq ▸ Iff.rfl
lemma ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-! ### Folds over the digits of a set -/

/-- The number of elements of `S` below `n`. -/
noncomputable def size (S : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun i ih => sel (tb S i) (Nat.add ih 1) ih

/-- The parity of the number of elements of `S` below `s`. -/
noncomputable def par (S : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) false fun i ih => sel (tb S i) (sel ih false true) ih

/-- The union of `f j` over the elements `j` of `S` below `n`. -/
noncomputable def orOver (S : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun i ih => sel (tb S i) (Nat.lor ih (f i)) ih

/-- The numbers below `N` whose first `n` digits have exactly `r` ones. -/
noncomputable def sized (r n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun M ih =>
    sel (Nat.beq (size M n) r) (Nat.lor ih (Nat.pow 2 M)) ih

lemma dec_succ (n S : ℕ) :
    dec (n+1) S = if S.testBit n then insert n (dec n S) else dec n S := by
  unfold dec
  rw [range_add_one,filter_insert]

lemma size_eq (S n : ℕ) : size S n = (dec n S).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : size S (n+1) = sel (tb S n) (size S n + 1) (size S n) := rfl
    rw [e,sel_eq,tb_eq,ih,dec_succ]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [mem_dec])]
    · rfl

lemma par_eq {S s : ℕ} {X : Finset ℕ} (h : ∀ t < s, S.testBit t = decide (t ∈ X)) :
    bit (par S s) = ∑ t ∈ X, if t < s then (1 : ZMod 2) else 0 := by
  induction s with
  | zero => simp [par,bit]
  | succ s ih =>
    have e : par S (s+1) = sel (tb S s) (sel (par S s) false true) (par S s) := rfl
    have flip : ∀ b, bit (if b = true then false else true) = bit b + 1 := by decide
    have split : (∑ t ∈ X, if t < s+1 then (1 : ZMod 2) else 0) =
        (∑ t ∈ X, if t < s then (1 : ZMod 2) else 0) + if s ∈ X then 1 else 0 := by
      rw [← sum_ite_eq' X s fun _ => (1 : ZMod 2),← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rcases lt_trichotomy t s with a | a | a
      · simp [a,a.ne,Nat.lt_succ_of_lt a]
      · simp [a]
      · simp [a.ne',not_lt_of_ge a.le,show ¬ t < s+1 by omega]
    rw [e,sel_eq,sel_eq,tb_eq,h s (by omega),split,← ih fun t ht => h t (by omega)]
    by_cases m : s ∈ X
    · simp only [m,decide_true,ite_true,flip]
    · simp [m]

lemma testBit_orOver {S n m : ℕ} {f : ℕ → ℕ} :
    (orOver S f n).testBit m = true ↔ ∃ j < n, S.testBit j = true ∧ (f j).testBit m = true := by
  induction n with
  | zero => simp [orOver]
  | succ n ih =>
    have e : orOver S f (n+1) = sel (tb S n) (orOver S f n ||| f n) (orOver S f n) := rfl
    rw [e,sel_eq,tb_eq]
    split_ifs with h
    · rw [Nat.testBit_or,Bool.or_eq_true,ih]
      constructor
      · rintro (⟨j,a,b⟩ | b)
        · exact ⟨j,by omega,b⟩
        · exact ⟨n,by omega,h,b⟩
      rintro ⟨j,a,b,c⟩
      by_cases e : j = n
      · subst e; exact Or.inr c
      · exact Or.inl ⟨j,by omega,b,c⟩
    rw [ih]
    constructor
    · rintro ⟨j,a,b⟩; exact ⟨j,by omega,b⟩
    rintro ⟨j,a,b,c⟩
    exact ⟨j,by_contra fun g => h ((show j = n by omega) ▸ b),b,c⟩

lemma testBit_sized {r n N m : ℕ} :
    (sized r n N).testBit m = true ↔ m < N ∧ (dec n m).card = r := by
  induction N with
  | zero => simp [sized]
  | succ N ih =>
    have e : sized r n (N+1) =
      sel (Nat.beq (size N n) r) (sized r n N ||| 2^N) (sized r n N) := rfl
    rw [e,sel_eq]
    split_ifs with h
    all_goals rw [beq_iff,size_eq] at h
    · rw [Nat.testBit_or,testBit_pow,Bool.or_eq_true,ih,decide_eq_true_eq]
      constructor
      · rintro (⟨a,b⟩ | rfl)
        · exact ⟨by omega,b⟩
        · exact ⟨by omega,h⟩
      rintro ⟨a,b⟩
      by_cases e : N = m
      · exact Or.inr e
      · exact Or.inl ⟨by omega,b⟩
    rw [ih]
    constructor
    · rintro ⟨a,b⟩; exact ⟨by omega,b⟩
    rintro ⟨a,b⟩
    exact ⟨by_contra fun g => h ((show N = m by omega) ▸ b),b⟩

lemma code_dec {n M : ℕ} (h : M < 2^n) : code (dec n M) = M := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_code,Bool.eq_iff_iff,decide_eq_true_eq,mem_dec]
  refine ⟨fun g => g.2,fun g => ⟨by_contra fun ge => ?_,g⟩⟩
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp ge)))] at g
  exact Bool.false_ne_true g

/-- The sign table stored in the digits of `V`. -/
def tab (V : ℕ) (B : Finset ℕ) : ZMod 2 := bit (V.testBit (code B))

lemma tab_dec {V n M : ℕ} (h : M < 2^n) : tab V (dec n M) = bit (V.testBit M) := by
  rw [tab,code_dec h]

/-! ### Words as numbers -/

/-- The letters of a normalized word after the first one, as digits. -/
noncomputable def enc (n : ℕ) (x : Finset ℕ) : ℕ :=
  code ((range (n-1)).filter fun i => letter x (i+1) = 1)

/-- The letter at `i` of the word with digits `m`. -/
def lett (m : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => m.testBit i

lemma letter_enc {n i : ℕ} (hi : i < n) (x : Finset ℕ) :
    bit (lett (enc n x) i) = letter x i := by
  cases i with
  | zero => simp [lett,letter,runIndex,bit]
  | succ i =>
    rw [lett,enc,testBit_code]
    simp only [mem_filter,mem_range,show i < n-1 by omega,true_and]
    exact bit_decide _

lemma enc_lt (n : ℕ) (x : Finset ℕ) : enc n x < 2^(n-1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [enc,testBit_code]
  simp only [mem_filter,mem_range,decide_eq_false_iff_not]
  omega

lemma enc_inj {n : ℕ} {x y : Finset ℕ} (hx : x ⊆ range (n-1)) (hy : y ⊆ range (n-1))
    (e : enc n x = enc n y) : x = y := by
  have same (i) (hi : i < n) : letter x i = letter y i := by
    rw [← letter_enc hi,← letter_enc hi,e]
  ext i
  by_cases hi : i < n-1
  · have a := same (i+1) (by omega)
    rw [letter_step,letter_step,same i (by omega)] at a
    have b := add_left_cancel a
    by_cases p : i ∈ x <;> by_cases q : i ∈ y <;> simp [p,q] at b ⊢
  · exact ⟨fun h => absurd (mem_range.mp (hx h)) hi,fun h => absurd (mem_range.mp (hy h)) hi⟩

/-- All words on `H` free letters. -/
def full (H : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 H)) 1

/-- The words whose digit `i` is zero. -/
def zeros (H i : ℕ) : ℕ := Nat.div (full H) (Nat.add (Nat.pow 2 (Nat.pow 2 i)) 1)

/-- The words whose letter `i` is `b`. -/
noncomputable def want (H : ℕ) : ℕ → Bool → ℕ :=
  Nat.rec (motive := fun _ => Bool → ℕ) (fun b => sel b 0 (full H)) fun i _ b =>
    sel b (Nat.xor (full H) (zeros H i)) (zeros H i)

lemma testBit_full (H m : ℕ) : (full H).testBit m = decide (m < 2^H) :=
  Nat.testBit_two_pow_sub_one ..

/-- The digit masks are correct for words on `H` free letters. -/
def Masks (H : ℕ) : Prop := ∀ i < H, ∀ m < 2^H, (zeros H i).testBit m = !(m.testBit i)

lemma masks : ∀ H < 10, Masks H := by
  unfold Masks
  decide +kernel

lemma testBit_want {H i m : ℕ} (hH : H < 10) (hi : i ≤ H) (hm : m < 2^H) (b : Bool) :
    (want H i b).testBit m = true ↔ lett m i = b := by
  cases i with
  | zero =>
    have e : want H 0 b = sel b 0 (full H) := rfl
    rw [e,sel_eq]
    cases b <;> simp [lett,testBit_full,hm]
  | succ i =>
    have e : want H (i+1) b = sel b (full H ^^^ zeros H i) (zeros H i) := rfl
    rw [e,sel_eq,lett]
    have := masks H hH i (by omega) m hm
    cases b <;> simp [Nat.testBit_xor,testBit_full,hm,this]

/-- Words agreeing with `a` on `T` below `i`: from `E` with at most one
exception, from `O` with none. -/
noncomputable def near (H T a : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun E O => Nat.lor E O) fun i ih E O =>
    sel (tb T i)
      (force (Nat.land E (want H i (tb a i))) fun E' =>
        force (Nat.lor (Nat.land O (want H i (tb a i)))
          (Nat.land E (want H i (sel (tb a i) false true)))) fun O' => ih E' O')
      (ih E O)

lemma near_sound {H T a i E O m : ℕ} (hH : H < 10) (hi : i ≤ H+1) (hm : m < 2^H)
    (h : (near H T a i E O).testBit m = true) :
    (E.testBit m = true ∧ ∃ q, ∀ j < i, T.testBit j = true → j ≠ q → lett m j = a.testBit j) ∨
    (O.testBit m = true ∧ ∀ j < i, T.testBit j = true → lett m j = a.testBit j) := by
  induction i generalizing E O with
  | zero =>
    have e : near H T a 0 E O = E ||| O := rfl
    rw [e,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.imp (fun h => ⟨h,0,by simp⟩) fun h => ⟨h,by simp⟩
  | succ i ih =>
    have e : near H T a (i+1) E O = sel (tb T i)
      (force (E &&& want H i (tb a i)) fun E' =>
        force ((O &&& want H i (tb a i)) ||| (E &&& want H i (sel (tb a i) false true)))
          fun O' => near H T a i E' O') (near H T a i E O) := rfl
    rw [e,sel_eq,force_eq,force_eq] at h
    split_ifs at h with t
    · rcases ih (by omega) h with ⟨u,q,g⟩ | ⟨u,g⟩
      · rw [Nat.testBit_and,Bool.and_eq_true,testBit_want hH (by omega) hm,tb_eq] at u
        refine Or.inl ⟨u.1,q,fun j hj tj ne => ?_⟩
        by_cases e : j = i
        · subst e; exact u.2
        · exact g j (by omega) tj ne
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,
        Bool.and_eq_true,testBit_want hH (by omega) hm,tb_eq] at u
      rcases u with u | u
      · refine Or.inr ⟨u.1,fun j hj tj => ?_⟩
        by_cases e : j = i
        · subst e; exact u.2
        · exact g j (by omega) tj
      exact Or.inl ⟨u.1,i,fun j hj tj ne => g j (by omega) tj⟩
    have off (j) (hj : j < i+1) (tj : T.testBit j = true) : j < i := by
      by_contra ge
      exact t (by rw [tb_eq,← show j = i by omega]; exact tj)
    exact (ih (by omega) h).imp
      (fun ⟨u,q,g⟩ => ⟨u,q,fun j hj tj => g j (off j hj tj) tj⟩)
      fun ⟨u,g⟩ => ⟨u,fun j hj tj => g j (off j hj tj) tj⟩

/-- The words excluded by the circuit `S` when its signs on `T` are `a`. -/
noncomputable def killMask (n S T a E O : ℕ) : ℕ :=
  Nat.lor (near (Nat.sub n 1) T a n E O) (near (Nat.sub n 1) T (Nat.xor a S) n E O)

/-- No word of a complete cell agrees with a circuit up to one letter. -/
lemma cell_circuit {r n : ℕ} {χ : Finset ℕ → ZMod 2} {x S : Finset ℕ}
    (hx : x ∈ cells n (topes r n χ)) (hs : S ⊆ range n) (sz : S.card = r+1) (κ : ZMod 2)
    (q : ℕ) (h : ∀ s ∈ S, s ≠ q → cofactor χ (letter x) S s = κ) : False := by
  obtain ⟨_,g,f⟩ := mem_cells_iff.mp hx
  by_cases hq : q ∈ S
  · by_cases e : cofactor χ (letter x) S q = κ
    · refine g S hs sz ⟨κ,fun s m => ?_⟩
      by_cases c : s = q
      · rw [c,e]
      · exact h s m c
    refine f q (mem_range.mp (hs hq)) S hs sz ⟨κ,fun s m => ?_⟩
    have split : cofactor χ (fun i => letter x i + if i = q then 1 else 0) S s =
        cofactor χ (letter x) S s + if s = q then 1 else 0 := by
      unfold cofactor; ring
    rw [split]
    by_cases c : s = q
    · subst c
      have : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
      rw [ite_eq_left rfl]; exact this _ _ e
    · rw [ite_eq_right c,add_zero]; exact h s m c
  exact g S hs sz ⟨κ,fun s m => h s m fun c => hq (c ▸ m)⟩

lemma kill_sound {r n S T a E O : ℕ} {χ : Finset ℕ → ZMod 2} {x : Finset ℕ} (h1 : 1 ≤ n)
    (hn : n ≤ 10) (hx : x ∈ cells n (topes r n χ)) (sz : (dec n S).card = r+1)
    (sub : ∀ j < n, T.testBit j = true → S.testBit j = true)
    (ha : ∀ j < n, T.testBit j = true →
      bit (a.testBit j) = χ (dec n (S ^^^ 2^j)) + bit (par S j))
    (hE : E.testBit (enc n x) = true → ∀ j < n, S.testBit j = true → T.testBit j = true)
    (hO : O.testBit (enc n x) = true →
      ∃ u, ∀ j < n, S.testBit j = true → j ≠ u → T.testBit j = true) :
    (killMask n S T a E O).testBit (enc n x) = false := by
  by_contra bad
  rw [Bool.not_eq_false] at bad
  have main : ∃ (k : Bool) (q : ℕ), ∀ j < n, S.testBit j = true → j ≠ q →
      T.testBit j = true ∧ lett (enc n x) j = (a.testBit j ^^ k) := by
    have use (k : Bool) (a' : ℕ) (e : ∀ j < n, T.testBit j = true → a'.testBit j = (a.testBit j ^^ k))
        (h : (near (n-1) T a' n E O).testBit (enc n x) = true) :
        ∃ (k : Bool) (q : ℕ), ∀ j < n, S.testBit j = true → j ≠ q →
          T.testBit j = true ∧ lett (enc n x) j = (a.testBit j ^^ k) := by
      rcases near_sound (by omega) (by omega) (enc_lt n x) h with ⟨b,q,g⟩ | ⟨b,g⟩
      · exact ⟨k,q,fun j hj s ne =>
          ⟨hE b j hj s,(g j hj (hE b j hj s) ne).trans (e j hj (hE b j hj s))⟩⟩
      obtain ⟨u,c⟩ := hO b
      exact ⟨k,u,fun j hj s ne => ⟨c j hj s ne,(g j hj (c j hj s ne)).trans (e j hj (c j hj s ne))⟩⟩
    have e : killMask n S T a E O = near (n-1) T a n E O ||| near (n-1) T (a ^^^ S) n E O := rfl
    rw [e,Nat.testBit_or,Bool.or_eq_true] at bad
    rcases bad with h | h
    · exact use false a (by simp) h
    · refine use true _ (fun j hj t => ?_) h
      rw [Nat.testBit_xor,sub j hj t]
  obtain ⟨k,q,h⟩ := main
  refine cell_circuit hx (dec_sub n S) sz (bit k) q fun s hs ne => ?_
  obtain ⟨hj,hS⟩ := mem_dec.mp hs
  obtain ⟨t,l⟩ := h s hj hS ne
  have p : bit (par S s) = ∑ t ∈ dec n S, if t < s then (1 : ZMod 2) else 0 :=
    par_eq fun t ht => by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,mem_dec]
      exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩
  rw [cofactor,← p,← letter_enc hj,l,← dec_erase hS,← bx_eq,bit_bx,ha s hj t]
  generalize χ (dec n (S ^^^ 2^s)) = y
  generalize bit (par S s) = z
  generalize bit k = w
  revert y z w; decide

/-! ### Counting the complete cells of a stored table -/

/-- The signs of the circuit `S` in the table `V`. -/
noncomputable def pat (n V S : ℕ) : ℕ :=
  orOver S (fun j => sel (bx (tb V (Nat.xor S (Nat.pow 2 j))) (par S j)) (Nat.pow 2 j) 0) n

lemma testBit_pat {n V S j : ℕ} (hj : j < n) (hS : S.testBit j = true) :
    (pat n V S).testBit j = bx (V.testBit (S ^^^ 2^j)) (par S j) := by
  rw [Bool.eq_iff_iff,pat,testBit_orOver]
  have f (i : ℕ) : (sel (bx (tb V (Nat.xor S (Nat.pow 2 i))) (par S i)) (Nat.pow 2 i) 0).testBit j
      = true ↔ bx (V.testBit (S ^^^ 2^i)) (par S i) = true ∧ i = j := by
    rw [sel_eq,tb_eq]
    change (if bx (V.testBit (S ^^^ 2^i)) (par S i) = true then 2^i else 0).testBit j = true ↔ _
    split_ifs with h
    · rw [testBit_pow,decide_eq_true_eq]; exact ⟨fun g => ⟨h,g⟩,fun g => g.2⟩
    · simp [h]
  constructor
  · rintro ⟨i,_,_,g⟩
    obtain ⟨c,rfl⟩ := (f i).mp g
    exact c
  exact fun g => ⟨j,hj,hS,(f j).mpr ⟨g,rfl⟩⟩

/-- The words surviving all circuits below `N` of the table `V`. -/
noncomputable def survivors (r n V : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (full (Nat.sub n 1)) fun S ih =>
    sel (Nat.beq (size S n) (Nat.succ r))
      (force ih fun l => force (pat n V S) fun a =>
        Nat.xor l (Nat.land l (killMask n S S a (full (Nat.sub n 1)) 0))) ih

/-- For `1 ≤ n ≤ 10`, an upper bound for the number of complete cells of the table
`V`. -/
noncomputable def count (r n V : ℕ) : ℕ :=
  pop (Nat.sub n 1) 1 (survivors r n V (Nat.pow 2 n))

/-- The number of cells is bounded by any covering set of words. -/
lemma number_le_pop {r n l : ℕ} {χ : Finset ℕ → ZMod 2}
    (h : ∀ x ∈ cells n (topes r n χ), l.testBit (enc n x) = true) :
    number r n χ ≤ pop (n-1) 1 l := by
  have inj : Set.InjOn (enc n) ↑(cells n (topes r n χ)) := fun x hx y hy e =>
    enc_inj (mem_cells_iff.mp hx).1 (mem_cells_iff.mp hy).1 e
  rw [number,← card_image_of_injOn inj]
  exact card_le_pop _ (forall_mem_image.mpr fun x hx => ⟨enc_lt n x,h x hx⟩)

theorem count_sound {r n V : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 10) :
    number r n (tab V) ≤ count r n V := by
  apply number_le_pop
  intro x hx
  have all : ∀ N ≤ 2^n, (survivors r n V N).testBit (enc n x) = true := by
    intro N hN
    induction N with
    | zero => exact (testBit_full ..).trans (decide_eq_true (enc_lt n x))
    | succ S ih =>
      have e : survivors r n V (S+1) = sel (Nat.beq (size S n) (r+1))
        (force (survivors r n V S) fun l => force (pat n V S) fun a =>
          l ^^^ (l &&& killMask n S S a (full (n-1)) 0)) (survivors r n V S) := rfl
      rw [e,sel_eq,force_eq,force_eq]
      split_ifs with sz
      all_goals rw [beq_iff,size_eq] at sz
      · rw [Nat.testBit_xor,Nat.testBit_and,ih (by omega),kill_sound h1 hn hx sz (fun _ _ h => h)
          (fun j hj h => ?_) (fun _ _ _ h => h) (by simp)]
        · rfl
        rw [testBit_pat hj h,bit_bx,tab_dec]
        exact Nat.xor_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by omega) hj)
      · exact ih (by omega)
  exact all _ le_rfl

/-! ### The search -/

/-- Partial knowledge of a table: `k` marks the known bases, `v` their signs,
and `l` a set of words containing every complete cell. -/
structure Inv (r n : ℕ) (χ : Finset ℕ → ZMod 2) (k v l : ℕ) : Prop where
  agree : ∀ m, k.testBit m = true → χ (dec n m) = bit (v.testBit m)
  cover : ∀ x ∈ cells n (topes r n χ), l.testBit (enc n x) = true

/-- Too few words remain. -/
noncomputable def cutOk (n K t l : ℕ) : Bool :=
  force (Nat.land l (Nat.sub (Nat.pow 2 (Nat.pow 2 (Nat.sub n 2))) 1)) fun lo =>
  force (Nat.shiftRight l (Nat.pow 2 (Nat.sub n 2))) fun hi =>
  force (pop (Nat.sub n 2) 1 (Nat.land lo hi)) fun a =>
    Nat.ble (Nat.succ (Nat.add (pop (Nat.sub n 2) 1 (Nat.lor lo hi)) (sel (Nat.ble a t) a t))) K

lemma enc_extend {h : ℕ} (b : Bool) {x : Finset ℕ} (hx : x ⊆ range h) :
    enc (h+2) (extend (h+1) b x) =
      enc (h+1) x + if letter x h + bit b = 1 then 2^h else 0 := by
  have low (i) (hi : i < h+1) : letter (extend (h+1) b x) i = letter x i := by
    rw [letter,letter,prior_letters x b hi]
  have last : letter (extend (h+1) b x) (h+1) = letter x h + bit b := by
    have off : h ∉ x := fun g => (lt_irrefl _) (mem_range.mp (hx g))
    rw [letter_step,low h (by omega)]
    cases b <;> simp [extend,off,bit]
  have F : (range h).filter (fun i => letter (extend (h+1) b x) (i+1) = 1) =
      (range h).filter fun i => letter x (i+1) = 1 :=
    filter_congr fun i hi => by rw [low (i+1) (by have := mem_range.mp hi; omega)]
  rw [enc,enc,show h+2-1 = h+1 from rfl,show h+1-1 = h from rfl,range_add_one,filter_insert,
    last,F]
  split_ifs with g
  · rw [code,sum_insert (by simp),add_comm]; rfl
  · rfl

/-- Count words on one letter less. -/
lemma side_le_pop {h w : ℕ} {C : Finset (Finset ℕ)} (sub : ∀ x ∈ C, x ⊆ range h)
    (g : ∀ x ∈ C, w.testBit (enc (h+1) x) = true) : C.card ≤ pop h 1 w := by
  have inj : Set.InjOn (enc (h+1)) ↑C := fun x hx y hy e =>
    enc_inj (n := h+1) (sub x hx) (sub y hy) e
  rw [← card_image_of_injOn inj]
  exact card_le_pop _ (forall_mem_image.mpr fun x hx => ⟨enc_lt (h+1) x,g x hx⟩)

lemma cut_sound {q h K t k v l : ℕ} {χ : Finset ℕ → ZMod 2}
    (inv : Inv (q+1) (h+2) χ k v l)
    (con : number q (h+1) (contractLast (h+1) χ) ≤ t) (ok : cutOk (h+2) K t l = true) :
    number (q+1) (h+2) χ < K := by
  classical
  let lo := l &&& (2^(2^h) - 1)
  let hi := l >>> 2^h
  have main : pop h 1 (lo ||| hi) + min (pop h 1 (lo &&& hi)) t < K := by
    have e : cutOk (h+2) K t l = force lo fun lo => force hi fun hi =>
      force (pop h 1 (lo &&& hi)) fun a =>
        Nat.ble (pop h 1 (lo ||| hi) + (sel (Nat.ble a t) a t) + 1) K := rfl
    rw [e,force_eq,force_eq,force_eq,ble_iff,sel_eq] at ok
    have m : (if Nat.ble (pop h 1 (lo &&& hi)) t = true then pop h 1 (lo &&& hi) else t) =
        min (pop h 1 (lo &&& hi)) t := by
      simp only [ble_iff,min_def]
    rw [m] at ok
    exact ok
  let T := topes (q+1) (h+2) χ
  have word (b : Bool) (x) (hx : x ∈ side (h+1) b (cells (h+2) T)) :
      (if letter x h + bit b = 1 then hi else lo).testBit (enc (h+1) x) = true := by
    obtain ⟨sub,hc⟩ := mem_side.mp hx
    have c := inv.cover _ hc
    have lt := enc_lt (h+1) x
    have sub : x ⊆ range h := sub
    rw [enc_extend b sub] at c
    split_ifs at c ⊢
    · rwa [Nat.testBit_shiftRight,add_comm]
    · rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by simpa using c,lt⟩
  have either : (side (h+1) false (cells (h+2) T) ∪ side (h+1) true (cells (h+2) T)).card ≤
      pop h 1 (lo ||| hi) := by
    refine side_le_pop (fun x hx => ?_) fun x hx => ?_
    · rcases mem_union.mp hx with g | g <;> exact (mem_side.mp g).1
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases mem_union.mp hx with g | g
    all_goals
      have := word _ x g
      split_ifs at this
      · exact Or.inr this
      · exact Or.inl this
  have joint : (side (h+1) false (cells (h+2) T) ∩ side (h+1) true (cells (h+2) T)).card ≤
      min (pop h 1 (lo &&& hi)) t := by
    refine le_min (side_le_pop (fun x hx => (mem_side.mp (mem_inter.mp hx).1).1)
      fun x hx => ?_) ?_
    · have a := word _ x (mem_inter.mp hx).1
      have b := word _ x (mem_inter.mp hx).2
      rw [Nat.testBit_and,Bool.and_eq_true]
      generalize letter x h = z at a b
      have cases : ∀ z : ZMod 2, (z = 0 ∨ z = 1) := by decide
      rcases cases z with rfl | rfl
      · exact ⟨by simpa [bit] using a,by simpa [bit] using b⟩
      · exact ⟨by simpa [bit,show (1:ZMod 2)+1 = 0 by decide] using b,by simpa [bit] using a⟩
    refine le_trans (card_le_card ?_) con
    refine (joint_cells (h+1) T (by omega)).trans fun x hx => ?_
    exact mem_cells.mpr ((mem_cells.mp hx).trans (joint_sub q (h+1) χ (by omega)))
  exact ((split_cells (h+1) T (by omega) (filter_subset ..)).trans
    (Nat.add_le_add either joint)).trans_lt main

/-- The bases needed to read the circuit `S` on `T`. -/
noncomputable def need (n S T : ℕ) : ℕ :=
  orOver T (fun j => Nat.pow 2 (Nat.xor S (Nat.pow 2 j))) n

/-- The signs these bases must have for the circuit to read `a`. -/
noncomputable def nval (n S T a : ℕ) : ℕ :=
  orOver T (fun j => sel (bx (tb a j) (par S j)) (Nat.pow 2 (Nat.xor S (Nat.pow 2 j))) 0) n

/-- The circuit `S` reads `a` on `T`. -/
noncomputable def reads (r n k v S T a : ℕ) : Bool :=
  both (Nat.beq (size S n) (Nat.succ r)) (both (Nat.beq (Nat.land k (need n S T)) (need n S T))
    (Nat.beq (Nat.land v (need n S T)) (nval n S T a)))

lemma reads_sound {r n k v l S T a : ℕ} {χ : Finset ℕ → ZMod 2} (inv : Inv r n χ k v l)
    (ok : reads r n k v S T a = true) : (dec n S).card = r+1 ∧
      ∀ j < n, T.testBit j = true →
        bit (a.testBit j) = χ (dec n (S ^^^ 2^j)) + bit (par S j) := by
  rw [reads,both_iff,both_iff,beq_iff,beq_iff,beq_iff,size_eq] at ok
  obtain ⟨sz,hk,hv⟩ := ok
  refine ⟨sz,fun j hj hT => ?_⟩
  have marked : (need n S T).testBit (S ^^^ 2^j) = true :=
    testBit_orOver.mpr ⟨j,hj,hT,(testBit_pow ..).trans (decide_eq_true rfl)⟩
  have known : k.testBit (S ^^^ 2^j) = true := by
    have := congrArg (fun z => z.testBit (S ^^^ 2^j)) hk
    change (k &&& need n S T).testBit _ = _ at this
    rw [Nat.testBit_and,marked,Bool.and_true] at this
    exact this
  have value : v.testBit (S ^^^ 2^j) = bx (a.testBit j) (par S j) := by
    have := congrArg (fun z => z.testBit (S ^^^ 2^j)) hv
    change (v &&& need n S T).testBit _ = _ at this
    rw [Nat.testBit_and,marked,Bool.and_true] at this
    rw [this,Bool.eq_iff_iff]

    rw [nval,testBit_orOver]
    constructor
    · rintro ⟨i,_,_,g⟩
      rw [sel_eq,tb_eq] at g
      split_ifs at g with c
      · have e : S ^^^ 2^i = S ^^^ 2^j := by
          have := (testBit_pow (S ^^^ 2^i) (S ^^^ 2^j)).symm.trans g
          exact of_decide_eq_true this
        have : i = j := Nat.pow_right_injective le_rfl (by
          have := congrArg (S ^^^ ·) e
          simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using this)
        rwa [this] at c
      · simp at g
    intro g
    refine ⟨j,hj,hT,?_⟩
    rw [sel_eq,tb_eq,ite_eq_left g]
    exact (testBit_pow ..).trans (decide_eq_true rfl)
  rw [inv.agree _ known,value,bit_bx,add_assoc,two_zero,add_zero]

/-- Remove from `l` the words in `m`. -/
def remove (l m : ℕ) : ℕ := Nat.xor l (Nat.land l m)

lemma testBit_remove {l m i : ℕ} (a : l.testBit i = true) (b : m.testBit i = false) :
    (remove l m).testBit i = true := by
  change (l ^^^ (l &&& m)).testBit i = true
  rw [Nat.testBit_xor,Nat.testBit_and,a,b]; rfl

lemma kill_full {r n k v l S a : ℕ} {χ : Finset ℕ → ZMod 2} (h1 : 1 ≤ n) (hn : n ≤ 10)
    (inv : Inv r n χ k v l) (ok : reads r n k v S S a = true) :
    Inv r n χ k v (remove l (killMask n S S a (full (Nat.sub n 1)) 0)) := by
  obtain ⟨sz,ha⟩ := reads_sound inv ok
  exact ⟨inv.agree,fun x hx => testBit_remove (inv.cover x hx)
    (kill_sound h1 hn hx sz (fun _ _ h => h) ha (fun _ _ _ h => h) (by simp))⟩

lemma kill_part {r n k v l S u a : ℕ} {χ : Finset ℕ → ZMod 2} (h1 : 1 ≤ n) (hn : n ≤ 10)
    (inv : Inv r n χ k v l) (hu : S.testBit u = true)
    (ok : reads r n k v S (Nat.xor S (Nat.pow 2 u)) a = true) :
    Inv r n χ k v
      (remove l (killMask n S (Nat.xor S (Nat.pow 2 u)) a 0 (full (Nat.sub n 1)))) := by
  obtain ⟨sz,ha⟩ := reads_sound inv ok
  have bits (j : ℕ) : (Nat.xor S (Nat.pow 2 u)).testBit j = true ↔
      S.testBit j = true ∧ j ≠ u := by
    change (S ^^^ 2^u).testBit j = true ↔ _
    rw [Nat.testBit_xor,testBit_pow]
    by_cases e : u = j
    · subst e; simp [hu]
    · simp [e,Ne.symm e]
  exact ⟨inv.agree,fun x hx => testBit_remove (inv.cover x hx)
    (kill_sound h1 hn hx sz (fun j _ h => ((bits j).mp h).1) ha (by simp)
      fun _ => ⟨u,fun j _ h ne => (bits j).mpr ⟨h,ne⟩⟩)⟩

/-- `S` with two more elements. -/
def two' (S i j : ℕ) : ℕ := Nat.lor (Nat.lor S (Nat.pow 2 j)) (Nat.pow 2 i)

/-- A three-term relation fails on known signs. -/
noncomputable def gpOk (r n k v S i j a b : ℕ) : Bool :=
  both (Nat.beq (Nat.add (size S n) 2) r) (both (Nat.ble (Nat.succ i) j)
  (both (Nat.ble (Nat.succ j) a) (both (Nat.ble (Nat.succ a) b) (both (Nat.ble (Nat.succ b) n)
  (both (sel (tb S i) false true) (both (sel (tb S j) false true)
  (both (sel (tb S a) false true) (both (sel (tb S b) false true)
  (both (tb k (two' S i j)) (both (tb k (two' S a b)) (both (tb k (two' S i a))
  (both (tb k (two' S j b)) (both (tb k (two' S i b)) (both (tb k (two' S j a))
  (both (bx (bx (tb v (two' S i j)) (tb v (two' S a b)))
    (bx (tb v (two' S i a)) (tb v (two' S j b))))
  (sel (bx (bx (tb v (two' S i j)) (tb v (two' S a b)))
    (bx (tb v (two' S i b)) (tb v (two' S j a)))) false true))))))))))))))))

lemma gp_sound {r n k v l S i j a b : ℕ} {χ : Finset ℕ → ZMod 2} (inv : Inv r n χ k v l)
    (gp : UniformGP (range n) r χ) (ok : gpOk r n k v S i j a b = true) : False := by
  have no : ∀ c, sel c false true = true ↔ c = false := by intro c; cases c <;> simp [sel_eq]
  simp only [gpOk,both_iff,beq_iff,ble_iff,no,tb_eq] at ok
  obtain ⟨sz,ij,ja,ab,hb,oi,oj,oa,ob,k1,k2,k3,k4,k5,k6,e1,e2⟩ := ok
  have sz : (dec n S).card + 2 = r := by rw [← size_eq]; exact sz
  have mem (x : ℕ) (hx : x < n) (ox : S.testBit x = false) : x ∈ range n \ dec n S := by
    rw [mem_sdiff,mem_range,mem_dec,ox]; simp [hx]
  have val (x y : ℕ) (hx : x < n) (hy : y < n) (g : k.testBit (two' S x y) = true) :
      χ (insert x (insert y (dec n S))) -
        chart (fun i j => decide (i < j)) (fun _ => 0) 0 (insert x (insert y (dec n S))) =
      bit (v.testBit (two' S x y)) := by
    rw [chart_natural,sub_zero,← inv.agree _ g]
    change _ = χ (dec n ((S ||| 2^y) ||| 2^x))
    rw [dec_insert hx,dec_insert hy]
  have rel := gp_order gp (L := fun i j => decide (i < j)) (by simp)
    (by intro i _ j _ ne; simp only [← not_le,← decide_not,not_not]; grind)
    (by intro i _ j _ k _; simp only [decide_eq_true_eq]; omega) (fun _ => 0) 0
    (dec n S) (dec_sub n S) sz i (mem i (by omega) oi) j (mem j (by omega) oj)
    a (mem a (by omega) oa) b (mem b (by omega) ob)
    (decide_eq_true (by omega)) (decide_eq_true (by omega)) (decide_eq_true (by omega))
  apply rel
  simp only [val i j (by omega) (by omega) k1,val a b (by omega) (by omega) k2,
    val i a (by omega) (by omega) k3,val j b (by omega) (by omega) k4,
    val i b (by omega) (by omega) k5,val j a (by omega) (by omega) k6]
  generalize v.testBit (two' S i j) = p1 at *
  generalize v.testBit (two' S a b) = p2 at *
  generalize v.testBit (two' S i a) = p3 at *
  generalize v.testBit (two' S j b) = p4 at *
  generalize v.testBit (two' S i b) = p5 at *
  generalize v.testBit (two' S j a) = p6 at *
  simp only [bx_eq] at e1 e2
  clear k1 k2 k3 k4 k5 k6 rel val
  revert p1 p2 p3 p4 p5 p6; decide

/-! ### Recognizing a listed table -/

/-- The entry `i` of a function stored in hexadecimal digits. -/
def nib (s i : ℕ) : ℕ := Nat.land (Nat.shiftRight s (Nat.mul 4 i)) 15

/-- The relabelling `s` maps `range n` onto itself. -/
noncomputable def permOk (n s : ℕ) : Bool :=
  Nat.beq (orOver (Nat.sub (Nat.pow 2 n) 1) (fun i => Nat.pow 2 (nib s i)) n)
    (Nat.sub (Nat.pow 2 n) 1)

lemma perm_sound {n s : ℕ} (ok : permOk n s = true) :
    Set.BijOn (nib s) ↑(range n) ↑(range n) := by
  rw [permOk,beq_iff] at ok
  have bits (m : ℕ) : m < n ↔ ∃ j < n, nib s j = m := by
    have := congrArg (fun z => z.testBit m) ok
    change (orOver (2^n-1) (fun i => 2^(nib s i)) n).testBit m = (2^n-1).testBit m at this
    rw [Nat.testBit_two_pow_sub_one,Bool.eq_iff_iff,testBit_orOver,decide_eq_true_eq] at this
    rw [← this]
    constructor
    · rintro ⟨j,a,_,b⟩; exact ⟨j,a,of_decide_eq_true ((testBit_pow ..).symm.trans b)⟩
    rintro ⟨j,a,b⟩
    exact ⟨j,a,(Nat.testBit_two_pow_sub_one ..).trans (decide_eq_true a),
      (testBit_pow ..).trans (decide_eq_true b)⟩
  have img : (range n).image (nib s) = range n := by
    ext m; simp only [mem_image,mem_range]; exact (bits m).symm
  have inj : Set.InjOn (nib s) ↑(range n) := injOn_of_card_image_eq (by rw [img])
  refine ⟨fun i hi => ?_,inj,fun m hm => ?_⟩
  · have := mem_image_of_mem (nib s) (mem_coe.mp hi)
    rw [img] at this; exact mem_coe.mpr this
  · rw [← img] at hm; simpa using hm

/-- Compare `V` with the relabelled known table on all completions of a basis. -/
noncomputable def simGo (k v V s u : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool → Bool)
    (fun cnt B m p => sel (Nat.beq cnt 0) (both (tb k m) (bx (bx (tb V B) (tb v m)) p)) true)
    fun i ih cnt B m p => sel (Nat.beq cnt 0) (both (tb k m) (bx (bx (tb V B) (tb v m)) p))
      (both (sel (Nat.ble cnt i) (ih cnt B m p) true)
        (force (Nat.lor B (Nat.pow 2 i)) fun B' =>
          force (Nat.lor m (Nat.pow 2 (nib s i))) fun m' =>
            sel (bx p (bx (tb u i) (par m (nib s i))))
              (ih (Nat.sub cnt 1) B' m' true) (ih (Nat.sub cnt 1) B' m' false)))

lemma sim_go {r n k v l V s u : ℕ} {χ : Finset ℕ → ZMod 2} (inv : Inv r n χ k v l)
    (hb : Set.BijOn (nib s) ↑(range n) ↑(range n)) (c : ZMod 2) (i : ℕ) (hi : i ≤ n) :
    ∀ (cnt : ℕ) (X : Finset ℕ) (p : Bool), X ⊆ range n → (∀ x ∈ X, i ≤ x) →
      bit p + 1 = chart (fun i j => decide (nib s i < nib s j)) (fun i => bit (tb u i)) c X →
      simGo k v V s u i cnt (code X) (code (X.image (nib s))) p = true →
      ∀ A ⊆ range i, A.card = cnt → tab V (A ∪ X) = χ ((A ∪ X).image (nib s)) +
        chart (fun i j => decide (nib s i < nib s j)) (fun i => bit (tb u i)) c (A ∪ X) := by
  have done (X : Finset ℕ) (p : Bool) (hX : X ⊆ range n)
      (hp : bit p + 1 =
        chart (fun i j => decide (nib s i < nib s j)) (fun i => bit (tb u i)) c X)
      (ok : both (tb k (code (X.image (nib s)))) (bx (bx (tb V (code X))
        (tb v (code (X.image (nib s))))) p) = true) :
      tab V X = χ (X.image (nib s)) +
        chart (fun i j => decide (nib s i < nib s j)) (fun i => bit (tb u i)) c X := by
    rw [both_iff,tb_eq,tb_eq,tb_eq] at ok
    have e := inv.agree _ ok.1
    rw [dec_code (image_sub hb hX)] at e
    rw [e,← hp,tab]
    have := ok.2
    generalize V.testBit (code X) = x at *
    generalize v.testBit (code (X.image (nib s))) = y at *
    simp only [bx_eq] at this
    clear e hp ok
    revert x y p; decide
  induction i with
  | zero =>
    intro cnt X p hX _ hp ok A hA sz
    have : A = ∅ := by simpa using hA
    subst this
    subst sz
    rw [empty_union]
    exact done X p hX hp ok
  | succ i ih =>
    intro cnt X p hX hx hp ok A hA sz
    have e : simGo k v V s u (i+1) cnt (code X) (code (X.image (nib s))) p =
      sel (Nat.beq cnt 0) (both (tb k (code (X.image (nib s))))
        (bx (bx (tb V (code X)) (tb v (code (X.image (nib s))))) p))
      (both (sel (Nat.ble cnt i) (simGo k v V s u i cnt (code X) (code (X.image (nib s))) p) true)
        (force (code X ||| 2^i) fun B' =>
          force (code (X.image (nib s)) ||| 2^(nib s i)) fun m' =>
            sel (bx p (bx (tb u i) (par (code (X.image (nib s))) (nib s i))))
              (simGo k v V s u i (cnt-1) B' m' true)
              (simGo k v V s u i (cnt-1) B' m' false))) := rfl
    rw [e,sel_eq] at ok
    split_ifs at ok with z
    · rw [beq_iff] at z
      have : A = ∅ := card_eq_zero.mp (sz.trans z)
      rw [this,empty_union]
      exact done X p hX hp ok
    rw [both_iff,sel_eq,force_eq,force_eq,code_insert,code_insert,← image_insert] at ok
    have hin : i < n := by omega
    by_cases m : i ∈ A
    · have off : i ∉ X := fun h => by have := hx i h; omega
      have subs : X.image (nib s) ⊆ range n := image_sub hb hX
      have step : bit (bx p (bx (tb u i) (par (code (X.image (nib s))) (nib s i)))) + 1 =
          chart (fun i j => decide (nib s i < nib s j)) (fun i => bit (tb u i)) c (insert i X) := by
        rw [chart_insert off,← hp,bit_bx,bit_bx,par_eq fun t _ => testBit_code _ t,
          sum_image (hb.injOn.mono (coe_subset.mpr hX))]
        have : (∑ x ∈ X, if nib s x < nib s i then (1 : ZMod 2) else 0) =
            ∑ j ∈ X, pairBit (fun i j => decide (nib s i < nib s j)) i j := by
          refine sum_congr rfl fun j hj => ?_
          have : i < j := by have := hx j hj; omega
          simp [pairBit,invBit,this,not_lt_of_ge this.le]
        rw [this]; ring
      have ok2 : simGo k v V s u i (cnt-1) (code (insert i X))
          (code ((insert i X).image (nib s)))
          (bx p (bx (tb u i) (par (code (X.image (nib s))) (nib s i)))) = true := by
        have := ok.2
        rw [sel_eq] at this
        split_ifs at this with g
        · rw [g]; exact this
        · rw [Bool.not_eq_true] at g; rw [g]; exact this
      have res := ih (by omega) (cnt-1) (insert i X) _
        (insert_subset (mem_range.mpr hin) hX)
        (fun x h => (mem_insert.mp h).elim (fun e => e.ge) fun h => by have := hx x h; omega)
        step ok2 (A.erase i)
        (fun x h => by
          have := mem_range.mp (hA (mem_erase.mp h).2)
          have := (mem_erase.mp h).1
          exact mem_range.mpr (by omega))
        (by rw [card_erase_of_mem m,sz])
      have un : A.erase i ∪ insert i X = A ∪ X := by
        rw [union_insert,← insert_union,insert_erase m]
      rwa [un] at res
    have hA' : A ⊆ range i := fun x h => by
      have := mem_range.mp (hA h)
      have : x ≠ i := fun e => m (e ▸ h)
      exact mem_range.mpr (by omega)
    have le : cnt ≤ i := by have := card_le_card hA'; rw [card_range] at this; omega
    have ok1 := ok.1
    rw [ite_eq_left (ble_iff.mpr le)] at ok1
    exact ih (by omega) cnt X p hX (fun x h => by have := hx x h; omega) hp ok1 A hA' sz

/-- Apply a test to one listed table. -/
noncomputable def pick (R : List ℕ) (f : ℕ → Bool) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun V _ ih i => sel (Nat.beq i 0) (f V) (ih (Nat.sub i 1))) R

lemma pick_sound {R : List ℕ} {f : ℕ → Bool} {i : ℕ} (h : pick R f i = true) :
    ∃ V ∈ R, f V = true := by
  induction R generalizing i with
  | nil => exact absurd h (by simp [pick])
  | cons V R ih =>
    have e : pick (V :: R) f i = sel (Nat.beq i 0) (f V) (pick R f (i-1)) := rfl
    rw [e,sel_eq] at h
    split_ifs at h
    · exact ⟨V,by simp,h⟩
    · obtain ⟨W,a,b⟩ := ih h
      exact ⟨W,by simp [a],b⟩

/-- The known table is listed table number `i`, up to relabelling `s`,
reorientation `u` and global sign `c`. -/
noncomputable def leafOk (r n k v : ℕ) (R : List ℕ) (i s u c : ℕ) : Bool :=
  both (permOk n s)
    (pick R (fun V => sel (Nat.beq c 0) (simGo k v V s u n r 0 0 true)
      (simGo k v V s u n r 0 0 false)) i)

lemma leaf_sound {r n k v l i s u c : ℕ} {R : List ℕ} {χ : Finset ℕ → ZMod 2}
    (inv : Inv r n χ k v l) (ok : leafOk r n k v R i s u c = true) :
    ∃ V ∈ R, Sim (range n) (range n) r χ (tab V) := by
  rw [leafOk,both_iff] at ok
  obtain ⟨V,hV,g⟩ := pick_sound ok.2
  have hb := perm_sound ok.1
  have use (p : Bool) (g : simGo k v V s u n r 0 0 p = true) :
      Sim (range n) (range n) r χ (tab V) := by
    refine ⟨nib s,fun i => bit (tb u i),bit p + 1,hb,fun B hB sz => ?_⟩
    have := sim_go inv hb (bit p + 1) n le_rfl r ∅ p (by simp) (by simp) (by simp [chart])
      (by simpa [code] using g) B hB sz
    rwa [union_empty] at this
  rw [sel_eq] at g
  split_ifs at g
  · exact ⟨V,hV,use _ g⟩
  · exact ⟨V,hV,use _ g⟩

/-! ### Running a certificate -/

/-- Postponed branches. -/
inductive Stack where
  | nil : Stack
  | cons (k v l : ℕ) (rest : Stack) : Stack

/-- Some postponed branch describes `χ`. -/
def Stack.Has (r n : ℕ) (χ : Finset ℕ → ZMod 2) : Stack → Prop
  | nil => False
  | cons k v l rest => Inv r n χ k v l ∨ rest.Has r n χ

/-- Digits `o, ..., o+w-1` of a token. -/
def fld (s o w : ℕ) : ℕ := Nat.land (Nat.shiftRight s o) (Nat.sub (Nat.pow 2 w) 1)

/-- Continue with the next postponed branch. -/
noncomputable def resume (f : ℕ → ℕ → ℕ → Stack → Bool) (st : Stack) : Bool :=
  @Stack.rec (fun _ => Bool) true (fun k v l rest _ => f k v l rest) st

/-- Read one token of the certificate `s` and continue with `ih`. -/
noncomputable def token (r n K t : ℕ) (R : List ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Stack → Bool)
    (s k v l : ℕ) (st : Stack) : Bool :=
  sel (Nat.beq (fld s 0 3) 0)
    (both (cutOk n K t l) (force (Nat.shiftRight s 3) fun s => resume (ih s) st)) <|
  sel (Nat.beq (fld s 0 3) 1)
    (force (fld s 3 10) fun S => force (fld s 13 10) fun a =>
      both (reads r n k v S S a)
        (force (Nat.shiftRight s 23) fun s =>
          force (remove l (killMask n S S a (full (Nat.sub n 1)) 0)) fun l => ih s k v l st)) <|
  sel (Nat.beq (fld s 0 3) 2)
    (force (fld s 3 10) fun S => force (fld s 13 10) fun a => force (fld s 23 4) fun u =>
      both (tb S u) (both (reads r n k v S (Nat.xor S (Nat.pow 2 u)) a)
        (force (Nat.shiftRight s 27) fun s =>
          force (remove l (killMask n S (Nat.xor S (Nat.pow 2 u)) a 0 (full (Nat.sub n 1))))
            fun l => ih s k v l st))) <|
  sel (Nat.beq (fld s 0 3) 3)
    (force (fld s 3 10) fun S => force (fld s 13 4) fun i => force (fld s 17 4) fun j =>
      force (fld s 21 4) fun a => force (fld s 25 4) fun b =>
      both (gpOk r n k v S i j a b)
        (force (Nat.shiftRight s 29) fun s => resume (ih s) st)) <|
  sel (Nat.beq (fld s 0 3) 4)
    (force (fld s 3 8) fun i => force (fld s 11 1) fun c => force (fld s 12 10) fun u =>
      force (fld s 22 40) fun p =>
      both (leafOk r n k v R i p u c)
        (force (Nat.shiftRight s 62) fun s => resume (ih s) st)) <|
  force (fld s 3 10) fun e =>
    both (sel (tb v e) false true)
      (force (Nat.shiftRight s 13) fun s => force (Nat.lor k (Nat.pow 2 e)) fun k =>
        force (Nat.lor v (Nat.pow 2 e)) fun v' => ih s k v l (Stack.cons k v' l st))

/-- Read the certificate `s` with the partial table `k, v` and the words `l`. -/
noncomputable def run (r n K t : ℕ) (R : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Stack → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Stack → Bool) (fun _ _ _ _ _ => false)
    fun _ ih => token r n K t R ih

lemma run_succ (r n K t : ℕ) (R : List ℕ) (f s k v l : ℕ) (st : Stack) :
    run r n K t R (f+1) s k v l st = token r n K t R (run r n K t R f) s k v l st := rfl

/-- What a successful run establishes. -/
def Goal (r n K : ℕ) (R : List ℕ) (χ : Finset ℕ → ZMod 2) : Prop :=
  number r n χ < K ∨ ∃ V ∈ R, Sim (range n) (range n) r χ (tab V)

theorem run_sound {q h K t : ℕ} {R : List ℕ} {χ : Finset ℕ → ZMod 2} (hn : h+2 ≤ 10)
    (gp : UniformGP (range (h+2)) (q+1) χ)
    (con : number q (h+1) (contractLast (h+1) χ) ≤ t) :
    ∀ (f s k v l : ℕ) (st : Stack), run (q+1) (h+2) K t R f s k v l st = true →
      Inv (q+1) (h+2) χ k v l ∨ st.Has (q+1) (h+2) χ → Goal (q+1) (h+2) K R χ := by
  intro f
  induction f with
  | zero => intro s k v l st h; exact absurd h (by simp [run])
  | succ f ih =>
    intro s k v l st ok inv
    have next (s : ℕ) (ok : resume (run (q+1) (h+2) K t R f s) st = true)
        (g : st.Has (q+1) (h+2) χ) : Goal (q+1) (h+2) K R χ := by
      cases st with
      | nil => exact g.elim
      | cons k v l rest => exact ih s k v l rest ok g
    rw [run_succ,token] at ok
    rcases sel_iff.mp ok with ⟨_,ok⟩ | ⟨_,ok⟩
    · rw [both_iff,force_eq] at ok
      exact inv.elim (fun i => Or.inl (cut_sound i con ok.1)) (next _ ok.2)
    rcases sel_iff.mp ok with ⟨_,ok⟩ | ⟨_,ok⟩
    · simp only [force_eq,both_iff] at ok
      exact ih _ _ _ _ _ ok.2 (inv.imp_left fun i => kill_full (by omega) hn i ok.1)
    rcases sel_iff.mp ok with ⟨_,ok⟩ | ⟨_,ok⟩
    · simp only [force_eq,both_iff] at ok
      obtain ⟨u,a,b⟩ := ok
      exact ih _ _ _ _ _ b (inv.imp_left fun i => kill_part (by omega) hn i (by rwa [← tb_eq]) a)
    rcases sel_iff.mp ok with ⟨_,ok⟩ | ⟨_,ok⟩
    · simp only [force_eq,both_iff] at ok
      exact inv.elim (fun i => (gp_sound i gp ok.1).elim) (next _ ok.2)
    rcases sel_iff.mp ok with ⟨_,ok⟩ | ⟨_,ok⟩
    · simp only [force_eq,both_iff] at ok
      exact inv.elim (fun i => Or.inr (leaf_sound i ok.1)) (next _ ok.2)
    simp only [force_eq,both_iff] at ok
    obtain ⟨a,b⟩ := ok
    refine ih _ _ _ _ _ b ?_
    generalize fld s 3 10 = e at a
    have clear : v.testBit e = false := by
      rw [← tb_eq]
      rcases sel_iff.mp a with ⟨_,a⟩ | ⟨a,_⟩
      · cases a
      · exact a
    rcases inv with inv | inv
    · have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have mark (w m : ℕ) : (Nat.lor w (Nat.pow 2 e)).testBit m = true ↔
          w.testBit m = true ∨ e = m := by
        change (w ||| 2^e).testBit m = true ↔ _
        rw [Nat.testBit_or,Bool.or_eq_true,testBit_pow,decide_eq_true_eq]
      rcases two (χ (dec (h+2) e)) with z | z
      · refine Or.inl ⟨fun m g => ?_,inv.cover⟩
        rcases (mark k m).mp g with g | rfl
        · exact inv.agree m g
        · rw [z,clear]; rfl
      · refine Or.inr (Or.inl ⟨fun m g => ?_,inv.cover⟩)
        by_cases c : e = m
        · subst c
          rw [z,(mark v e).mpr (Or.inr rfl)]; rfl
        · rw [inv.agree m (((mark k m).mp g).resolve_right c)]
          congr 1
          rw [Bool.eq_iff_iff,mark]; simp [c]
    · exact Or.inr (Or.inr inv)

end RoudneffConjectureDim
