/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace RoudneffConjectureDim
open Finset

/-- Lexicographic triples on labels one through six. -/
def triples : List (ℕ × ℕ × ℕ) :=
  (List.range 7).flatMap fun i => if i = 0 then [] else
    (List.range 7).flatMap fun j => if i < j then
      ((List.range 7).filter (j < ·)).map fun k => (i,j,k)
    else []

/-- The three earlier entries of a quadruple whose last entry is at t. -/
def checksAt (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  let (j,k,l) := triples[t]!
  (List.range (j-1)).map fun b =>
    (triples.idxOf (b+1,j,k),triples.idxOf (b+1,j,l),triples.idxOf (b+1,k,l))

def admissible (t x : ℕ) : Bool :=
  let bit := fun i => (x >>> i) &&& 1
  (checksAt t).all fun (a,b,c) =>
    decide ((bit a ^^^ bit b) + (bit b ^^^ bit c) + (bit c ^^^ bit t) ≤ 1)

noncomputable def assignments : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [0] fun t prev =>
    prev.flatMap fun x => [x,x + (1 <<< t)].filter (admissible t)

def cyclicLists : List ℕ :=
  (List.range 6).flatMap fun t =>
    let w := triples.zipIdx.foldl (fun x v =>
      let (i,j,k) := v.1
      let b := (decide (i ≤ t)).toNat + (decide (j ≤ t)).toNat + (decide (k ≤ t)).toNat
      x + ((b % 2) <<< v.2)) 0
    [w,2^20 - 1 - w]

/-- The bit at position w records the full seven-sign word w. -/
def fullCube : ℕ := 2^128-1

def negativeAt (i : ℕ) : ℕ := (fullCube / ((1 <<< (1 <<< i))+1)) <<< (1 <<< i)

/-- Supports are indexed by the two omitted labels i < j. The basis
complement at k is the sorted triple formed by those labels and k.
Triples through zero have positive sign, encoded by index 20. -/
def supports : List (List (ℕ × ℕ × ℕ)) :=
  (List.range 7).flatMap fun i =>
    ((List.range 7).filter (i < ·)).map fun j =>
      let S := (List.range 7).filter fun k => k != i && k != j
      S.zipIdx.map fun (k,p) =>
        let b := if k < i then (k,i,j) else if k < j then (i,k,j) else (i,j,k)
        (k,p%2,triples.idxOf b)

def allowed (x : ℕ) (S : List (ℕ × ℕ × ℕ)) : ℕ :=
  let pair := S.foldl (fun v a =>
    let (k,p,t) := a
    let m := if ((x >>> t) &&& 1) = p then fullCube - negativeAt k else negativeAt k
    (v.1 &&& m, v.2 &&& (fullCube - m))) (fullCube,fullCube)
  fullCube - (pair.1 ||| pair.2)

def completeMask (x : ℕ) : ℕ :=
  let T := supports.foldl (fun y s => y &&& allowed x s) fullCube
  (List.range 7).foldl (fun y i =>
    let m := negativeAt i
    y &&& (((T &&& m) >>> (1 <<< i)) ||| ((T &&& (fullCube-m)) <<< (1 <<< i)))) T

/-- Count set bits up to the given limit. In `sevenCount` the limit is 128, the number
of vertices of the full cube. -/
noncomputable def countBits : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) fun _ prev x =>
    if x = 0 then 0 else 1 + prev (x &&& (x-1))

noncomputable def sevenCount (x : ℕ) : ℕ := countBits 128 (completeMask x) / 2

set_option maxHeartbeats 16000000 in
theorem seven_histogram :
    (assignments 20).length = 908 ∧
    ((assignments 20).map sevenCount).count 4 = 532 ∧
    ((assignments 20).map sevenCount).count 5 = 364 ∧
    ((assignments 20).map sevenCount).count 7 = 12 ∧
    (assignments 20).all (fun x =>
      if cyclicLists.contains x then sevenCount x == 7 else decide (sevenCount x ≤ 5)) = true ∧
    cyclicLists.all (assignments 20).contains = true := by decide +kernel

theorem seven_bound (x : ℕ) (hx : x ∈ assignments 20) (hn : x ∉ cyclicLists) :
    sevenCount x ≤ 5 := by
  have h := List.all_eq_true.mp seven_histogram.2.2.2.2.1 x hx
  simpa [hn] using h

end RoudneffConjectureDim
