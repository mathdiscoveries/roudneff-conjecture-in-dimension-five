/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoudneffConjectureDim.Certificate01
public import RoudneffConjectureDim.Certificate02
public import RoudneffConjectureDim.Certificate03
public import RoudneffConjectureDim.Certificate04
public import RoudneffConjectureDim.Certificate05
public import RoudneffConjectureDim.Certificate06
public import RoudneffConjectureDim.Certificate07
public import RoudneffConjectureDim.Certificate08
public import RoudneffConjectureDim.Certificate09
public import RoudneffConjectureDim.Certificate10
public import RoudneffConjectureDim.Certificate11
public import RoudneffConjectureDim.Certificate12
public import RoudneffConjectureDim.Certificate13
public import RoudneffConjectureDim.Certificate14
public import RoudneffConjectureDim.Certificate15
public import RoudneffConjectureDim.Certificate16
public import RoudneffConjectureDim.Certificate17
public import RoudneffConjectureDim.Certificate18
public import RoudneffConjectureDim.Certificate19
public import RoudneffConjectureDim.Certificate20

/-! # The completed searches

Every listed table has a certificate for its extensions. -/

@[expose] public section
namespace RoudneffConjectureDim

theorem run_three : ∃ s, conOk 2 4 0 1000 (0 :: three) 0 0 s = true := run3_1 0 (by simp)

theorem run_four : ∀ V ∈ three, ∃ s, conOk 3 5 0 1000 (0 :: four) (Nat.pow 2 15) V s = true := by
  intro V hV
  exact run4_1 V hV

theorem run_five : ∀ V ∈ four, ∃ s, conOk 4 6 0 1000 (0 :: five) (Nat.pow 2 31) V s = true := by
  intro V hV
  have e := List.forall_mem_append.mpr ⟨run5_1, run5_2⟩
  exact e V hV

theorem run_six : ∀ V ∈ five, ∃ s, conOk 5 7 98 28 (0 :: six) (Nat.pow 2 63) V s = true := by
  intro V hV
  have e := List.forall_mem_append.mpr ⟨run6_1, List.forall_mem_append.mpr ⟨run6_2,
    List.forall_mem_append.mpr ⟨run6_3, List.forall_mem_append.mpr ⟨run6_4,
    List.forall_mem_append.mpr ⟨run6_5, List.forall_mem_append.mpr ⟨run6_6,
    List.forall_mem_append.mpr ⟨run6_7, List.forall_mem_append.mpr ⟨run6_8,
    List.forall_mem_append.mpr ⟨run6_9, List.forall_mem_append.mpr ⟨run6_10,
    List.forall_mem_append.mpr ⟨run6_11, List.forall_mem_append.mpr ⟨run6_12,
    List.forall_mem_append.mpr ⟨run6_13, run6_14⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact e V hV

theorem run_last : ∀ V ∈ six, ∃ s, delOk 6 8 132 34 (Nat.pow 2 543) V s = true := by
  intro V hV
  have e := List.forall_mem_append.mpr ⟨run7_1, List.forall_mem_append.mpr ⟨run7_2, run7_3⟩⟩
  exact e V hV

end RoudneffConjectureDim
