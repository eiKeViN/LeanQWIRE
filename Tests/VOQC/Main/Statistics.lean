/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Statistics

/-! # All-constructor statistics and complete raw width checking -/

@[expose] public section
namespace VOQCTests.MainStatistics
open SQIR VOQC VOQC.Main

def one : Operands 3 1 := Extraction.Operands.singleton 0
def two : Operands 3 2 := ⟨[0,1],rfl,by decide,by decide⟩
def three : Operands 3 3 := ⟨[0,1,2],rfl,by decide,by decide⟩

def allKinds : Full.Circuit 3 :=
  [.app .id one,.app .x one,.app .y one,.app .z one,.app .h one,
    .app .s one,.app .t one,.app .sdg one,.app .tdg one,
    .app (.rx 17) one,.app (.ry (-1)) one,.app (.rz 0) one,
    .app (.rzq (-(9/2))) one,.app (.u1 2) one,.app (.u2 3 5) one,.app (.u3 7 11 13) one,
    .app .cx two,.app .cz two,.app .swap two,.app .ccx three,.app .ccz three]

theorem all_constructors_counted :
    count_I allKinds = 1 ∧ count_X allKinds = 1 ∧ count_Y allKinds = 1 ∧
    count_Z allKinds = 1 ∧ count_H allKinds = 1 ∧ count_S allKinds = 1 ∧
    count_T allKinds = 1 ∧ count_Sdg allKinds = 1 ∧ count_Tdg allKinds = 1 ∧
    count_Rx allKinds = 1 ∧ count_Ry allKinds = 1 ∧ count_Rz allKinds = 1 ∧
    count_Rzq allKinds = 1 ∧ count_U1 allKinds = 1 ∧ count_U2 allKinds = 1 ∧
    count_U3 allKinds = 1 ∧ count_CX allKinds = 1 ∧ count_CZ allKinds = 1 ∧
    count_SWAP allKinds = 1 ∧ count_CCX allKinds = 1 ∧ count_CCZ allKinds = 1 := by decide +kernel

theorem arity_counts :
    count_1q allKinds = 16 ∧ count_2q allKinds = 3 ∧ count_3q allKinds = 2 ∧
    count_total allKinds = 21 := by decide +kernel

theorem normalized_clifford : rzqClifford (-(9/2)) = true ∧
    rzqClifford (17/2) = true ∧ rzqClifford (-2) = true ∧
    rzqClifford (1/4) = false := by decide +kernel

theorem clifford_counts_only_named_Rzq : count_rzq_clifford allKinds = 1 := by decide +kernel

theorem raw_reject_arity : checkWellTyped 3 [.app Full.Gate.cx [0]] = false := by decide +kernel

theorem raw_reject_bound : checkWellTyped 3 [.app Full.Gate.id [3]] = false := by decide +kernel

theorem raw_reject_alias : checkWellTyped 3 [.app Full.Gate.ccx [0,1,0]] = false := by decide +kernel

theorem raw_accept_all : checkWellTyped 3 (eraseList allKinds) = true := by decide +kernel

theorem cast_same_width : cast allKinds 3 = some allKinds := cast_same allKinds

theorem cast_reject_smaller : (cast allKinds 2).isSome = false := by decide +kernel

theorem cast_larger_width : (cast allKinds 4).isSome = true := by decide +kernel

end VOQCTests.MainStatistics
