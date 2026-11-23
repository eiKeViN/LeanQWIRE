/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.Basic

/-! # Independent amplitude and basis-action checks for optimized source decompositions -/

@[expose] public section
namespace SQIRTests.GateDecompositions
open SQIR SQIR.Decompositions

/-- Controlled H preserves its negative normalized entry on the true-control branch. -/
theorem controlled_h_negative :
    (CH (0 : Fin 3) 2 (by decide)).matrix.val (fun _ => true) (fun _ => true) =
      -(Real.sqrt (1 / 2) : ℂ) := by
  rw [CH_matrix, Register.unitaryPair_controlled_apply]
  simp [Matrix.unitaryAt_apply, qubitUnitary, Qubit.H, finTwoEquiv]

/-- The false-control branch of optimized CH is exactly identity, not a Hadamard. -/
theorem controlled_h_false :
    (CH (0 : Fin 3) 2 (by decide)).matrix.val (fun _ => false) (fun _ => false) = 1 := by
  rw [CH_matrix, Register.unitaryPair_controlled_apply]
  simp

/-- Optimized controlled phase retains the full source phase at arbitrary real angles. -/
theorem controlled_phase_real (r : ℝ) :
    (CU1 r (0 : Fin 3) 2 (by decide)).matrix.val (fun _ => true) (fun _ => true) =
      Complex.exp ((r : ℂ) * Complex.I) := by
  rw [CU1_diagonal]
  simp [phaseFactor]

/-- A false control contributes no global phase even when the target basis value is true. -/
theorem controlled_phase_false (r : ℝ) :
    (CU1 r (0 : Fin 3) 2 (by decide)).matrix.val
      (fun q => q != 0) (fun q => q != 0) = 1 := by
  rw [CU1_diagonal]
  simp

/-- The three-bit phase polynomial yields controlled-controlled Z at angle π. -/
theorem ccu1_pi_negative :
    (CCU1 Real.pi (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)).matrix.val
      (fun _ => true) (fun _ => true) = -1 := by
  rw [CCU1_diagonal]
  simp [phaseFactor]

/-- CSWAP exchanges nonadjacent targets while retaining a spectator and true control. -/
theorem cswap_nonadjacent_true :
    (CSWAP (0 : Fin 4) 1 3 (by decide) (by decide) (by decide)).matrix.val
      ![true, true, false, false] ![true, false, false, true] = 1 := by
  rw [CSWAP_matrix, Matrix.unitaryPerm_apply]
  split_ifs
  · rfl
  · rename_i h
    exfalso
    apply h
    decide

/-- A false CSWAP control leaves unequal target bits in place. -/
theorem cswap_false :
    (CSWAP (0 : Fin 4) 1 3 (by decide) (by decide) (by decide)).matrix.val
      ![false, false, true, true] ![false, false, true, true] = 1 := by
  rw [CSWAP_matrix, Matrix.unitaryPerm_apply]
  split_ifs
  · rfl
  · rename_i h
    exfalso
    apply h
    decide

/-- The optimized CCZ retains the source's thirteen native instructions. -/
theorem ccz_thirteen :
    (CCZ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).length = 13 :=
  CCZ_length _ _ _ _ _ _

/-- Freshness tracks all control and target operands independently of angle values. -/
theorem ccu1_fresh_spectator (r : ℝ) :
    (CCU1 r (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)).Fresh 1 := by
  rw [CCU1_fresh]
  decide

end SQIRTests.GateDecompositions
