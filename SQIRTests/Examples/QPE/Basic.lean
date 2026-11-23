/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.QPE.Basic

/-! # Exact phase, target preservation, zero-width and replacement-power regressions -/

namespace SQIRTests.QPE
open SQIR SQIR.Examples.QPE

/-- A zero eigenphase is recovered without imposing a normalization assumption on the target. -/
example (ψ : Register 1 → ℂ) :
    (circuit 3 (UnitaryProgram.skip 1)).lower.matrix.val.mulVec
      (joint (Pi.single (fun _ => false) 1) ψ) =
      joint (Pi.single (fun _ => false) 1) ψ := by
  apply native_correct_exact
  simp [UnitaryProgram.matrix, SQIR.Examples.QFT.value]

/-- No estimator qubits is a valid empty computation, even for an arbitrary target circuit. -/
example (ψ : Register 2 → ℂ) :
    (variableCircuit (fun q : Fin 0 => q.elim0)).matrix.val.mulVec
      (joint (Pi.single (fun _ => false) 1) ψ) =
      joint (Pi.single (fun _ => false) 1) ψ := by
  apply variable_correct_exact
  intro q
  exact q.elim0

noncomputable def quarterPhase : UnitaryProgram 1 := .U1 0 (Real.pi / 2)
def targetOne : Register 1 → ℂ := Pi.single (fun _ => true) 1

theorem quarterPhase_eigen :
    quarterPhase.matrix.val.mulVec targetOne =
      SQIR.Examples.QFT.turn (1/4) • targetOne := by
  funext a
  simp only [quarterPhase, UnitaryProgram.U1, UnitaryProgram.matrix, Qubit.U3_phase,
    targetOne, Matrix.mulVec_single_one, Matrix.col_apply, Register.unitaryAt_zero,
    Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Register.splitSucc,
    Equiv.coe_fn_mk, Matrix.UnitaryGroup.one_val, Matrix.one_apply]
  have he : (fun q : Fin 0 => a q.succ) = (fun _ : Fin 0 => true) := Subsingleton.elim _ _
  have ha : a = (fun _ => true) ↔ a 0 = true := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext q; have hq : q = 0 := Subsingleton.elim _ _; subst q; exact h
  simp only [he, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ha]
  cases h : a 0 <;> simp [qubitUnitary, Qubit.phase, finTwoEquiv, SQIR.Examples.QFT.turn]
  convert Complex.exp_pi_div_two_mul_I.symm using 1; congr 1; ring

/-- The actual controlled powers return the nonzero three-bit phase 010 and retain |1⟩. -/
theorem quarterPhase_correct :
    (circuit 3 quarterPhase).lower.matrix.val.mulVec
      (joint (Pi.single (fun _ => false) 1) targetOne) =
      joint (Pi.single (![false,true,false] : Register 3) 1) targetOne := by
  apply native_correct_exact
  convert quarterPhase_eigen using 1; norm_num [SQIR.Examples.QFT.value]

end SQIRTests.QPE
