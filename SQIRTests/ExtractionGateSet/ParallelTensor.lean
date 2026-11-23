/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.ExtractionGateSet.ParallelTensor

/-! # Tensor semantics regressions for actual extracted npar programs -/

namespace SQIRTests.ExtractionParallelTensor
open SQIR SQIR.Extraction

example (n : Nat) : (Checked.npar n .x).matrix =
    Register.tensorRepeat (qubitUnitary Qubit.X) n := by
  simpa [Gate.oneQubit, Qubit.U3_X] using Checked.npar_matrix_tensor n .x

example (n : Nat) : (Checked.npar n .h).matrix =
    Register.tensorRepeat (qubitUnitary Qubit.H) n := Checked.npar_hadamard n

example (n : Nat) (a : ℝ) : (Checked.npar n (.u1 a)).matrix =
    Register.tensorRepeat (qubitUnitary (Qubit.phase a)) n := by
  simpa [Gate.oneQubit] using Checked.npar_matrix_tensor n (.u1 a)

example (n : Nat) (phi lam : ℝ) : (Checked.npar n (.u2 phi lam)).matrix =
    Register.tensorRepeat (qubitUnitary (Qubit.U3 (Real.pi / 2) phi lam)) n :=
  Checked.npar_matrix_tensor n (.u2 phi lam)

example (n : Nat) (theta phi lam : ℝ) :
    (Checked.npar n (.u3 theta phi lam)).matrix =
      Register.tensorRepeat (qubitUnitary (Qubit.U3 theta phi lam)) n :=
  Checked.npar_matrix_tensor n (.u3 theta phi lam)

-- Width zero remains the identity on the unique empty assignment.
example (g : Extraction.Gate 1) : (Checked.npar 0 g).matrix = 1 :=
  Checked.npar_matrix_tensor 0 g

-- A literal three-qubit U3 generator has all eight amplitudes prescribed by
-- tensoring the same physical one-qubit operator; no basis-state restriction.
example (theta phi lam : ℝ) (x y : Register 3) :
    (Checked.npar 3 (.u3 theta phi lam)).matrix.val x y =
      (qubitUnitary (Qubit.U3 theta phi lam)).val (x 0) (y 0) *
      ((qubitUnitary (Qubit.U3 theta phi lam)).val (x 1) (y 1) *
       (qubitUnitary (Qubit.U3 theta phi lam)).val (x 2) (y 2)) := by
  rw [Checked.npar_matrix_apply]
  simp [Fin.prod_univ_succ, Gate.oneQubit]

-- Two X gates occupy different coordinates; they are not a sequential X² on one wire.
example : (Checked.npar 2 .x).matrix.val (fun _ => true) (fun _ => false) = 1 := by
  rw [Checked.npar_matrix_apply]
  simp [Gate.oneQubit, Qubit.U3_X, qubitUnitary, Qubit.X,
    finTwoEquiv]

example : (Checked.npar 2 .x).matrix.val (fun _ => false) (fun _ => false) = 0 := by
  rw [Checked.npar_matrix_apply]
  simp [Gate.oneQubit, Qubit.U3_X, qubitUnitary, Qubit.X,
    finTwoEquiv]

-- The tensor bridge retains complex scalar phases, including their product.
example : (Checked.npar 2 (.u1 (Real.pi / 2))).matrix.val
    (fun _ => true) (fun _ => true) = -1 := by
  rw [Checked.npar_matrix_apply]
  simp [Gate.oneQubit, Qubit.U3_phase, qubitUnitary, Qubit.phase, finTwoEquiv,
    Complex.ofReal_div, Complex.exp_pi_div_two_mul_I]

end SQIRTests.ExtractionParallelTensor
