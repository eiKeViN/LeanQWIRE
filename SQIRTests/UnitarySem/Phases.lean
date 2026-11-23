/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Frontend
public import SQIR.UnitarySem.Basic

/-! # Exact-phase, true-adjoint and raw-parameter regressions -/

@[expose] public section
namespace SQIRTests.Phases
open SQIR

example : (RawGate.phase (-(7 / 4)) 0).check 1 =
    some (Gate.phase (-(7 / 4)) (0 : Fin 1)) := by norm_num [RawGate.check]

example : (RawGate.phase (7 / 4) 1).check 1 = none := by decide

/-- Inversion reverses order and negates each non-involutory gate's parameter. -/
theorem named_dagger :
    Circuit.dagger ([Gate.T 0, Gate.S 0] : Circuit 1) = [Gate.Sdg 0, Gate.Tdg 0] := by
  norm_num [Circuit.dagger, Gate.dagger, Gate.S, Gate.T, Gate.Sdg, Gate.Tdg]

/-- The standard S gate has imaginary amplitude on one and no scalar on zero. -/
theorem S_one_amplitude :
    (Circuit.matrix ([Gate.S 0] : Circuit 1)).val (fun _ => true) (fun _ => true) =
      Complex.I := by
  simp [Circuit.matrix, Gate.matrix_S, Matrix.unitaryAt_apply, qubitUnitary, Qubit.S,
    finTwoEquiv]

theorem S_zero_amplitude :
    (Circuit.matrix ([Gate.S 0] : Circuit 1)).val (fun _ => false) (fun _ => false) = 1 := by
  simp [Circuit.matrix, Gate.matrix_S, Matrix.unitaryAt_apply, qubitUnitary, Qubit.S,
    finTwoEquiv]

/-- Two equal T gates form S rather than cancelling. -/
theorem T_twice_is_S :
    Circuit.matrix ([Gate.T 0, Gate.T 0] : Circuit 1) =
      Circuit.matrix ([Gate.S 0] : Circuit 1) := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  exact Gate.matrix_T_sq 0

theorem T_twice_not_identity : Circuit.matrix ([Gate.T 0, Gate.T 0] : Circuit 1) ≠ 1 := by
  intro h
  rw [T_twice_is_S] at h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 1) ℂ =>
    U.val (fun _ => true) (fun _ => true)) h
  rw [S_one_amplitude] at he
  norm_num [Complex.ext_iff] at he

private theorem conj_single_apply {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℂ) (a b i j : A) (z : ℂ) :
    MatrixMap.conj U (Matrix.single a b z) i j = U i a * z * star (U j b) := by
  simp [MatrixMap.conj, Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, ite_and]

/-- The relative imaginary phase appears on a coherent matrix unit. -/
theorem S_coherence :
    Circuit.channel ([Gate.S 0] : Circuit 1)
      (Matrix.single (fun _ => false) (fun _ => true) 1)
      (fun _ => false) (fun _ => true) = -Complex.I := by
  unfold Circuit.channel
  rw [conj_single_apply]
  have h0 : (Gate.S (0 : Fin 1)).matrix.val (fun _ => false) (fun _ => false) = 1 := by
    simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using S_zero_amplitude
  have h1 : (Gate.S (0 : Fin 1)).matrix.val (fun _ => true) (fun _ => true) = Complex.I := by
    simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using S_one_amplitude
  simp [h0, h1]

/-- Pushing X through S produces a global scalar, visible even on the zero basis amplitude. -/
theorem x_S_x_zero_amplitude :
    (Circuit.matrix ([.x 0, Gate.S 0, .x 0] : Circuit 1)).val
      (fun _ => false) (fun _ => false) = Complex.I := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Gate.S, Gate.matrix,
    Qubit.phaseQ_half_eq_S, ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  simp [Matrix.unitaryAt_apply, qubitUnitary, Qubit.X, Qubit.S, finTwoEquiv]

/-- A channel-only equivalence must not be promoted to exact circuit equality. -/
theorem x_S_x_not_Sdg :
    Circuit.matrix ([.x 0, Gate.S 0, .x 0] : Circuit 1) ≠
      Circuit.matrix ([Gate.Sdg 0] : Circuit 1) := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 1) ℂ =>
    U.val (fun _ => false) (fun _ => false)) h
  rw [x_S_x_zero_amplitude] at he
  have hr : (Circuit.matrix ([Gate.Sdg 0] : Circuit 1)).val
      (fun _ => false) (fun _ => false) = 1 := by
    simp [Circuit.matrix, Gate.matrix, Matrix.unitaryAt_apply, qubitUnitary,
      finTwoEquiv]
  rw [hr] at he
  norm_num [Complex.ext_iff] at he

/-- Negative and out-of-range rational angles retain their full exact phase after normalization. -/
theorem normalize_negative : Qubit.normalizePhase (-(1 / 4)) = (7 / 4 : ℚ) := by norm_num [Qubit.normalizePhase]

theorem normalize_large : Qubit.normalizePhase (25 / 4) = (1 / 4 : ℚ) := by norm_num [Qubit.normalizePhase]

end SQIRTests.Phases
