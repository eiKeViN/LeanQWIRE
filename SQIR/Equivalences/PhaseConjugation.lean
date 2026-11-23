/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.PhaseEquivalence
public import ForPhyslib.QuantumInfo.States.Pure.Rotations

/-! # Scalar-correct conjugation of rational phases by Pauli X
-/

@[expose] public section
namespace SQIR
/-- Conjugating a phase by X negates its parameter and retains its full scalar phase. -/
theorem Circuit.x_phase_x_matrix {n : Nat} (a : ℚ) (q : Fin n) :
    (matrix [.x q, .phase a q, .x q]).val =
      phaseScalar a • (matrix [.phase (-a) q]).val := by
  have hsmall : (Qubit.X * Qubit.phaseQ a * Qubit.X).val =
      phaseScalar a • (Qubit.phaseQ (-a)).val := by
    have h := congrArg Subtype.val (Qubit.X_phase_X ((a : ℝ) * Real.pi))
    simpa only [Qubit.phaseQ, Rat.cast_neg, neg_mul, Matrix.UnitaryGroup.mul_val,
      Qubit.globalPhase_val, Matrix.smul_mul, Matrix.one_mul, phaseScalar] using h
  have hb : (qubitUnitary (Qubit.X * Qubit.phaseQ a * Qubit.X)).val =
      phaseScalar a • (qubitUnitary (Qubit.phaseQ (-a))).val := by
    ext i j
    simpa only [qubitUnitary, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M => M (finTwoEquiv.symm i) (finTwoEquiv.symm j)) hsmall
  simp only [matrix_cons, matrix_nil, one_mul, Gate.matrix,
    ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  ext r s
  simp only [Matrix.unitaryAt_apply, hb, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The scalar-correct exact equation yields the source's phase-insensitive equivalence. -/
theorem Circuit.x_phase_x_phaseEquivalent {n : Nat} (a : ℚ) (q : Fin n) :
    PhaseEquivalent [.x q, .phase a q, .x q] [.phase (-a) q] :=
  ⟨phaseScalar a, phaseScalar_unit a, x_phase_x_matrix a q⟩

end SQIR
