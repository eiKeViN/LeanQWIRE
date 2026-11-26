/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic

/-! # Pauli operators on the existing SQIR register

The four local symbols reuse Physlib's exact Pauli matrices. Their placement uses the same
tensor-with-identity embedding as SQIR gates, so untouched coordinates remain spectators.
Products retain their complex scalar phases; in particular `Y = i X Z`.
-/

@[expose] public section

namespace HeisenbergLogic

/-- An exact operator on the Boolean-labelled computational basis of an SQIR register. -/
abbrev Operator (n : Nat) := Matrix (SQIR.Register n) (SQIR.Register n) ℂ

/-- Local Pauli symbols, with the identity included explicitly. -/
inductive Pauli where
  | i | x | y | z
  deriving DecidableEq, Repr

namespace Pauli

/-- Physlib's Pauli matrices transported to SQIR's Boolean basis labels. -/
def unitary : Pauli → Matrix.unitaryGroup Bool ℂ
  | .i => SQIR.qubitUnitary 1
  | .x => SQIR.qubitUnitary Qubit.X
  | .y => SQIR.qubitUnitary Qubit.Y
  | .z => SQIR.qubitUnitary Qubit.Z

@[simp] theorem unitary_i : unitary .i = 1 := SQIR.qubitUnitary_one

/-- Every Pauli symbol is an involution, including the identity. -/
@[simp] theorem unitary_sq (p : Pauli) : unitary p * unitary p = 1 := by
  cases p <;> simp [unitary, ← SQIR.qubitUnitary_mul]

@[simp] theorem unitary_inv (p : Pauli) : (unitary p)⁻¹ = unitary p :=
  inv_eq_of_mul_eq_one_left (unitary_sq p)

/-- Place a Pauli at one actual register coordinate, tensoring with spectator identities. -/
def «at» {n : Nat} (q : Fin n) (p : Pauli) : Matrix.unitaryGroup (SQIR.Register n) ℂ :=
  Matrix.unitaryAt q (unitary p)

@[simp] theorem at_i {n : Nat} (q : Fin n) : «at» q .i = 1 := by
  simp [«at»]

/-- The local X interpretation is exactly SQIR's named X gate. -/
theorem at_x {n : Nat} (q : Fin n) : «at» q .x = (SQIR.Gate.x q).matrix := rfl

/-- The local Z interpretation is exactly SQIR's named Z gate. -/
theorem at_z {n : Nat} (q : Fin n) : «at» q .z = (SQIR.Gate.z q).matrix := rfl

@[simp] theorem at_sq {n : Nat} (q : Fin n) (p : Pauli) : «at» q p * «at» q p = 1 := by
  simp only [«at», ← Matrix.unitaryAt_mul, unitary_sq, Matrix.unitaryAt_one]

@[simp] theorem at_inv {n : Nat} (q : Fin n) (p : Pauli) : («at» q p)⁻¹ = «at» q p :=
  inv_eq_of_mul_eq_one_left (at_sq q p)

/-- Different tensor coordinates commute, without an assumption on the input state. -/
theorem at_commute {n : Nat} {q r : Fin n} (h : q ≠ r) (p s : Pauli) :
    Commute («at» q p) («at» r s) := Matrix.unitaryAt_commute h _ _

/-- The exact scalar relating Y to the ordered product XZ is retained. -/
theorem at_y_val {n : Nat} (q : Fin n) :
    («at» q .y).val = Complex.I • ((«at» q .x).val * («at» q .z).val) := by
  have hY : Qubit.Y.val = Complex.I • (Qubit.X.val * Qubit.Z.val) := by
    matrix_expand [Qubit.X, Qubit.Y, Qubit.Z]
  have hmul : («at» q .x).val * («at» q .z).val =
      (Matrix.unitaryAt q (SQIR.qubitUnitary (Qubit.X * Qubit.Z))).val := by
    rw [SQIR.qubitUnitary_mul, Matrix.unitaryAt_mul]
    rfl
  rw [hmul]
  ext a b
  simp only [«at», unitary, Matrix.unitaryAt_apply, Matrix.smul_apply, smul_eq_mul,
    SQIR.qubitUnitary, Matrix.submatrix_apply]
  rw [hY]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.UnitaryGroup.mul_val]
  ring

/-- Multiplying X by Z gives `-i Y`, rather than Y or merely a phase-equivalent matrix. -/
theorem at_x_mul_z_val {n : Nat} (q : Fin n) :
    («at» q .x).val * («at» q .z).val = -Complex.I • («at» q .y).val := by
  rw [at_y_val, smul_smul]
  simp

/-- The two noncommuting local generators retain their anticommutation sign. -/
theorem at_z_mul_x_val {n : Nat} (q : Fin n) :
    («at» q .z).val * («at» q .x).val = -((«at» q .x).val * («at» q .z).val) := by
  have hZX : (Qubit.Z * Qubit.X).val = -(Qubit.X * Qubit.Z).val := by
    simpa using congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ => U.val)
      Qubit.Z_X_anticomm
  have hm (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
      (Matrix.unitaryAt q (SQIR.qubitUnitary U)).val *
        (Matrix.unitaryAt q (SQIR.qubitUnitary V)).val =
      (Matrix.unitaryAt q (SQIR.qubitUnitary (U * V))).val := by
    rw [SQIR.qubitUnitary_mul, Matrix.unitaryAt_mul]
    rfl
  change (Matrix.unitaryAt q (SQIR.qubitUnitary Qubit.Z)).val *
      (Matrix.unitaryAt q (SQIR.qubitUnitary Qubit.X)).val =
    -((Matrix.unitaryAt q (SQIR.qubitUnitary Qubit.X)).val *
      (Matrix.unitaryAt q (SQIR.qubitUnitary Qubit.Z)).val)
  rw [hm, hm]
  ext a b
  simp only [Matrix.unitaryAt_apply, SQIR.qubitUnitary, Matrix.submatrix_apply,
    Matrix.neg_apply]
  rw [hZX]
  simp only [Matrix.neg_apply, Matrix.UnitaryGroup.mul_val]
  split_ifs <;> simp

/-- Local Z is diagonal in the full register's computational basis. -/
theorem at_z_val {n : Nat} (q : Fin n) :
    («at» q .z).val = Matrix.diagonal (fun a : SQIR.Register n => if a q then -1 else 1) := by
  have hdiag : (unitary .z).val = Matrix.diagonal (fun b : Bool => if b then -1 else 1) := by
    ext a b
    cases a <;> cases b <;> rfl
  exact Matrix.unitaryAt_diagonal q (unitary .z) _ hdiag

end Pauli
end HeisenbergLogic
