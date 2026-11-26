/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Pauli.Basic
public import SQIR.Equivalences.GateIdentities

/-! # Exact Heisenberg transport of indexed Pauli generators

Each identity is a forward intertwiner `U * A = B * U` for the existing SQIR gate matrix.
All register coordinates, spectators and complex amplitudes are retained. In particular,
the T rules have linear-combination outputs rather than claiming closure of Pauli strings.
-/

@[expose] public section

namespace HeisenbergLogic.Conjugation

open SQIR

private theorem lift_combination {n : Nat} (q : Fin n)
    (U V W : Matrix.unitaryGroup Qubit ℂ) (a b : ℂ)
    (h : U.val = a • V.val + b • W.val) :
    (Matrix.unitaryAt q (qubitUnitary U)).val =
      a • (Matrix.unitaryAt q (qubitUnitary V)).val +
        b • (Matrix.unitaryAt q (qubitUnitary W)).val := by
  ext x y
  have he := congrArg (fun M : Matrix Qubit Qubit ℂ =>
    M (finTwoEquiv.symm (x q)) (finTwoEquiv.symm (y q))) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  simp only [Matrix.unitaryAt_apply, qubitUnitary, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he]
  ring

private theorem lift_rule {n : Nat} (q : Fin n)
    (U P A B : Matrix.unitaryGroup Qubit ℂ) (a b : ℂ)
    (h : (U * P).val = a • (A * U).val + b • (B * U).val) :
    (Matrix.unitaryAt q (qubitUnitary U)).val *
        (Matrix.unitaryAt q (qubitUnitary P)).val =
      (a • (Matrix.unitaryAt q (qubitUnitary A)).val +
        b • (Matrix.unitaryAt q (qubitUnitary B)).val) *
          (Matrix.unitaryAt q (qubitUnitary U)).val := by
  have hl := lift_combination q (U * P) (A * U) (B * U) a b h
  simpa only [qubitUnitary_mul, Matrix.unitaryAt_mul, Matrix.UnitaryGroup.mul_val,
    Matrix.add_mul, Matrix.smul_mul] using hl

/-- Hadamard exchanges the X and Z generators. -/
theorem h_x {n : Nat} (q : Fin n) :
    (Gate.h q).matrix.val * (Pauli.at q .x).val =
      (Pauli.at q .z).val * (Gate.h q).matrix.val := by
  change ((Matrix.unitaryAt q (qubitUnitary Qubit.H)) *
    (Matrix.unitaryAt q (qubitUnitary Qubit.X))).val =
    ((Matrix.unitaryAt q (qubitUnitary Qubit.Z)) *
      (Matrix.unitaryAt q (qubitUnitary Qubit.H))).val
  rw [← Matrix.unitaryAt_mul, ← Matrix.unitaryAt_mul,
    ← qubitUnitary_mul, ← qubitUnitary_mul, Qubit.H_mul_X_eq_Z_mul_H]

/-- Hadamard exchanges the Z and X generators. -/
theorem h_z {n : Nat} (q : Fin n) :
    (Gate.h q).matrix.val * (Pauli.at q .z).val =
      (Pauli.at q .x).val * (Gate.h q).matrix.val := by
  change ((Matrix.unitaryAt q (qubitUnitary Qubit.H)) *
    (Matrix.unitaryAt q (qubitUnitary Qubit.Z))).val =
    ((Matrix.unitaryAt q (qubitUnitary Qubit.X)) *
      (Matrix.unitaryAt q (qubitUnitary Qubit.H))).val
  rw [← Matrix.unitaryAt_mul, ← Matrix.unitaryAt_mul,
    ← qubitUnitary_mul, ← qubitUnitary_mul, Qubit.H_mul_Z_eq_X_mul_H]

/-- The Y generator changes sign under Hadamard. -/
theorem h_y {n : Nat} (q : Fin n) :
    (Gate.h q).matrix.val * (Pauli.at q .y).val =
      (-(Pauli.at q .y).val) * (Gate.h q).matrix.val := by
  have hs : (Qubit.H * Qubit.Y).val =
      (-1 : ℂ) • (Qubit.Y * Qubit.H).val + (0 : ℂ) • (Qubit.Y * Qubit.H).val := by
    matrix_expand [Qubit.H, Qubit.Y]
  simpa only [Pauli.at, Pauli.unitary, Gate.matrix, zero_smul, add_zero, neg_one_smul] using
    lift_rule q Qubit.H Qubit.Y Qubit.Y Qubit.Y (-1) 0 hs

/-- The S gate takes X to Y with its exact sign. -/
theorem s_x {n : Nat} (q : Fin n) :
    (Gate.S q).matrix.val * (Pauli.at q .x).val =
      (Pauli.at q .y).val * (Gate.S q).matrix.val := by
  simp only [Gate.matrix_S]
  have hs : (Qubit.S * Qubit.X).val =
      (1 : ℂ) • (Qubit.Y * Qubit.S).val + (0 : ℂ) • (Qubit.Y * Qubit.S).val := by
    matrix_expand [Qubit.S, Qubit.X, Qubit.Y]
  simpa only [Pauli.at, Pauli.unitary, zero_smul, one_smul, add_zero] using
    lift_rule q Qubit.S Qubit.X Qubit.Y Qubit.Y 1 0 hs

/-- The S gate takes Y to minus X. -/
theorem s_y {n : Nat} (q : Fin n) :
    (Gate.S q).matrix.val * (Pauli.at q .y).val =
      (-(Pauli.at q .x).val) * (Gate.S q).matrix.val := by
  simp only [Gate.matrix_S]
  have hs : (Qubit.S * Qubit.Y).val =
      (-1 : ℂ) • (Qubit.X * Qubit.S).val + (0 : ℂ) • (Qubit.X * Qubit.S).val := by
    matrix_expand [Qubit.S, Qubit.X, Qubit.Y]
  simpa only [Pauli.at, Pauli.unitary, Gate.matrix, zero_smul, add_zero, neg_one_smul] using
    lift_rule q Qubit.S Qubit.Y Qubit.X Qubit.X (-1) 0 hs

/-- S preserves Z. -/
theorem s_z {n : Nat} (q : Fin n) :
    (Gate.S q).matrix.val * (Pauli.at q .z).val =
      (Pauli.at q .z).val * (Gate.S q).matrix.val := by
  simp only [Gate.matrix_S]
  change ((Matrix.unitaryAt q (qubitUnitary Qubit.S)) *
    (Matrix.unitaryAt q (qubitUnitary Qubit.Z))).val =
    ((Matrix.unitaryAt q (qubitUnitary Qubit.Z)) *
      (Matrix.unitaryAt q (qubitUnitary Qubit.S))).val
  rw [← Matrix.unitaryAt_mul, ← Matrix.unitaryAt_mul,
    ← qubitUnitary_mul, ← qubitUnitary_mul, Qubit.S_Z_comm]

/-- T takes X to the non-Pauli observable `(X + Y) / √2`. -/
theorem t_x {n : Nat} (q : Fin n) :
    (Gate.T q).matrix.val * (Pauli.at q .x).val =
      ((1 / (Real.sqrt 2 : ℂ)) •
        ((Pauli.at q .x).val + (Pauli.at q .y).val)) * (Gate.T q).matrix.val := by
  simp only [Gate.matrix_T]
  have hs : (Qubit.T * Qubit.X).val =
      (1 / (Real.sqrt 2 : ℂ)) • (Qubit.X * Qubit.T).val +
        (1 / (Real.sqrt 2 : ℂ)) • (Qubit.Y * Qubit.T).val := by
    matrix_expand [Qubit.T, Qubit.X, Qubit.Y]
  simpa only [Pauli.at, Pauli.unitary, smul_add] using lift_rule q Qubit.T Qubit.X Qubit.X Qubit.Y
    (1 / (Real.sqrt 2 : ℂ)) (1 / (Real.sqrt 2 : ℂ)) hs

/-- T takes Y to `(Y - X) / √2`; reversing conjugation reverses this sign. -/
theorem t_y {n : Nat} (q : Fin n) :
    (Gate.T q).matrix.val * (Pauli.at q .y).val =
      ((1 / (Real.sqrt 2 : ℂ)) •
        ((Pauli.at q .y).val - (Pauli.at q .x).val)) * (Gate.T q).matrix.val := by
  simp only [Gate.matrix_T]
  have hs : (Qubit.T * Qubit.Y).val =
      (1 / (Real.sqrt 2 : ℂ)) • (Qubit.Y * Qubit.T).val +
        (-(1 / (Real.sqrt 2 : ℂ))) • (Qubit.X * Qubit.T).val := by
    matrix_expand [Qubit.T, Qubit.X, Qubit.Y]
  simpa only [Pauli.at, Pauli.unitary, smul_sub, sub_eq_add_neg, neg_smul, smul_add, smul_neg] using
    lift_rule q Qubit.T Qubit.Y Qubit.Y Qubit.X
      (1 / (Real.sqrt 2 : ℂ)) (-(1 / (Real.sqrt 2 : ℂ))) hs

/-- T preserves Z. -/
theorem t_z {n : Nat} (q : Fin n) :
    (Gate.T q).matrix.val * (Pauli.at q .z).val =
      (Pauli.at q .z).val * (Gate.T q).matrix.val := by
  simp only [Gate.matrix_T]
  change ((Matrix.unitaryAt q (qubitUnitary Qubit.T)) *
    (Matrix.unitaryAt q (qubitUnitary Qubit.Z))).val =
    ((Matrix.unitaryAt q (qubitUnitary Qubit.Z)) *
      (Matrix.unitaryAt q (qubitUnitary Qubit.T))).val
  rw [← Matrix.unitaryAt_mul, ← Matrix.unitaryAt_mul,
    ← qubitUnitary_mul, ← qubitUnitary_mul, Qubit.T_Z_comm]

/-- A local gate does not affect a Pauli generator on another wire. -/
theorem local_commute {n : Nat} (q r : Fin n) (hqr : q ≠ r)
    (U : Matrix.unitaryGroup Bool ℂ) (p : Pauli) :
    (Matrix.unitaryAt q U).val * (Pauli.at r p).val =
      (Pauli.at r p).val * (Matrix.unitaryAt q U).val :=
  congrArg Subtype.val (Matrix.unitaryAt_commute hqr U p.unitary).eq

/-- CNOT propagates a control X to both control and target. -/
theorem cnot_x_control {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (Gate.cx c t hct).matrix.val * (Pauli.at c .x).val =
      ((Pauli.at c .x).val * (Pauli.at t .x).val) * (Gate.cx c t hct).matrix.val := by
  have hg : (Gate.cx c t hct).matrix * Pauli.at c .x =
      (Pauli.at t .x * Pauli.at c .x) * (Gate.cx c t hct).matrix := by
    simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Pauli.at_x,
      mul_assoc] using SQIR.CoreEquivalences.x_cnot_control c t hct
  rw [← (Pauli.at_commute hct .x .x).eq] at hg
  exact congrArg Subtype.val hg

/-- A target X commutes with CNOT. -/
theorem cnot_x_target {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (Gate.cx c t hct).matrix.val * (Pauli.at t .x).val =
      (Pauli.at t .x).val * (Gate.cx c t hct).matrix.val := by
  exact congrArg Subtype.val (Gate.x_target_commute c t hct).eq.symm

/-- A control Z commutes with CNOT. -/
theorem cnot_z_control {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (Gate.cx c t hct).matrix.val * (Pauli.at c .z).val =
      (Pauli.at c .z).val * (Gate.cx c t hct).matrix.val := by
  have h := congrArg Subtype.val (Gate.phase_control_commute 1 c t hct).eq.symm
  simpa only [Gate.matrix_phase_one, Matrix.UnitaryGroup.mul_val, Pauli.at_z] using h

/-- CNOT propagates a target Z to both control and target. -/
theorem cnot_z_target {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    (Gate.cx c t hct).matrix.val * (Pauli.at t .z).val =
      ((Pauli.at c .z).val * (Pauli.at t .z).val) * (Gate.cx c t hct).matrix.val := by
  simp only [Pauli.at_z_val, Matrix.diagonal_mul_diagonal]
  change (Matrix.unitaryPerm (Register.cnot c t hct)).val * _ =
    _ * (Matrix.unitaryPerm (Register.cnot c t hct)).val
  ext a b
  rw [Matrix.unitaryPerm_mul_apply, Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply, Matrix.unitaryPerm_apply]
  by_cases he : (Register.cnot c t hct).symm a = b
  · subst b
    cases hc : a c <;> cases ht : a t <;>
      simp [Register.cnot, hc, ht]
  · simp [he]

/-- Every Pauli on an untouched coordinate commutes with CNOT. -/
theorem cnot_spectator {n : Nat} (c t q : Fin n) (hct : c ≠ t)
    (hqc : q ≠ c) (hqt : q ≠ t) (p : Pauli) :
    (Gate.cx c t hct).matrix.val * (Pauli.at q p).val =
      (Pauli.at q p).val * (Gate.cx c t hct).matrix.val := by
  exact congrArg Subtype.val (Matrix.unitaryAt_permutation_commute q p.unitary
    (Register.cnot c t hct)
    (fun a => Register.cnot_other c t q hct hqt a)
    (fun a x => Register.cnot_update c t hct q hqc hqt a x)).eq.symm

end HeisenbergLogic.Conjugation
