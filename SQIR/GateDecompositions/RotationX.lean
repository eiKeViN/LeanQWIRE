/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.RotationXSyntax

/-! # Exact semantics of source RTX and controlled RTX decompositions -/

@[expose] public section
namespace SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

/-- Coefficient of the unchanged computational basis row. -/
noncomputable def rtxA (r : ℝ) : ℂ := (1 + phaseFactor r) / 2
/-- Coefficient of the flipped row; the global phase is retained. -/
noncomputable def rtxB (r : ℝ) : ℂ := (1 - phaseFactor r) / 2

theorem RTX_matrix {n} (r : ℝ) (q : Fin n) :
    (RTX r q).matrix = Matrix.unitaryAt q (qubitUnitary (Qubit.H * Qubit.phase r * Qubit.H)) := by
  simp only [RTX, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil, one_mul,
    NativeGate.matrix, Qubit.U3_H, Qubit.U3_phase, ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]

theorem RTX_matrix_factor {n} (r : ℝ) (q : Fin n) :
    (RTX r q).matrix = (Gate.h q).matrix *
      Matrix.unitaryAt q (qubitUnitary (Qubit.phase r)) * (Gate.h q).matrix := by
  rw [RTX_matrix]
  simp only [qubitUnitary_mul, Matrix.unitaryAt_mul, Gate.matrix]

/-- The actual seven-gate controlled circuit is Hadamard-conjugated source CU1. -/
theorem CRTX_matrix {n} (r : ℝ) (c t : Fin n) (hct : c ≠ t) :
    (CRTX r c t hct).matrix =
      (Gate.h t).matrix * (CU1 r c t hct).matrix * (Gate.h t).matrix := by
  simp only [CRTX, NativeCircuit.matrix_append, NativeCircuit.matrix_cons,
    NativeCircuit.matrix_nil, one_mul, NativeGate.matrix, Qubit.U3_H, Gate.matrix]
  exact (mul_assoc _ _ _).symm

private noncomputable def halfRoot : ℂ := Real.sqrt (1 / 2)
private theorem halfRoot_sq : halfRoot ^ 2 = (1 / 2 : ℂ) := by
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (1 / 2 : ℝ) := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  unfold halfRoot
  rw [pow_two, ← Complex.ofReal_mul, hs]
  norm_num

private theorem h_mul_apply {n} (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((Gate.h q).matrix.val * M) x y =
      if x q then halfRoot * (M (Function.update x q false) y -
        M (Function.update x q true) y) else
        halfRoot * (M (Function.update x q false) y + M (Function.update x q true) y) := by
  rw [Gate.matrix, Matrix.unitaryAt_mul_apply]
  cases x q <;>
    simp [qubitUnitary, Qubit.H, finTwoEquiv, halfRoot, mul_add, mul_sub] <;> ring

private theorem phase_mul_apply {n} (r : ℝ) (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((Matrix.unitaryAt q (qubitUnitary (Qubit.phase r))).val * M) x y =
      (if x q then phaseFactor r else 1) * M x y := by
  rw [Matrix.unitaryAt_mul_apply]
  have hu := Function.update_eq_self q x
  cases hx : x q
  all_goals simp only [hx] at hu
  all_goals simp [qubitUnitary, Qubit.phase, finTwoEquiv, phaseFactor, hu]

/-- RTX acts on every matrix as the exact sum of unchanged and flipped rows. -/
theorem RTX_mul_apply {n} (r : ℝ) (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((RTX r q).matrix.val * M) x y =
      rtxA r * M x y + rtxB r * M (Function.update x q (!(x q))) y := by
  rw [RTX_matrix_factor]
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, h_mul_apply, phase_mul_apply,
    Function.update_self, Function.update_idem]
  cases hx : x q
  all_goals have hu := Function.update_eq_self q x
  all_goals simp only [hx] at hu
  all_goals simp [hu, rtxA, rtxB]
  all_goals ring_nf
  all_goals norm_num [halfRoot_sq]
  all_goals ring

/-- A controlled RTX leaves false controls untouched and applies the same two-row action on true. -/
theorem CRTX_mul_apply {n} (r : ℝ) (c t : Fin n) (hct : c ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((CRTX r c t hct).matrix.val * M) x y =
      if x c then rtxA r * M x y + rtxB r * M (Function.update x t (!(x t))) y else M x y := by
  rw [CRTX_matrix]
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, h_mul_apply, CU1_mul_apply,
    Function.update_of_ne hct, Function.update_self, Function.update_idem]
  cases hc : x c <;> cases ht : x t
  all_goals have hu := Function.update_eq_self t x
  all_goals simp only [ht] at hu
  all_goals simp [hu, rtxA, rtxB]
  all_goals ring_nf
  all_goals norm_num [halfRoot_sq]
  all_goals ring

/-- The phase-based X rotations form an exact additive one-parameter group. -/
theorem RTX_add {n} (r s : ℝ) (q : Fin n) :
    (RTX (r+s) q).matrix = (RTX r q).matrix * (RTX s q).matrix := by
  rw [RTX_matrix, RTX_matrix, RTX_matrix]
  simp only [← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  apply congrArg (Matrix.unitaryAt q)
  apply congrArg qubitUnitary
  rw [Qubit.phase_add]
  calc
    _ = Qubit.H * Qubit.phase r * (Qubit.H * Qubit.H) * Qubit.phase s * Qubit.H := by
      rw [Qubit.H_sq, mul_one]
      simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

@[simp] theorem RTX_zero {n} (q : Fin n) : (RTX 0 q).matrix = 1 := by
  rw [RTX_matrix, Qubit.phase_zero, mul_one, Qubit.H_sq, qubitUnitary_one,
    Matrix.unitaryAt_one]

/-- At π the exact rotation is X, including its global phase. -/
theorem RTX_pi {n} (q : Fin n) : (RTX Real.pi q).matrix = (Gate.x q).matrix := by
  have hp : Qubit.phase Real.pi = Qubit.Z := by
    simpa [Qubit.phaseQ] using Qubit.phaseQ_one_eq_Z
  rw [RTX_matrix, hp, Qubit.H_mul_Z_eq_X_mul_H, mul_assoc, Qubit.H_sq, mul_one]
  rfl

@[simp] theorem RTX_neg {n} (r : ℝ) (q : Fin n) :
    (RTX (-r) q).matrix = (RTX r q).matrix⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← RTX_add, neg_add_cancel, RTX_zero]

@[simp] theorem CRTX_zero {n} (c t : Fin n) (hct : c ≠ t) :
    (CRTX 0 c t hct).matrix = 1 := by
  apply Subtype.ext
  ext x y
  have h := CRTX_mul_apply 0 c t hct (1 : Matrix (Register n) _ ℂ) x y
  simpa [rtxA, rtxB] using h

/-- A π controlled rotation is exactly the native controlled X gate. -/
theorem CRTX_pi {n} (c t : Fin n) (hct : c ≠ t) :
    (CRTX Real.pi c t hct).matrix = (NativeGate.cnot c t hct).matrix := by
  apply Subtype.ext
  ext x y
  have h := CRTX_mul_apply Real.pi c t hct (1 : Matrix (Register n) _ ℂ) x y
  have hp : phaseFactor Real.pi = -1 := by simp [phaseFactor, Complex.exp_pi_mul_I]
  simp only [rtxA, rtxB, hp] at h
  norm_num at h
  rw [show (NativeGate.cnot c t hct).matrix.val = (Matrix.unitaryPerm (Register.cnot c t hct)).val from rfl]
  simp only [Matrix.unitaryPerm_apply]
  rw [h]
  cases hc : x c <;> cases ht : x t
  all_goals have hu := Function.update_eq_self t x
  all_goals simp only [ht] at hu
  all_goals simp [Register.cnot, hc, ht, hu, Matrix.one_apply]

private theorem CU1_add {n} (r s : ℝ) (c t : Fin n) (hct : c ≠ t) :
    (CU1 (r+s) c t hct).matrix = (CU1 r c t hct).matrix * (CU1 s c t hct).matrix := by
  apply Subtype.ext
  change (CU1 (r+s) c t hct).matrix.val =
    (CU1 r c t hct).matrix.val * (CU1 s c t hct).matrix.val
  rw [CU1_diagonal, CU1_diagonal, CU1_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  cases x c && x t <;> simp [phaseFactor_add]

/-- Controlled rotations obey the same exact additive group law on the full register. -/
theorem CRTX_add {n} (r s : ℝ) (c t : Fin n) (hct : c ≠ t) :
    (CRTX (r+s) c t hct).matrix = (CRTX r c t hct).matrix * (CRTX s c t hct).matrix := by
  rw [CRTX_matrix, CRTX_matrix, CRTX_matrix, CU1_add]
  have hH : (Gate.h t).matrix * (Gate.h t).matrix = 1 :=
    Gate.matrix_mul_self (Gate.h t) rfl
  calc
    _ = (Gate.h t).matrix * (CU1 r c t hct).matrix *
        ((Gate.h t).matrix * (Gate.h t).matrix) * (CU1 s c t hct).matrix * (Gate.h t).matrix := by
      rw [hH, mul_one]
      simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

@[simp] theorem CRTX_neg {n} (r : ℝ) (c t : Fin n) (hct : c ≠ t) :
    (CRTX (-r) c t hct).matrix = (CRTX r c t hct).matrix⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← CRTX_add, neg_add_cancel, CRTX_zero]

end SQIR.Decompositions
