/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic

/-! # Exact gate equations used by VOQC cancellation

These identities hold on every fixed register, not only on basis states or separable inputs.
Local row-action lemmas reduce the proofs to the affected Boolean coordinates while retaining
the complete, otherwise arbitrary register and arbitrary complex matrix entries.
-/

@[expose] public section

namespace SQIR

set_option backward.isDefEq.respectTransparency false

/-- Left multiplication by local X flips precisely its selected input row. -/
theorem x_mul_apply {n : Nat} (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Matrix.unitaryAt q (qubitUnitary Qubit.X)).val * M) a b =
      M (Function.update a q (!(a q))) b := by
  rw [Matrix.unitaryAt_mul_apply]
  cases a q <;> simp [qubitUnitary, Qubit.X, finTwoEquiv]

/-- X commutes with a CNOT when it acts on the target. -/
theorem Gate.x_target_commute {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    Commute (Gate.x t).matrix (Gate.cx c t hct).matrix := by
  apply Subtype.ext
  have hm (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
      ((Gate.x t).matrix.val * ((Gate.cx c t hct).matrix.val * M)) a b =
        ((Gate.cx c t hct).matrix.val * ((Gate.x t).matrix.val * M)) a b := by
    simp only [Gate.matrix, x_mul_apply, Matrix.unitaryPerm_mul_apply]
    congr 2
    funext q
    by_cases hq : q = t
    · subst q
      simp only [Register.cnot, Equiv.coe_fn_symm_mk, Function.update_self,
        Function.update_of_ne hct]
      cases a t <;> cases a c <;> rfl
    · simp [Register.cnot, Function.update_apply, hq]
  ext a b
  simpa only [Matrix.UnitaryGroup.mul_val, mul_one, ← Matrix.mul_assoc] using hm 1 a b

/-- Two CNOTs with a shared target commute, including when their controls coincide. -/
theorem Gate.cnot_shared_target_commute {n : Nat} (c a t : Fin n)
    (hct : c ≠ t) (hat : a ≠ t) :
    Commute (Gate.cx c t hct).matrix (Gate.cx a t hat).matrix := by
  change Commute (Matrix.unitaryPerm _) (Matrix.unitaryPerm _)
  unfold Commute SemiconjBy
  rw [← Matrix.unitaryPerm_mul, ← Matrix.unitaryPerm_mul]
  congr 1
  apply Equiv.ext
  intro x
  funext q
  by_cases hq : q = t
  · subst q
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Register.cnot,
      Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hct,
      Function.update_of_ne hat]
    cases x t <;> cases x c <;> cases x a <;> rfl
  · simp [Register.cnot, Function.update_apply, hq]

/-- Two CNOTs with a shared control commute, including when their targets coincide. -/
theorem Gate.cnot_shared_control_commute {n : Nat} (c t u : Fin n)
    (hct : c ≠ t) (hcu : c ≠ u) :
    Commute (Gate.cx c t hct).matrix (Gate.cx c u hcu).matrix := by
  by_cases htu : t = u
  · subst u
    exact Commute.refl _
  change Commute (Matrix.unitaryPerm _) (Matrix.unitaryPerm _)
  unfold Commute SemiconjBy
  rw [← Matrix.unitaryPerm_mul, ← Matrix.unitaryPerm_mul]
  congr 1
  apply Equiv.ext
  intro x
  funext q
  by_cases hq : q = t
  · subst q
    simp [Register.cnot, Function.update_apply, htu, hcu]
  · by_cases hqu : q = u
    · subst q
      simp [Register.cnot, Function.update_apply, Ne.symm htu, hct]
    · simp [Register.cnot, Function.update_apply, hq, hqu]

private noncomputable def phaseEntry (angle : ℚ) (b : Bool) : ℂ :=
  (qubitUnitary (Qubit.phaseQ angle)).val b b

private theorem phase_local_diagonal (angle : ℚ) :
    (qubitUnitary (Qubit.phaseQ angle)).val = Matrix.diagonal (phaseEntry angle) := by
  ext a b
  cases a <;> cases b <;>
    simp [phaseEntry, qubitUnitary, finTwoEquiv]

/-- A phase on one register position is diagonal on the complete computational basis. -/
theorem Gate.phase_matrix_diagonal {n : Nat} (angle : ℚ) (q : Fin n) :
    (Gate.phase angle q).matrix.val =
      Matrix.diagonal (fun a : Register n => (qubitUnitary (Qubit.phaseQ angle)).val (a q) (a q)) :=
  Matrix.unitaryAt_diagonal q _ _ (phase_local_diagonal angle)

/-- A phase on the control commutes with CNOT, even though the supports overlap. -/
theorem Gate.phase_control_commute {n : Nat} (angle : ℚ) (c t : Fin n) (hct : c ≠ t) :
    Commute (Gate.phase angle c).matrix (Gate.cx c t hct).matrix :=
  Matrix.unitaryAt_diagonal_permutation_commute c _ _ (phase_local_diagonal angle)
    (Register.cnot c t hct) (fun a => Register.cnot_other c t c hct hct a)

private theorem cnot_conjugates_phase_diagonal {n : Nat} (angle : ℚ) (c t : Fin n)
    (hct : c ≠ t) :
    ((Gate.cx c t hct).matrix * (Gate.phase angle t).matrix *
      (Gate.cx c t hct).matrix).val =
      Matrix.diagonal (fun a : Register n =>
        phaseEntry angle ((Register.cnot c t hct).symm a t)) := by
  change (Gate.cx c t hct).matrix.val * (Gate.phase angle t).matrix.val *
      (Gate.cx c t hct).matrix.val = _
  rw [Gate.phase_matrix_diagonal]
  change (Matrix.unitaryPerm (Register.cnot c t hct)).val *
      Matrix.diagonal (fun a : Register n => phaseEntry angle (a t)) *
      (Matrix.unitaryPerm (Register.cnot c t hct)).val = _
  have hi : (Register.cnot c t hct)⁻¹ = Register.cnot c t hct := by
    exact inv_eq_of_mul_eq_one_left (Register.cnot_self c t hct)
  simpa only [hi] using Matrix.unitaryPerm_conj_diagonal (Register.cnot c t hct)
    (fun a : Register n => phaseEntry angle (a t))

private noncomputable def halfRoot : ℂ := Real.sqrt (1 / 2)

private theorem halfRoot_sq : halfRoot * halfRoot = (1 / 2 : ℂ) := by
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (1 / 2 : ℝ) := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  unfold halfRoot
  calc
    _ = ((Real.sqrt (1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    _ = ((1 / 2 : ℝ) : ℂ) := congrArg Complex.ofReal hs
    _ = _ := by norm_num

private theorem h_mul_apply {n : Nat} (q : Fin n)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Gate.h q).matrix.val * M) a b =
      if a q then halfRoot * (M (Function.update a q false) b -
        M (Function.update a q true) b) else
        halfRoot * (M (Function.update a q false) b + M (Function.update a q true) b) := by
  rw [Gate.matrix, Matrix.unitaryAt_mul_apply]
  cases a q <;>
    simp [qubitUnitary, Qubit.H, finTwoEquiv, halfRoot, mul_add, mul_sub] <;> ring

private theorem cnot_update_target {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (a : Register n) (x : Bool) :
    (Register.cnot c t hct).symm (Function.update a t x) =
      Function.update a t (x ^^ a c) := by
  funext q
  by_cases hq : q = t
  · subst q
    simp [Register.cnot, hct]
  · simp [Register.cnot, Function.update_apply, hq]

private theorem cx_mul_apply {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Gate.cx c t hct).matrix.val * M) a b = M ((Register.cnot c t hct).symm a) b :=
  Matrix.unitaryPerm_mul_apply _ _ _ _

private theorem hch_mul_apply {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    ((Gate.h t).matrix.val * ((Gate.cx c t hct).matrix.val *
      ((Gate.h t).matrix.val * M))) a b =
      (if a c && a t then (-1 : ℂ) else 1) * M a b := by
  simp only [h_mul_apply, cx_mul_apply, cnot_update_target,
    Function.update_self, Function.update_idem]
  have hs : halfRoot ^ 2 = (1 / 2 : ℂ) := by simpa [pow_two] using halfRoot_sq
  cases hc : a c <;> cases ht : a t
  all_goals have hu := Function.update_eq_self t a
  all_goals simp only [ht] at hu
  all_goals simp [hu]
  all_goals ring_nf
  all_goals norm_num [hs]
  all_goals ring

/-- Target-Hadamard conjugation turns CNOT into symmetric controlled Z. -/
theorem hch_diagonal {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    ((Gate.h t).matrix * (Gate.cx c t hct).matrix * (Gate.h t).matrix).val =
      Matrix.diagonal (fun a : Register n => if a c && a t then (-1 : ℂ) else 1) := by
  ext a b
  have hm := hch_mul_apply c t hct (1 : Matrix (Register n) (Register n) ℂ) a b
  by_cases hab : a = b
  · subst b
    simpa [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc] using hm
  · simpa [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, Matrix.diagonal_apply,
      Matrix.one_apply, hab] using hm

/-- A phase commutes through the diagonal H–CNOT–H target conjugation. -/
theorem phase_hch_commute {n : Nat} (angle : ℚ) (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.phase angle t, .h t, .cx c t hct, .h t] =
      Circuit.matrix [.h t, .cx c t hct, .h t, .phase angle t] := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  apply Subtype.ext
  have hc := hch_diagonal c t hct
  have hp := Gate.phase_matrix_diagonal angle t
  simpa only [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc] using
    (show ((Gate.h t).matrix * (Gate.cx c t hct).matrix * (Gate.h t).matrix).val *
        (Gate.phase angle t).matrix.val = (Gate.phase angle t).matrix.val *
        ((Gate.h t).matrix * (Gate.cx c t hct).matrix * (Gate.h t).matrix).val from by
      rw [hc, hp]
      exact (Matrix.commute_diagonal _ _).eq)

/-- Diagonal phases commute through a CNOT–phase–CNOT conjugation. -/
theorem phase_cpc_commute {n : Nat} (angle other : ℚ) (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.phase angle t, .cx c t hct, .phase other t, .cx c t hct] =
      Circuit.matrix [.cx c t hct, .phase other t, .cx c t hct, .phase angle t] := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  apply Subtype.ext
  have hc := cnot_conjugates_phase_diagonal other c t hct
  have hp := Gate.phase_matrix_diagonal angle t
  simpa only [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc] using
    (show ((Gate.cx c t hct).matrix * (Gate.phase other t).matrix *
        (Gate.cx c t hct).matrix).val * (Gate.phase angle t).matrix.val =
      (Gate.phase angle t).matrix.val * ((Gate.cx c t hct).matrix *
        (Gate.phase other t).matrix * (Gate.cx c t hct).matrix).val from by
      rw [hc, hp]
      exact (Matrix.commute_diagonal _ _).eq)

/-- The equivalent phase-conjugation swap used by the CNOT propagation scanner. -/
theorem cnot_pcp_swap {n : Nat} (angle other : ℚ) (c t : Fin n) (hct : c ≠ t) :
    Circuit.matrix [.cx c t hct, .phase angle t, .cx c t hct, .phase other t] =
      Circuit.matrix [.phase other t, .cx c t hct, .phase angle t, .cx c t hct] :=
  (phase_cpc_commute other angle c t hct).symm

end SQIR
