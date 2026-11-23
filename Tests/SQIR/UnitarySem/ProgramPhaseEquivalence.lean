/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.ProgramPhaseEquivalence

/-! # Arbitrary-real phase equivalence and coherent-control boundaries -/

@[expose] public section
namespace SQIRTests.ProgramPhaseEquivalence
open SQIR

/-- The X–Rz–X phase bridge applies to arbitrary real angles and arbitrary input matrices. -/
theorem real_angle_channel_bridge {n} (θ : ℝ) (q : Fin n)
    (ρ : Matrix (Register n) (Register n) ℂ) :
    ((UnitaryProgram.X q).seq ((UnitaryProgram.Rz q θ).seq (UnitaryProgram.X q))).channel ρ =
      (UnitaryProgram.Rz q (-θ)).channel ρ := by
  exact congrArg (fun f => f ρ) (UnitaryProgram.x_Rz_x_phaseEquivalent θ q).channel_eq

noncomputable def leftProgram : UnitaryProgram 1 :=
  (UnitaryProgram.X 0).seq ((UnitaryProgram.Rz 0 (Real.pi/2)).seq (UnitaryProgram.X 0))
noncomputable def rightProgram : UnitaryProgram 1 := UnitaryProgram.Rz 0 (-(Real.pi/2))

private theorem right_zero : rightProgram.matrix.val (fun _ => false) (fun _ => false) = 1 := by
  rw [rightProgram, CoreEquivalences.phase_matrix_diagonal]
  simp

private theorem left_zero : leftProgram.matrix.val (fun _ => false) (fun _ => false) = Complex.I := by
  have h := congrArg (fun M : Matrix (Register 1) (Register 1) ℂ =>
    M (fun _ => false) (fun _ => false)) (UnitaryProgram.x_Rz_x_matrix (Real.pi/2) (0 : Fin 1))
  change leftProgram.matrix.val (fun _ => false) (fun _ => false) =
    (UnitaryProgram.phaseScalar (Real.pi/2) • rightProgram.matrix.val) (fun _ => false) (fun _ => false) at h
  simpa [Matrix.smul_apply, right_zero, UnitaryProgram.phaseScalar,
    Complex.exp_pi_div_two_mul_I] using h

/-- Phase equivalence never silently upgrades to equality of amplitude operators. -/
theorem real_x_phase_x_not_exact : leftProgram.matrix ≠ rightProgram.matrix := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 1) ℂ =>
    U.val (fun _ => false) (fun _ => false)) h
  rw [left_zero, right_zero] at he
  norm_num [Complex.ext_iff] at he

/-- Adding a coherent control turns the formerly global phase into an observable relative phase. -/
theorem coherent_control_not_phase_congruent :
    ¬ leftProgram.controlled.PhaseEquivalent rightProgram.controlled := by
  rintro ⟨z, _, he⟩
  let zero : Register 1 := fun _ => false
  have hf := congrArg (fun M : Matrix (Register 2) (Register 2) ℂ =>
    M ((Register.splitSucc 1).symm (false, zero))
      ((Register.splitSucc 1).symm (false, zero))) he
  simp only [Matrix.smul_apply, smul_eq_mul, UnitaryProgram.control_false,
    Matrix.one_apply, ite_true, mul_one] at hf
  have ht := congrArg (fun M : Matrix (Register 2) (Register 2) ℂ =>
    M ((Register.splitSucc 1).symm (true, zero))
      ((Register.splitSucc 1).symm (true, zero))) he
  simp only [Matrix.smul_apply, smul_eq_mul, UnitaryProgram.control_true] at ht
  change leftProgram.matrix.val (fun _ => false) (fun _ => false) =
    z * rightProgram.matrix.val (fun _ => false) (fun _ => false) at ht
  rw [← hf, left_zero, right_zero, one_mul] at ht
  norm_num [Complex.ext_iff] at ht

/-- Exact real-angle addition produces the named S gate rather than an SU(2) variant. -/
theorem real_Rz_addition {n} (q : Fin n) :
    ((UnitaryProgram.Rz q (Real.pi/3)).seq (UnitaryProgram.Rz q (Real.pi/6))).matrix =
      (UnitaryProgram.S q).matrix := by
  change (UnitaryProgram.Rz q (Real.pi/6)).matrix * (UnitaryProgram.Rz q (Real.pi/3)).matrix = _
  rw [← UnitaryProgram.Rz_add, show Real.pi/6 + Real.pi/3 = Real.pi/2 by ring]
  rfl

end SQIRTests.ProgramPhaseEquivalence
