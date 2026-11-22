/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.ChangeRotationBasis

/-! # Exact Euler and YZY conversion regressions

The diagonal singularity, zero upper-left entry, essential global phase, and unrestricted general
products are covered independently. Parameters are actual real angles of U3, never a matrix gate.
-/

@[expose] public section
namespace VOQCTests.ChangeRotationBasis
open Qubit
set_option backward.isDefEq.respectTransparency false

theorem identity_angles : eulerU3 (1 : Matrix.unitaryGroup Qubit ℂ) =
    ⟨0,0,0,0⟩ := by simp [eulerU3]

/-- This exercises the a=0 boundary inside the nonsingular c≠0 branch. -/
theorem x_angles : eulerU3 X=⟨Real.pi,0,Real.pi,0⟩ := by
  simp [eulerU3,X]
  ring

/-- Scalar phase is retained even when the synthesized U3 itself is identity. -/
theorem scalar_angles : eulerU3 (globalPhase (Real.pi/2))=⟨0,0,0,Real.pi/2⟩ := by
  simp [eulerU3,globalPhase_val,Matrix.smul_apply]

theorem diagonal_polar_angle (a : ℝ) : (eulerU3 (phase a)).theta=0 := by
  simp [eulerU3,phase]

theorem first_entry_zero_boundary (φ lam : ℝ) :
    (eulerU3 (U3 Real.pi φ lam)).theta=Real.pi := by
  simp [eulerU3]
  ring

theorem inverse_x_composition : composeU3 Real.pi 0 Real.pi Real.pi 0 Real.pi=
    ⟨0,0,0,0⟩ := by
  simp [composeU3,U3_X,X_sq,identity_angles]

theorem zero_yzy : VOQC.ChangeRotationBasis.yzyToZyz 0 0 0=⟨0,0,0,0⟩ := by
  simp [VOQC.ChangeRotationBasis.yzyToZyz,identity_angles]

/-- The contract includes arbitrary real angles, and retains the exact scalar gate word. -/
theorem general_u3_composition (θ1 φ1 lam1 θ2 φ2 lam2 : ℝ) :
    U3 θ2 φ2 lam2 * U3 θ1 φ1 lam1 =
      globalPhase (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).phase *
        U3 (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).theta
          (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).phi
          (composeU3 θ1 φ1 lam1 θ2 φ2 lam2).lam :=
  composeU3_correct _ _ _ _ _ _

/-- Any unitary, with no assumptions on zero entries, is synthesized into actual angles. -/
theorem arbitrary_unitary (U : Matrix.unitaryGroup Qubit ℂ) :
    U=(eulerU3 U).matrix := (eulerU3_matrix U).symm

theorem raw_matrix_and_unit_scalar (θ1 φ1 lam1 θ2 φ2 lam2 : ℝ) :
    let p := composeU3 θ1 φ1 lam1 θ2 φ2 lam2
    (U3 θ2 φ2 lam2 * U3 θ1 φ1 lam1).val =
      Complex.exp ((p.phase : ℂ)*Complex.I) • (U3 p.theta p.phi p.lam).val ∧
      ‖Complex.exp ((p.phase : ℂ)*Complex.I)‖=1 :=
  ⟨composeU3_val _ _ _ _ _ _,eulerU3_phase_norm _⟩

/-- Source YZY conversion obtains all three real ZYZ angles and the exact correction phase. -/
theorem arbitrary_yzy (θ1 ξ θ2 : ℝ) :
    let p := VOQC.ChangeRotationBasis.yzyToZyz θ1 ξ θ2
    rotationY θ2 * phase ξ * rotationY θ1 =
      globalPhase p.phase * (phase p.phi * rotationY p.theta * phase p.lam) :=
  VOQC.ChangeRotationBasis.yzyToZyz_correct _ _ _

end VOQCTests.ChangeRotationBasis
