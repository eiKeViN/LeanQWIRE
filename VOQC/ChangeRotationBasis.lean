/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.EulerAngles

/-! # Exact source YZY-to-ZYZ conversion

The source `ChangeRotationBasis.v` converts YZY rotations to ZYZ up to scalar phase. This interface
uses a deterministic polar-entry Euler algorithm, rather than the source's quaternion/atan2
branch traversal. It supplies actual real rotation angles for every input and an exact equality
with its global scalar retained. It needs no axiom for comparison of real numbers. It is exact
mathematical synthesis, and does not specify an external floating-point transcendental evaluator.
-/

@[expose] public section
namespace VOQC.ChangeRotationBasis

/-- `lam` is the first applied Z angle and `phi` is the final Z angle. -/
noncomputable def yzyToZyz (θ1 ξ θ2 : ℝ) : Qubit.U3Angles :=
  Qubit.eulerU3 (Qubit.rotationY θ2 * Qubit.phase ξ * Qubit.rotationY θ1)

/-- The complete YZY product equals an actual ZYZ word with its exact scalar phase. -/
theorem yzyToZyz_correct (θ1 ξ θ2 : ℝ) :
    Qubit.rotationY θ2 * Qubit.phase ξ * Qubit.rotationY θ1 =
      Qubit.globalPhase (yzyToZyz θ1 ξ θ2).phase *
        (Qubit.phase (yzyToZyz θ1 ξ θ2).phi * Qubit.rotationY (yzyToZyz θ1 ξ θ2).theta *
          Qubit.phase (yzyToZyz θ1 ξ θ2).lam) :=
  Qubit.eulerU3_correct _

/-- Raw matrices identify the exact source proportionality scalar, including singular branches. -/
theorem yzyToZyz_val (θ1 ξ θ2 : ℝ) :
    (Qubit.rotationY θ2 * Qubit.phase ξ * Qubit.rotationY θ1).val =
      Complex.exp (((yzyToZyz θ1 ξ θ2).phase : ℂ)*Complex.I) •
        (Qubit.phase (yzyToZyz θ1 ξ θ2).phi * Qubit.rotationY (yzyToZyz θ1 ξ θ2).theta *
          Qubit.phase (yzyToZyz θ1 ξ θ2).lam).val :=
  Qubit.eulerU3_val _

theorem yzyToZyz_phase_norm (θ1 ξ θ2 : ℝ) :
    ‖Complex.exp (((yzyToZyz θ1 ξ θ2).phase : ℂ)*Complex.I)‖=1 :=
  Qubit.eulerU3_phase_norm _

end VOQC.ChangeRotationBasis
