/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Structural
public import SQIR.DensitySem.UnitaryChannel

/-! # General-angle and structural-unitary regression theorems -/

@[expose] public section
namespace SQIRTests.UnitaryProgram

open SQIR

/-- Real source angles are retained rather than approximated by a discrete gate set. -/
theorem arbitrary_phase_amplitude (lam : ℝ) :
    (UnitaryProgram.U1 (0 : Fin 1) lam).matrix.val (fun _ => true) (fun _ => true) =
      Complex.exp ((lam : ℂ) * Complex.I) := by
  simp [UnitaryProgram.U1, UnitaryProgram.matrix, Matrix.unitaryAt_apply,
    qubitUnitary, finTwoEquiv]

/-- Inversion changes all three U3 parameters and reverses the phase-angle roles. -/
theorem arbitrary_angle_dagger (θ φ lam : ℝ) :
    (UnitaryProgram.single (0 : Fin 1) θ φ lam).dagger =
      .single 0 (-θ) (-lam) (-φ) := rfl

/-- Two independent real-angle circuits retain the exact tensor-product amplitudes. -/
theorem parallel_real_angles (θ φ lam μ : ℝ) (a b c d : Register 1) :
    ((UnitaryProgram.single (0 : Fin 1) θ φ lam).par (.U1 0 μ)).matrix.val
      ((Register.splitAdd 1 1).symm (a, c)) ((Register.splitAdd 1 1).symm (b, d)) =
      (UnitaryProgram.single (0 : Fin 1) θ φ lam).matrix.val a b *
        (UnitaryProgram.U1 (0 : Fin 1) μ).matrix.val c d := by
  exact UnitaryProgram.par_apply _ _ _ _ _ _

/-- A fresh control leaves the entire false-control branch unchanged. -/
theorem false_control_arbitrary (θ φ lam : ℝ) (a b : Register 1) :
    (UnitaryProgram.single (0 : Fin 1) θ φ lam).controlled.matrix.val
      ((Register.splitSucc 1).symm (false, a)) ((Register.splitSucc 1).symm (false, b)) =
      (1 : Matrix (Register 1) _ ℂ) a b := by
  exact UnitaryProgram.control_false _ _ _

/-- The true-control branch retains the exact U3 matrix, including its scalar phase. -/
theorem true_control_arbitrary (θ φ lam : ℝ) (a b : Register 1) :
    (UnitaryProgram.single (0 : Fin 1) θ φ lam).controlled.matrix.val
      ((Register.splitSucc 1).symm (true, a)) ((Register.splitSucc 1).symm (true, b)) =
      (UnitaryProgram.single (0 : Fin 1) θ φ lam).matrix.val a b := by
  exact UnitaryProgram.control_true _ _ _

end SQIRTests.UnitaryProgram
