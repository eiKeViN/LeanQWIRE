/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.RotationX

/-! # Phase-sensitive source square-root-X regressions -/

@[expose] public section
namespace SQIRTests.RotationXDecompositions
open SQIR SQIR.Decompositions

/-- Source RTX(π/2) is an exact square root of X, with no scalar phase discarded. -/
theorem sqrtX_squared {n} (q : Fin n) :
    (RTX (Real.pi/2) q).matrix * (RTX (Real.pi/2) q).matrix = (Gate.x q).matrix := by
  rw [← RTX_add, show Real.pi/2 + Real.pi/2 = Real.pi by ring, RTX_pi]

theorem controlled_sqrtX_squared {n} (c t : Fin n) (hct : c ≠ t) :
    (CRTX (Real.pi/2) c t hct).matrix * (CRTX (Real.pi/2) c t hct).matrix =
      (NativeGate.cnot c t hct).matrix := by
  rw [← CRTX_add, show Real.pi/2 + Real.pi/2 = Real.pi by ring, CRTX_pi]

/-- The diagonal amplitude is (1+i)/2, distinguishing RTX from SU(2)-normalized Rx. -/
theorem sqrtX_zero_amplitude :
    (RTX (Real.pi/2) (0 : Fin 1)).matrix.val (fun _ => false) (fun _ => false) =
      (1 + Complex.I) / 2 := by
  have h := RTX_mul_apply (Real.pi/2) (0 : Fin 1) (1 : Matrix (Register 1) _ ℂ)
    (fun _ => false) (fun _ => false)
  have hu : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ => true) := by
    funext q; fin_cases q; rfl
  have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
    intro he; cases congrFun he (0 : Fin 1)
  simpa [rtxA, rtxB, phaseFactor, Complex.exp_pi_div_two_mul_I, hu, hne,
    Matrix.one_apply] using h

/-- A false control preserves the spectator matrix exactly, including arbitrary complex entries. -/
example {n} (r : ℝ) (c t : Fin n) (hct : c ≠ t)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) (hc : x c = false) :
    ((CRTX r c t hct).matrix.val * M) x y = M x y := by
  simp [CRTX_mul_apply, hc]

end SQIRTests.RotationXDecompositions
