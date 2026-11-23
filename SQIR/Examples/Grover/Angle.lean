/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Canonical Grover angle and normalized indicator coefficients -/

@[expose] public section
namespace SQIR.Examples.Grover

noncomputable def angle (N K : ℝ) : ℝ := Real.arcsin (Real.sqrt (K/N))

theorem sin_angle (N K : ℝ) (hK : 0 < K) (hKN : K < N) :
    Real.sin (angle N K) = Real.sqrt (K/N) := by
  have hN : 0 < N := lt_trans hK hKN
  exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg (K/N)])
    (Real.sqrt_le_one.mpr ((div_le_one hN).mpr hKN.le))

theorem cos_angle (N K : ℝ) (hK : 0 < K) (hKN : K < N) :
    Real.cos (angle N K) = Real.sqrt ((N-K)/N) := by
  have hN : 0 < N := lt_trans hK hKN
  rw [angle, Real.cos_arcsin, Real.sq_sqrt (by positivity : 0 ≤ K/N)]
  congr 1
  field_simp

theorem sin_angle_normalized (N K : ℝ) (hK : 0 < K) (hKN : K < N) :
    Real.sin (angle N K) * (Real.sqrt K)⁻¹ = (Real.sqrt N)⁻¹ := by
  rw [sin_angle N K hK hKN, Real.sqrt_div hK.le]
  field_simp

theorem cos_angle_normalized (N K : ℝ) (hK : 0 < K) (hKN : K < N) :
    Real.cos (angle N K) * (Real.sqrt (N-K))⁻¹ = (Real.sqrt N)⁻¹ := by
  rw [cos_angle N K hK hKN, Real.sqrt_div (sub_nonneg.mpr hKN.le)]
  field_simp

end SQIR.Examples.Grover
