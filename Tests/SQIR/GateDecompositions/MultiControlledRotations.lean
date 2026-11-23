/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.MultiControlledRotations

/-! # Complex square-root X amplitudes of the actual fifty-five native instructions -/

@[expose] public section

namespace SQIRTests.MultiControlledRotations

open SQIR SQIR.Decompositions

def bits (a b c d : Bool) : Register 4 := ![a,b,c,d]

theorem distinct : ([0,1,2,3] : List (Fin 4)).Nodup := by decide

theorem actual_gate_count : (C3SQRTX 0 1 2 3 distinct).length = 55 := rfl

/-- When all controls are true, the unchanged target amplitude is (1+i)/2. -/
theorem enabled_diagonal :
    (C3SQRTX 0 1 2 3 distinct).matrix.val
      (bits true true true false) (bits true true true false) = (1 + Complex.I) / 2 := by
  have hm := C3SQRTX_mul_apply (0 : Fin 4) 1 2 3 distinct
    (1 : Matrix (Register 4) (Register 4) ℂ)
    (bits true true true false) (bits true true true false)
  have hu : Function.update (bits true true true false) (3 : Fin 4) true =
      bits true true true true := by funext q; fin_cases q <;> rfl
  have hn : bits true true true true ≠ bits true true true false := by decide
  change _ = rtxA (Real.pi/2) * (1 : Matrix (Register 4) _ ℂ)
    (bits true true true false) (bits true true true false) +
    rtxB (Real.pi/2) * (1 : Matrix (Register 4) _ ℂ)
      (Function.update (bits true true true false) 3 true) (bits true true true false) at hm
  rw [hu] at hm
  simpa [Matrix.one_apply, rtxA, rtxB, phaseFactor, hn,
    Complex.exp_pi_div_two_mul_I] using hm

/-- The flipped target amplitude retains the source's complex global phase. -/
theorem enabled_offdiagonal :
    (C3SQRTX 0 1 2 3 distinct).matrix.val
      (bits true true true false) (bits true true true true) = (1 - Complex.I) / 2 := by
  have hm := C3SQRTX_mul_apply (0 : Fin 4) 1 2 3 distinct
    (1 : Matrix (Register 4) (Register 4) ℂ)
    (bits true true true false) (bits true true true true)
  have hu : Function.update (bits true true true false) (3 : Fin 4) true =
      bits true true true true := by funext q; fin_cases q <;> rfl
  have hn : bits true true true false ≠ bits true true true true := by decide
  change _ = rtxA (Real.pi/2) * (1 : Matrix (Register 4) _ ℂ)
    (bits true true true false) (bits true true true true) +
    rtxB (Real.pi/2) * (1 : Matrix (Register 4) _ ℂ)
      (Function.update (bits true true true false) 3 true) (bits true true true true) at hm
  rw [hu] at hm
  simpa [Matrix.one_apply, rtxA, rtxB, phaseFactor, hn,
    Complex.exp_pi_div_two_mul_I] using hm

/-- One false control makes the full native network an identity on that basis row. -/
theorem disabled_identity :
    (C3SQRTX 0 1 2 3 distinct).matrix.val
      (bits true false true true) (bits true false true true) = 1 := by
  have hm := C3SQRTX_mul_apply (0 : Fin 4) 1 2 3 distinct
    (1 : Matrix (Register 4) (Register 4) ℂ)
    (bits true false true true) (bits true false true true)
  simpa [Matrix.mul_one, bits] using hm

end SQIRTests.MultiControlledRotations
