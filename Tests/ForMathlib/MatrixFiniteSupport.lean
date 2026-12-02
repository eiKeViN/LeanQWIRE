/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Data.Matrix.PEquiv

/-!
# Reconstructing rectangular operators from bilinear measurements

This independent consumer uses native trace nondegeneracy and vectorization.
No chosen basis, nonempty index type or Hermitian convention is required.
-/

@[expose] public section

namespace Tests.ForMathlib.MatrixFiniteSupport

open Matrix

variable {R m n : Type*} [NonAssocSemiring R] [Fintype m] [Fintype n]

/-- Complete bilinear response data determines a rectangular operator, including
the degenerate case where one of its index types is empty. -/
theorem eq_of_bilinear_responses (A B : Matrix m n R)
    (h : ∀ probe : Matrix m n R, probe.vec ⬝ᵥ A.vec = probe.vec ⬝ᵥ B.vec) : A = B := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro probe
  simpa only [Matrix.vec_dotProduct_vec, Matrix.transpose_transpose] using h probeᵀ

/-- Zero responses detect the zero operator; the premise ranges over all probes,
without assuming either input or output has positive dimension. -/
theorem eq_zero_of_bilinear_responses (A : Matrix m n R)
    (h : ∀ probe : Matrix m n R, probe.vec ⬝ᵥ A.vec = 0) : A = 0 := by
  apply eq_of_bilinear_responses
  intro probe
  simpa only [Matrix.vec_zero, dotProduct_zero] using h probe

/-- Native coordinate reconstruction uses every entry of a non-square matrix. -/
example (A B : Matrix (Fin 2) (Fin 3) ℤ)
    (h : ∀ probe : Matrix (Fin 2) (Fin 3) ℤ,
      (probeᵀ * A).trace = (probeᵀ * B).trace) : A = B := by
  apply eq_of_bilinear_responses
  simpa only [Matrix.vec_dotProduct_vec] using h

end Tests.ForMathlib.MatrixFiniteSupport
