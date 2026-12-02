/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Swapping the factors of a Kronecker product

The product-index permutation exchanges the two factors of a Kronecker product.
Its naturality is stated directly for Mathlib's equivalence matrices, so it applies
to rectangular matrices on arbitrary finite index types, including empty types.
-/

@[expose] public section

namespace Matrix

open Kronecker

variable {R l m n p : Type*}

/-- Exchanging both product indices exchanges the Kronecker factors. -/
theorem kronecker_comm [CommMagma R] (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  exact mul_comm _ _

/-- Equivalence matrices implement the natural swap of two Kronecker factors.

The row and column index types may differ; no positivity assumption on their
cardinalities is needed. -/
theorem kronecker_swap_naturality [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix l m R) (B : Matrix n p R) :
    (Equiv.prodComm l n).toPEquiv.toMatrix * (B ⊗ₖ A) =
      (A ⊗ₖ B) * (Equiv.prodComm m p).toPEquiv.toMatrix := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  exact mul_comm _ _

/-- Contracting a swapped Kronecker product recovers a rectangular matrix trace.
The result is bilinear and does not require commutative multiplication. -/
theorem trace_kronecker_swap [NonAssocSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (B : Matrix n m R) :
    trace ((A ⊗ₖ B) * (Equiv.prodComm n m).toPEquiv.toMatrix) = trace (A * B) := by
  rw [PEquiv.mul_toMatrix_toPEquiv]
  simp [trace, diag, Fintype.sum_prod_type, Matrix.mul_apply]

/-- The left-hand commutation matrix gives the trace of the reversed factors. -/
theorem trace_swap_kronecker [NonAssocSemiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (B : Matrix n m R) :
    trace ((Equiv.prodComm m n).toPEquiv.toMatrix * (B ⊗ₖ A)) = trace (B * A) := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  change (∑ i : m × n, B i.2 i.1 * A i.1 i.2) = ∑ i, ∑ j, B i j * A j i
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

end Matrix
