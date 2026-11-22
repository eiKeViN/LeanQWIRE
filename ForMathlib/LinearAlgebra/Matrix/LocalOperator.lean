/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.LinearAlgebra.Matrix.LocalUnitary

/-! # Linear insertion of a local operator on a finite product

This extends the existing local-unitary construction to arbitrary matrices, so
linear operator decompositions can be transported to a selected coordinate.
-/

@[expose] public section
namespace Matrix
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- Insert a local operator, leaving every other coordinate unchanged. -/
def operatorAt (q : ι) : Matrix A A ℂ →ₗ[ℂ] Matrix (ι → A) (ι → A) ℂ where
  toFun M := (M.kronecker (1 : Matrix ({j : ι // j ≠ q} → A) _ ℂ)).submatrix
    (Equiv.funSplitAt q A) (Equiv.funSplitAt q A)
  map_add' M N := by ext a b; simp [kronecker, add_mul]
  map_smul' z M := by ext a b; simp [kronecker, mul_assoc]

omit [Fintype A] in
@[simp] theorem operatorAt_apply (q : ι) (M : Matrix A A ℂ) (a b : ι → A) :
    operatorAt q M a b = M (a q) (b q) *
      if (fun j : {j : ι // j ≠ q} => a j) = (fun j : {j : ι // j ≠ q} => b j)
      then 1 else 0 := rfl

@[simp] theorem operatorAt_unitary (q : ι) (U : unitaryGroup A ℂ) :
    operatorAt q U.val = (unitaryAt q U).val := rfl

@[simp] theorem operatorAt_one (q : ι) : operatorAt q (1 : Matrix A A ℂ) = 1 :=
  congrArg Subtype.val (unitaryAt_one q)

/-- Local insertion preserves composition as well as linear combinations. -/
theorem operatorAt_mul (q : ι) (M N : Matrix A A ℂ) :
    operatorAt q (M * N) = operatorAt q M * operatorAt q N := by
  change ((M * N).kronecker 1).submatrix _ _ =
    (M.kronecker 1).submatrix _ _ * (N.kronecker 1).submatrix _ _
  rw [submatrix_mul_equiv]
  congr 1
  simpa using (mul_kronecker_mul M N
    (1 : Matrix ({j : ι // j ≠ q} → A) ({j : ι // j ≠ q} → A) ℂ) 1)

end Matrix
