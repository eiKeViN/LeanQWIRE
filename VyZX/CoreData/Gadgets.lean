/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ScalarGenerators
public import VyZX.CoreData.ScalarDecomposition
public import VyZX.CoreRules.Structure

/-! # Arbitrary complex values as base-language scalar diagrams

An Archimedean power bound and two real spider angles synthesize every complex
number. This is an exact mathematical construction, not a floating-point algorithm.
Scaling is derived by juxtaposing that closed scalar graph with the original graph.
-/

@[expose] public section
namespace VyZX
open scoped Matrix
namespace ZX

theorem constValue_zSpider (α : ℝ) : (ZX.zSpider 0 0 α).constValue = 1 + phase α :=
  zSpiderMatrix_zero_zero α _ _

theorem constValue_xSpider (α : ℝ) : (ZX.xSpider 0 0 α).constValue = 1 + phase α := by
  simp only [constValue, denote_xSpider, xSpiderMatrix, hadamards_zero_matrix,
    Matrix.one_mul, Matrix.mul_one, zSpiderMatrix_zero_zero]

/-- A finite ordinary ZX graph representing an arbitrary complex number, including zero. -/
noncomputable def ofConst (c : ℂ) : ZX 0 0 :=
  let s := scalarDecomposition c
  ((scalarSqrt2Pow s.exponent).compose (ZX.zSpider 0 0 s.leftAngle)).compose
    (scalarPhase s.rightAngle)

@[simp] theorem constValue_ofConst (c : ℂ) : (ofConst c).constValue = c := by
  simp only [ofConst, constValue_compose, constValue_scalarSqrt2Pow,
    constValue_zSpider, constValue_scalarPhase]
  exact (scalarDecomposition_spec c).symm

theorem denote_ofConst (c : ℂ) : (ofConst c).denote = c • (1 : Operator 0 0) := by
  rw [denote_scalar, constValue_ofConst]

@[simp] theorem denote_ofConst_apply (c : ℂ) (y x : SQIR.Register 0) :
    (ofConst c).denote y x = c := by
  rw [scalar_entry, constValue_ofConst]

/-- Multiply a graph's full amplitude matrix by a scalar represented by a closed graph. -/
noncomputable def scale {n m : Nat} (c : ℂ) (d : ZX n m) : ZX n m :=
  ((ofConst c).stack d).cast (Nat.zero_add n) (Nat.zero_add m)

@[simp] theorem denote_scale {n m : Nat} (c : ℂ) (d : ZX n m) :
    (scale c d).denote = c • d.denote := by
  rw [scale, denote_cast, denote_stack, denote_ofConst, tensor_smul_left,
    Matrix.submatrix_smul]
  apply congrArg (fun A : Operator n m => c • A)
  simpa only [denote_cast, denote_stack, denote_empty] using stack_empty_left d

/-- The zero map at arbitrary rectangular arities, still built entirely from ZX generators. -/
noncomputable def zero (n m : Nat) : ZX n m := scale 0 (ZX.zSpider n m 0)

@[simp] theorem denote_zero (n m : Nat) : (zero n m).denote = 0 := by
  simp only [zero, denote_scale, zero_smul]

end ZX
end VyZX
