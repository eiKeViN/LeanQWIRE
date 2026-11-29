/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Hadamards
public import SQIR.UnitarySem.Register
public import ForMathlib.LinearAlgebra.Matrix.LocalUnitary
public import Mathlib.Analysis.Complex.Exponential

/-! # Exact linear semantics of ZX generators

Spiders are the sum of two rank-one terms. Thus their zero-input, zero-output
instance retains both contributions, even though its two basis labels coincide.
-/

@[expose] public section
namespace VyZX

open scoped Matrix

/-- The phase angle is measured in radians. -/
noncomputable def phase (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_add (α β : ℝ) : phase (α + β) = phase α * phase β := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] theorem phase_ne_zero (α : ℝ) : phase α ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem phase_neg (α : ℝ) : phase (-α) = star (phase α) := by
  unfold phase
  change Complex.exp ((-α : ℝ) * Complex.I) = (starRingEnd ℂ) (Complex.exp ((α : ℂ) * Complex.I))
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Constant computational-basis assignment. Width zero has its unique assignment. -/
def constant (n : Nat) (b : Bool) : SQIR.Register n := fun _ => b

/-- An unnormalized Z spider, including all nullary and rectangular cases. -/
noncomputable def zSpiderMatrix (n m : Nat) (α : ℝ) : Operator n m := fun y x =>
  (if y = constant m false ∧ x = constant n false then 1 else 0) +
  (if y = constant m true ∧ x = constant n true then phase α else 0)

/-- The red spider is the green spider conjugated on every incident wire by H. -/
noncomputable def xSpiderMatrix (n m : Nat) (α : ℝ) : Operator n m :=
  hadamards m * zSpiderMatrix n m α * hadamards n

@[simp] theorem zSpiderMatrix_transpose (n m : Nat) (α : ℝ) :
    (zSpiderMatrix n m α)ᵀ = zSpiderMatrix m n α := by
  ext y x
  simp only [Matrix.transpose_apply, zSpiderMatrix, and_comm]

@[simp] theorem zSpiderMatrix_map_star (n m : Nat) (α : ℝ) :
    (zSpiderMatrix n m α).map star = zSpiderMatrix n m (-α) := by
  ext y x
  simp only [Matrix.map_apply, zSpiderMatrix, phase_neg]
  split_ifs <;> simp

@[simp] theorem zSpiderMatrix_conjTranspose (n m : Nat) (α : ℝ) :
    (zSpiderMatrix n m α)ᴴ = zSpiderMatrix m n (-α) := by
  rw [Matrix.conjTranspose, zSpiderMatrix_transpose, zSpiderMatrix_map_star]

@[simp] theorem xSpiderMatrix_transpose (n m : Nat) (α : ℝ) :
    (xSpiderMatrix n m α)ᵀ = xSpiderMatrix m n α := by
  simp only [xSpiderMatrix, Matrix.transpose_mul, hadamards_transpose,
    zSpiderMatrix_transpose, Matrix.mul_assoc]

@[simp] theorem xSpiderMatrix_conjTranspose (n m : Nat) (α : ℝ) :
    (xSpiderMatrix n m α)ᴴ = xSpiderMatrix m n (-α) := by
  simp only [xSpiderMatrix, Matrix.conjTranspose_mul, hadamards_conjTranspose,
    zSpiderMatrix_conjTranspose, Matrix.mul_assoc]

@[simp] theorem zSpiderMatrix_zero_zero (α : ℝ) (y x : SQIR.Register 0) :
    zSpiderMatrix 0 0 α y x = 1 + phase α := by
  have h (b : Bool) (r : SQIR.Register 0) : r = constant 0 b := Subsingleton.elim _ _
  have hf : y = constant 0 false ∧ x = constant 0 false := ⟨h false y, h false x⟩
  have ht : y = constant 0 true ∧ x = constant 0 true := ⟨h true y, h true x⟩
  unfold zSpiderMatrix
  rw [ite_eq_left hf, ite_eq_left ht]

/-- Cup and cap retain the source's unnormalized Bell amplitude. -/
def cupMatrix : Operator 0 2 := fun y _ => if y 0 = y 1 then 1 else 0

def capMatrix : Operator 2 0 := cupMatrixᵀ

/-- Forward exchange of the two register coordinates. -/
def swapWires : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def swapMatrix : Operator 2 2 := (Matrix.unitaryPerm (SQIR.Register.relabel swapWires)).val

@[simp] theorem capMatrix_transpose : capMatrixᵀ = cupMatrix := rfl
@[simp] theorem cupMatrix_transpose : cupMatrixᵀ = capMatrix := rfl

@[simp] theorem cupMatrix_conjTranspose : cupMatrixᴴ = capMatrix := by
  ext y x
  simp [capMatrix, cupMatrix, Matrix.conjTranspose_apply]

@[simp] theorem capMatrix_conjTranspose : capMatrixᴴ = cupMatrix := by
  rw [← cupMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose]

@[simp] theorem swapWires_symm : swapWires.symm = swapWires := rfl

@[simp] theorem swapMatrix_transpose : swapMatrixᵀ = swapMatrix := by
  ext y x
  change (if (SQIR.Register.relabel swapWires).symm x = y then (1 : ℂ) else 0) =
    if (SQIR.Register.relabel swapWires).symm y = x then 1 else 0
  have h : ((SQIR.Register.relabel swapWires).symm x = y) ↔
      ((SQIR.Register.relabel swapWires).symm y = x) := by
    change (fun q => x (swapWires q)) = y ↔ (fun q => y (swapWires q)) = x
    constructor <;> intro h <;> subst_vars <;> funext q <;>
      simp [swapWires]
  simp only [h]

@[simp] theorem swapMatrix_conjTranspose : swapMatrixᴴ = swapMatrix := by
  ext y x
  change star (swapMatrix x y) = swapMatrix y x
  rw [show swapMatrix x y = swapMatrix y x from congrArg (fun M => M y x) swapMatrix_transpose]
  simp [swapMatrix, Matrix.unitaryPerm_apply]

end VyZX
