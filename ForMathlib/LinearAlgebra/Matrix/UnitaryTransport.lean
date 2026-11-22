/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic

/-! # Reindexing and tensor products of bundled finite unitary matrices -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Matrix

variable {A B C : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Transport a unitary matrix along the new-to-old computational-basis equivalence. -/
def unitaryTransport (e : B ≃ A) (U : unitaryGroup A ℂ) : unitaryGroup B ℂ :=
  ⟨U.val.submatrix e e, submatrix_equiv_mem_unitary.mpr U.property⟩

@[simp] theorem unitaryTransport_apply (e : B ≃ A) (U : unitaryGroup A ℂ) (i j : B) :
    (unitaryTransport e U).val i j = U.val (e i) (e j) := rfl

@[simp] theorem unitaryTransport_one (e : B ≃ A) :
    unitaryTransport e (1 : unitaryGroup A ℂ) = 1 := by
  apply Subtype.ext
  exact submatrix_one_equiv e

@[simp] theorem unitaryTransport_mul (e : B ≃ A) (U V : unitaryGroup A ℂ) :
    unitaryTransport e (U * V) = unitaryTransport e U * unitaryTransport e V := by
  apply Subtype.ext
  exact (submatrix_mul_equiv U.val V.val e e e).symm

@[simp] theorem unitaryTransport_inv (e : B ≃ A) (U : unitaryGroup A ℂ) :
    unitaryTransport e U⁻¹ = (unitaryTransport e U)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← unitaryTransport_mul, inv_mul_cancel, unitaryTransport_one]

@[simp] theorem unitaryTransport_refl (U : unitaryGroup A ℂ) :
    unitaryTransport (Equiv.refl A) U = U := rfl

@[simp] theorem unitaryTransport_trans (e : B ≃ A) (f : C ≃ B) (U : unitaryGroup A ℂ) :
    unitaryTransport f (unitaryTransport e U) = unitaryTransport (f.trans e) U := rfl

/-- Bundled tensor product of two finite unitary operators. -/
def unitaryTensor (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) :
    unitaryGroup (A × B) ℂ :=
  ⟨kronecker U.val V.val, kronecker_mem_unitary U.property V.property⟩

@[simp] theorem unitaryTensor_apply (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ)
    (i j : A × B) : (unitaryTensor U V).val i j = U.val i.1 j.1 * V.val i.2 j.2 := rfl

@[simp] theorem unitaryTensor_one :
    unitaryTensor (1 : unitaryGroup A ℂ) (1 : unitaryGroup B ℂ) = 1 := by
  apply Subtype.ext
  exact one_kronecker_one

/-- Tensoring preserves the simultaneous product of its two operands. -/
theorem unitaryTensor_mul (U₁ U₂ : unitaryGroup A ℂ) (V₁ V₂ : unitaryGroup B ℂ) :
    unitaryTensor (U₁ * U₂) (V₁ * V₂) = unitaryTensor U₁ V₁ * unitaryTensor U₂ V₂ := by
  apply Subtype.ext
  exact mul_kronecker_mul U₁.val U₂.val V₁.val V₂.val

@[simp] theorem unitaryTensor_inv (U : unitaryGroup A ℂ) (V : unitaryGroup B ℂ) :
    unitaryTensor U⁻¹ V⁻¹ = (unitaryTensor U V)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← unitaryTensor_mul, inv_mul_cancel, inv_mul_cancel, unitaryTensor_one]

/-- Two matrix blocks selected by a Boolean coordinate, with the control coordinate first. -/
def boolBlocks (U V : Matrix A A ℂ) : Matrix (Bool × A) (Bool × A) ℂ :=
  fun i j => if i.1 = j.1 then if i.1 then V i.2 j.2 else U i.2 j.2 else 0

omit [Fintype A] [DecidableEq A] in
@[simp] theorem boolBlocks_false_false (U V : Matrix A A ℂ) (i j : A) :
    boolBlocks U V (false, i) (false, j) = U i j := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem boolBlocks_true_true (U V : Matrix A A ℂ) (i j : A) :
    boolBlocks U V (true, i) (true, j) = V i j := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem boolBlocks_false_true (U V : Matrix A A ℂ) (i j : A) :
    boolBlocks U V (false, i) (true, j) = 0 := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem boolBlocks_true_false (U V : Matrix A A ℂ) (i j : A) :
    boolBlocks U V (true, i) (false, j) = 0 := rfl

omit [DecidableEq A] in
/-- Block-diagonal multiplication reduces to multiplication in each branch. -/
theorem boolBlocks_mul (U V W Z : Matrix A A ℂ) :
    boolBlocks U V * boolBlocks W Z = boolBlocks (U * W) (V * Z) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [boolBlocks, Matrix.mul_apply, Fintype.sum_prod_type]

end Matrix
