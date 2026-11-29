/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.SpiderSemantics

/-! # Red spiders as normalized Hadamard-basis outer products

This explicit Dirac interpretation uses only two product-state amplitudes. The empty product
is one, so the zero-input, zero-output case still contains both contributions.
-/

@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Tensor products of |+⟩ (`false`) or |−⟩ (`true`) amplitudes. -/
noncomputable def xBasisAmplitude (n : Nat) (b : Bool) (x : SQIR.Register n) : ℂ :=
  ∏ q, hadamard (x q) b

@[simp] theorem hadamards_constant_right (n : Nat) (b : Bool) (x : SQIR.Register n) :
    hadamards n x (constant n b) = xBasisAmplitude n b x := rfl

@[simp] theorem hadamards_constant_left (n : Nat) (b : Bool) (x : SQIR.Register n) :
    hadamards n (constant n b) x = xBasisAmplitude n b x := by
  simp only [hadamards, constant, xBasisAmplitude, hadamard_symm]

/-- Explicit normalized red-spider Dirac semantics. -/
noncomputable def xSpiderDirac (n m : Nat) (α : ℝ) : Operator n m := fun y x =>
  xBasisAmplitude m false y * xBasisAmplitude n false x +
    phase α * (xBasisAmplitude m true y * xBasisAmplitude n true x)

theorem xSpiderMatrix_eq_dirac (n m : Nat) (α : ℝ) :
    xSpiderMatrix n m α = xSpiderDirac n m α := by
  classical
  ext y x
  change (∑ j, (hadamards m * zSpiderMatrix n m α) y j * hadamards n j x) = _
  simp_rw [mul_zSpiderMatrix]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hadamards_constant_right, hadamards_constant_left, xSpiderDirac]
  ring

end VyZX
