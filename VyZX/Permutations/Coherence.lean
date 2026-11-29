/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Synthesis
public import VyZX.Permutations.Extraction

/-! # Composition, inversion and cancellation of synthesized wire diagrams

The equations preserve exact scalar factors. General cancellation acts on arbitrary
rectangular diagrams, rather than assuming the other diagrams are permutations.
-/
@[expose] public section
namespace VyZX
open scoped Matrix

theorem wirePermutationMatrix_conjTranspose {n : Nat} (e : Equiv.Perm (Fin n)) :
    (wirePermutationMatrix e)ᴴ = wirePermutationMatrix e⁻¹ := by
  simp only [wirePermutationMatrix, relabel_inv, Matrix.unitaryPerm_inv,
    Matrix.UnitaryGroup.inv_val]
  rfl

theorem wirePermutationMatrix_transpose {n : Nat} (e : Equiv.Perm (Fin n)) :
    (wirePermutationMatrix e)ᵀ = wirePermutationMatrix e⁻¹ := by
  rw [← wirePermutationMatrix_conjTranspose]
  ext x y
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, wirePermutationMatrix_apply]
  split_ifs <;> simp

/-- The product's right factor executes first, matching group composition. -/
theorem ZX.ofPermutation_mul {n : Nat} (e f : Equiv.Perm (Fin n)) :
    (ofPermutation (e * f)).denote =
      ((ofPermutation f).compose (ofPermutation e)).denote := by
  simp only [denote_ofPermutation, denote_compose, wirePermutationMatrix_mul]

theorem ZX.ofPermutation_stack {m n : Nat} (e : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin n)) :
    (ofPermutation (sumPermutation e f)).denote =
      ((ofPermutation e).stack (ofPermutation f)).denote := by
  simp only [denote_ofPermutation, denote_stack, tensor_wirePermutationMatrix]

theorem ZX.ofPermutation_transpose {n : Nat} (e : Equiv.Perm (Fin n)) :
    (ofPermutation e).transpose.denote = (ofPermutation e⁻¹).denote := by
  rw [denote_transpose, denote_ofPermutation, denote_ofPermutation,
    wirePermutationMatrix_transpose]

theorem ZX.ofPermutation_adjoint {n : Nat} (e : Equiv.Perm (Fin n)) :
    (ofPermutation e).adjoint.denote = (ofPermutation e⁻¹).denote := by
  rw [denote_adjoint, denote_ofPermutation, denote_ofPermutation,
    wirePermutationMatrix_conjTranspose]

@[simp] theorem ZX.ofPermutation_inv_compose {n : Nat} (e : Equiv.Perm (Fin n)) :
    ((ofPermutation e⁻¹).compose (ofPermutation e)).denote = 1 := by
  simp only [denote_compose, denote_ofPermutation, ← wirePermutationMatrix_mul,
    mul_inv_cancel, wirePermutationMatrix_one]

@[simp] theorem ZX.ofPermutation_compose_inv {n : Nat} (e : Equiv.Perm (Fin n)) :
    ((ofPermutation e).compose (ofPermutation e⁻¹)).denote = 1 := by
  simp only [denote_compose, denote_ofPermutation, ← wirePermutationMatrix_mul,
    inv_mul_cancel, wirePermutationMatrix_one]

/-- Cancellation after arbitrary rectangular maps retains their full amplitude semantics. -/
theorem ZX.permutation_post_cancel {n m : Nat} (e : Equiv.Perm (Fin m)) (d d' : ZX n m) :
    (d.compose (ofPermutation e)).denote = (d'.compose (ofPermutation e)).denote ↔
      d.denote = d'.denote := by
  constructor
  · intro h
    have hh := congrArg (fun A => wirePermutationMatrix e⁻¹ * A) h
    simpa only [denote_compose, denote_ofPermutation, ← Matrix.mul_assoc,
      ← wirePermutationMatrix_mul, inv_mul_cancel, wirePermutationMatrix_one,
      Matrix.one_mul] using hh
  · intro h
    simp only [denote_compose, h]

/-- The same cancellation law before arbitrary rectangular maps. -/
theorem ZX.permutation_pre_cancel {n m : Nat} (e : Equiv.Perm (Fin n)) (d d' : ZX n m) :
    ((ofPermutation e).compose d).denote = ((ofPermutation e).compose d').denote ↔
      d.denote = d'.denote := by
  constructor
  · intro h
    have hh := congrArg (fun A => A * wirePermutationMatrix e⁻¹) h
    simpa only [denote_compose, denote_ofPermutation, Matrix.mul_assoc,
      ← wirePermutationMatrix_mul, mul_inv_cancel, wirePermutationMatrix_one,
      Matrix.mul_one] using hh
  · intro h
    simp only [denote_compose, h]

end VyZX
