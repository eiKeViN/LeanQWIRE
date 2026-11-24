/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Syntax
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Finite logical-to-physical layouts

A layout and its inverse are one finite equivalence. Register rotations and
reversal alter this equivalence without emitting physical permutation gates.
-/

@[expose] public section
namespace VQO.OQASM

variable {r : Nat} {sizes : Fin r → Nat}

/-- The number of physical qubits in a finite source register schema. -/
def width (sizes : Fin r → Nat) : Nat := ∑ x, sizes x

abbrev Layout (sizes : Fin r → Nat) := Pos sizes ≃ Fin (width sizes)

namespace Layout

/-- The executable contiguous placement of the dependent source registers. -/
def canonical (sizes : Fin r → Nat) : Layout sizes := finSigmaFinEquiv

/-- Extend a permutation on one register by the identity on every other register. -/
def onRegister (sizes : Fin r → Nat) (x : Fin r)
    (p : Equiv.Perm (Fin (sizes x))) : Equiv.Perm (Pos sizes) :=
  Equiv.sigmaCongrRight fun y => if h : y = x then h ▸ p else Equiv.refl _

@[simp] theorem onRegister_same (x : Fin r) (p : Equiv.Perm (Fin (sizes x)))
    (i : Fin (sizes x)) : onRegister sizes x p ⟨x,i⟩ = ⟨x,p i⟩ := by
  simp [onRegister]

@[simp] theorem onRegister_other (x y : Fin r) (p : Equiv.Perm (Fin (sizes x)))
    (h : y ≠ x) (i : Fin (sizes y)) : onRegister sizes x p ⟨y,i⟩ = ⟨y,i⟩ := by
  simp [onRegister, h]

/-- Pullback of source positions for a source left rotation. -/
def leftPositions (sizes : Fin r → Nat) (x : Fin r) : Equiv.Perm (Pos sizes) :=
  onRegister sizes x (finRotate (sizes x)).symm

/-- Pullback of source positions for a source right rotation. -/
def rightPositions (sizes : Fin r → Nat) (x : Fin r) : Equiv.Perm (Pos sizes) :=
  onRegister sizes x (finRotate (sizes x))

/-- Pullback of source positions for a source reversal. -/
def reversePositions (sizes : Fin r → Nat) (x : Fin r) : Equiv.Perm (Pos sizes) :=
  onRegister sizes x Fin.revPerm

/-- Track a source-state pullback in the logical-to-physical placement. -/
def reindex (L : Layout sizes) (π : Equiv.Perm (Pos sizes)) : Layout sizes := π.trans L

def lshift (L : Layout sizes) (x : Fin r) : Layout sizes :=
  L.reindex (leftPositions sizes x)

def rshift (L : Layout sizes) (x : Fin r) : Layout sizes :=
  L.reindex (rightPositions sizes x)

def rev (L : Layout sizes) (x : Fin r) : Layout sizes :=
  L.reindex (reversePositions sizes x)

@[simp] theorem reindex_apply (L : Layout sizes) (π : Equiv.Perm (Pos sizes)) (p : Pos sizes) :
    L.reindex π p = L (π p) := rfl

@[simp] theorem reindex_symm_apply (L : Layout sizes) (π : Equiv.Perm (Pos sizes))
    (q : Fin (width sizes)) : (L.reindex π).symm q = π.symm (L.symm q) := rfl

@[simp] theorem left_right (x : Fin r) :
    (leftPositions sizes x).trans (rightPositions sizes x) = Equiv.refl _ := by
  apply Equiv.ext
  rintro ⟨y,i⟩
  by_cases h : y = x
  · subst y; simp only [leftPositions, rightPositions, Equiv.trans_apply, onRegister_same, Equiv.apply_symm_apply, Equiv.refl_apply]
  · simp [leftPositions, rightPositions, h]

@[simp] theorem right_left (x : Fin r) :
    (rightPositions sizes x).trans (leftPositions sizes x) = Equiv.refl _ := by
  apply Equiv.ext
  rintro ⟨y,i⟩
  by_cases h : y = x
  · subst y; simp only [leftPositions, rightPositions, Equiv.trans_apply, onRegister_same, Equiv.symm_apply_apply, Equiv.refl_apply]
  · simp [leftPositions, rightPositions, h]

@[simp] theorem reverse_reverse (x : Fin r) :
    (reversePositions sizes x).trans (reversePositions sizes x) = Equiv.refl _ := by
  apply Equiv.ext
  rintro ⟨y,i⟩
  by_cases h : y = x
  · subst y; simp [reversePositions, Fin.revPerm]
  · simp [reversePositions, h]

@[simp] theorem lshift_rshift (L : Layout sizes) (x : Fin r) :
    (L.lshift x).rshift x = L := by
  apply Equiv.ext
  intro p
  have h := congrArg (fun e : Equiv.Perm (Pos sizes) => e p) (right_left (sizes := sizes) x)
  exact congrArg L h

@[simp] theorem rshift_lshift (L : Layout sizes) (x : Fin r) :
    (L.rshift x).lshift x = L := by
  apply Equiv.ext
  intro p
  have h := congrArg (fun e : Equiv.Perm (Pos sizes) => e p) (left_right (sizes := sizes) x)
  exact congrArg L h

@[simp] theorem rev_rev (L : Layout sizes) (x : Fin r) : (L.rev x).rev x = L := by
  apply Equiv.ext
  intro p
  have h := congrArg (fun e : Equiv.Perm (Pos sizes) => e p) (reverse_reverse (sizes := sizes) x)
  exact congrArg L h

/-- The actual physical coordinates of an entire logical register. -/
def register (L : Layout sizes) (x : Fin r) : Fin (sizes x) ↪ Fin (width sizes) :=
  ⟨fun i => L ⟨x,i⟩, fun _i _j h => eq_of_heq (Sigma.mk.inj_iff.mp (L.injective h)).2⟩

@[simp] theorem register_apply (L : Layout sizes) (x : Fin r) (i : Fin (sizes x)) :
    L.register x i = L ⟨x,i⟩ := rfl

end Layout
end VQO.OQASM
