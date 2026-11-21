/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Types
public import ForPhyslib.QuantumInfo.States.Pure.Qubit

/-! # Recursive quantum and classical unitary controls

This is the coherent controlled fragment of QWIRE's original unitary grammar, with any verified
single-qubit unitary as a base gate. Both kinds of control use coherent matrix control, including
on inputs outside the classical diagonal invariant.
-/

@[expose] public section

namespace LeanQWIRE

/-- Arbitrary single-qubit gates with recursively nested quantum and classical controls. -/
inductive ControlledUnitary : Wire → Type where
  | qubit (U : Matrix.unitaryGroup Bool ℂ) : ControlledUnitary .qubit
  | ctrl {w} (gate : ControlledUnitary w) : ControlledUnitary (.tensor .qubit w)
  | bitCtrl {w} (gate : ControlledUnitary w) : ControlledUnitary (.tensor .bit w)

/-- A recursively controlled gate is unitary on its entire, possibly mixed, wire shape. -/
def ControlledUnitary.matrix : {w : Wire} → ControlledUnitary w →
    Matrix.unitaryGroup w.Basis ℂ
  | _, .qubit U => U
  | _, .ctrl u => Qubit.booleanControllize u.matrix
  | _, .bitCtrl u => Qubit.booleanControllize u.matrix

/-- Source-level adjoint retains every kind and position of control. -/
def ControlledUnitary.dagger : {w : Wire} → ControlledUnitary w → ControlledUnitary w
  | _, .qubit U => .qubit U⁻¹
  | _, .ctrl u => .ctrl u.dagger
  | _, .bitCtrl u => .bitCtrl u.dagger

/-- Recursive source adjoint is the group inverse of its denotation. -/
@[simp] theorem ControlledUnitary.matrix_dagger {w : Wire} (u : ControlledUnitary w) :
    u.dagger.matrix = u.matrix⁻¹ := by
  induction u with
  | qubit U => rfl
  | ctrl u ih | bitCtrl u ih =>
    simp only [dagger, matrix, ih, Qubit.booleanControllize_inv]

@[simp] theorem ControlledUnitary.dagger_dagger {w : Wire} (u : ControlledUnitary w) :
    u.dagger.dagger = u := by
  induction u with
  | qubit U => simp only [dagger, inv_inv]
  | ctrl u ih => simp only [dagger, ih]
  | bitCtrl u ih => simp only [dagger, ih]

end LeanQWIRE
