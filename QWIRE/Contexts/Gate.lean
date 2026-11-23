/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Contexts.Types
public import QWIRE.Contexts.ControlledUnitary
public import ForPhyslib.QuantumInfo.Channels.MatrixMap
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ForPhyslib.QuantumInfo.States.Pure.Qubit

/-! # Primitive gates and safe/assertion semantics -/

@[expose] public section

namespace QWIRE

/-- Safe assertions discard; asserted semantics postselects the claimed outcome. -/
inductive Mode where
  | safe
  | asserted
  deriving DecidableEq, Repr

/-- Typed primitive gates. A bit and a qubit have equal basis dimension but different syntax. -/
inductive Gate : Wire → Wire → Type where
  | unitary {w : Wire} (quantum : w.IsQuantum) (U : Matrix.unitaryGroup w.Basis ℂ) : Gate w w
  | permute {w : Wire} (quantum : w.IsQuantum) (e : Equiv.Perm w.Basis) : Gate w w
  | bitControl {w : Wire} (quantum : w.IsQuantum) (U : Matrix.unitaryGroup w.Basis ℂ) :
      Gate (.tensor .bit w) (.tensor .bit w)
  | controlledUnitary {w : Wire} (gate : ControlledUnitary w) : Gate w w
  | init (value : Bool) : Gate .unit .qubit
  | new (value : Bool) : Gate .unit .bit
  | notBit : Gate .bit .bit
  | measure : Gate .qubit .bit
  | discard : Gate .bit .unit
  | assert (value : Bool) : Gate .qubit .unit

/-- Whether a primitive gate makes no ancilla assertion. -/
def Gate.AssertionFree : {a b : Wire} → Gate a b → Prop
  | _, _, .assert _ => False
  | _, _, _ => True

/-- Linear semantics on unnormalized density matrices, using Physlib's matrix maps. -/
noncomputable def Gate.denote (mode : Mode) : {a b : Wire} → Gate a b →
    MatrixMap a.Basis b.Basis ℂ
  | _, _, .unitary _ U => MatrixMap.conj U.val
  | _, _, .permute _ e => MatrixMap.submatrix ℂ e.symm
  | _, _, .bitControl _ U => MatrixMap.conj (Qubit.booleanControllize U).val
  | _, _, .controlledUnitary u => MatrixMap.conj u.matrix.val
  | _, _, .init b => MatrixMap.prepareBasis b
  | _, _, .new b => MatrixMap.prepareBasis b
  | _, _, .notBit => MatrixMap.submatrix ℂ Bool.not
  | _, _, .measure => MatrixMap.measureBasis
  | _, _, .discard => MatrixMap.traceToUnit
  | _, _, .assert b => match mode with
    | .safe => MatrixMap.traceToUnit
    | .asserted => MatrixMap.submatrix ℂ (fun _ : Unit => b)

/-- Both semantics agree on every gate that makes no assertion. -/
theorem Gate.denote_eq_of_assertionFree {a b : Wire} (g : Gate a b)
    (h : g.AssertionFree) : g.denote .safe = g.denote .asserted := by
  cases g <;> simp_all [AssertionFree, denote]

end QWIRE
