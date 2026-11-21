/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Prod

/-! # Wire shapes and their finite computational bases -/

@[expose] public section

namespace LeanQWIRE

/-- QWIRE wire shapes distinguish classical bits from qubits. -/
inductive Wire where
  | unit
  | bit
  | qubit
  | tensor (left right : Wire)
  deriving DecidableEq, Repr

/-- Basis indices, with explicit product association and genuine finite dimensions. -/
abbrev Wire.Basis : Wire → Type
  | .unit => Unit
  | .bit => Bool
  | .qubit => Bool
  | .tensor a b => a.Basis × b.Basis

instance Wire.basisFintype : (w : Wire) → Fintype w.Basis
  | .unit => inferInstance
  | .bit => inferInstance
  | .qubit => inferInstance
  | .tensor a b =>
    letI := basisFintype a
    letI := basisFintype b
    inferInstance

instance Wire.basisDecidableEq : (w : Wire) → DecidableEq w.Basis
  | .unit => inferInstance
  | .bit => inferInstance
  | .qubit => inferInstance
  | .tensor a b =>
    letI := basisDecidableEq a
    letI := basisDecidableEq b
    inferInstance

/-- Only purely quantum shapes admit unrestricted unitary gates. -/
def Wire.IsQuantum : Wire → Prop
  | .unit => True
  | .bit => False
  | .qubit => True
  | .tensor a b => a.IsQuantum ∧ b.IsQuantum

end LeanQWIRE
