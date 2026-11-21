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

/-- Structural wiring preserves the kind of every wire, not merely the total dimension. -/
inductive WireIso : Wire → Wire → Type where
  | id (w : Wire) : WireIso w w
  | symm {a b} (e : WireIso a b) : WireIso b a
  | trans {a b c} (e : WireIso a b) (f : WireIso b c) : WireIso a c
  | tensor {a b c d} (e : WireIso a b) (f : WireIso c d) :
      WireIso (.tensor a c) (.tensor b d)
  | swap (a b : Wire) : WireIso (.tensor a b) (.tensor b a)
  | assoc (a b c : Wire) : WireIso (.tensor (.tensor a b) c) (.tensor a (.tensor b c))
  | unitLeft (a : Wire) : WireIso (.tensor .unit a) a
  | unitRight (a : Wire) : WireIso (.tensor a .unit) a

/-- The finite basis equivalence induced by structural wiring. -/
def WireIso.basis : {a b : Wire} → WireIso a b → (a.Basis ≃ b.Basis)
  | _, _, .id _ => Equiv.refl _
  | _, _, .symm e => e.basis.symm
  | _, _, .trans e f => e.basis.trans f.basis
  | _, _, .tensor e f => Equiv.prodCongr e.basis f.basis
  | _, _, .swap _ _ => Equiv.prodComm _ _
  | _, _, .assoc _ _ _ => Equiv.prodAssoc _ _ _
  | _, _, .unitLeft _ =>
    { toFun := Prod.snd, invFun := fun x => ((), x)
      left_inv := by rintro ⟨⟨⟩, x⟩; rfl
      right_inv := fun _ => rfl }
  | _, _, .unitRight _ =>
    { toFun := Prod.fst, invFun := fun x => (x, ())
      left_inv := by rintro ⟨x, ⟨⟩⟩; rfl
      right_inv := fun _ => rfl }

end LeanQWIRE
