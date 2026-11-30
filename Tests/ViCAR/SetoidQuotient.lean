/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Setoids.Quotient
public import Tests.ViCAR.Setoids

/-! # Native quotient interpretations of representative setoid constructions -/

@[expose] public section
noncomputable section

namespace Tests.ViCAR.SetoidQuotient

open CategoryTheory _root_.ViCAR.Setoids _root_.ViCAR.Tests.Setoids

example : quotientFunctor.{0}.Full := inferInstance
example : quotientFunctor.{0}.Faithful := inferInstance
example : quotientFunctor.{0}.IsEquivalence := inferInstance

example : quotientFunctor.map (map zeroMap) = quotientFunctor.map (map twoMap) :=
  congrArg quotientFunctor.map quotient_maps_agree

example (f : Map parity parity) (n : Nat) :
    quotientFunctor.map (map f) (Quotient.mk parity.setoid n) =
      Quotient.mk parity.setoid (f n) := rfl

example : quotientProdEquiv parity parity (Quotient.mk _ ((2 : Nat), (0 : Nat))) =
    (Quotient.mk parity.setoid 0, Quotient.mk parity.setoid 2) :=
  Prod.ext (Quotient.sound rfl) (Quotient.sound rfl)

example (i : Nat) : quotientPiEquiv (fun _ : Nat => parity)
    (Quotient.mk _ (fun _ => (2 : Nat))) i = Quotient.mk parity.setoid 0 := by
  change Quotient.mk parity.setoid (2 : Nat) = Quotient.mk parity.setoid 0
  exact Quotient.sound rfl

example : Subsingleton (quotientType (pi (fun _ : Empty => parity))) := by
  constructor
  intro a b
  apply (quotientPiEquiv (fun _ : Empty => parity)).injective
  funext i
  exact Empty.elim i

example : quotientSigmaEquiv (fun _ : Nat => parity)
    (Quotient.mk _ ⟨7, (2 : Nat)⟩) = ⟨7, Quotient.mk parity.setoid 0⟩ :=
  congrArg (Sigma.mk 7) (Quotient.sound rfl)

/-- Exponential quotient semantics agree with the actual representative function. -/
example (q : quotientType parity) :
    quotientExponentialEquiv parity parity (Quotient.mk _ twoMap) q =
      quotientExponentialEquiv parity parity (Quotient.mk _ zeroMap) q := by
  induction q using Quotient.inductionOn
  change Quotient.mk parity.setoid (2 : Nat) = Quotient.mk parity.setoid 0
  exact Quotient.sound rfl

/-- Native small diagrams now obtain ordinary categorical limits and colimits. -/
example : Limits.HasLimitsOfSize.{0, 0} _root_.ViCAR.Setoids.Cat.{0} := inferInstance
example : Limits.HasColimitsOfSize.{0, 0} _root_.ViCAR.Setoids.Cat.{0} := inferInstance

end Tests.ViCAR.SetoidQuotient
