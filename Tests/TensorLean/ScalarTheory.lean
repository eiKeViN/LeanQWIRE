/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Theory.Scalar
import Mathlib.Data.ZMod.Defs

/-!
# Scalar theory consumers

These regressions distinguish generated scalar equivalence from literal polynomial equality,
exercise the source-list bridge and instantiate a non-exact native coefficient congruence.
-/

noncomputable section

namespace TensorLean.Tests.ScalarTheory

open TensorLean.ScalarTheory

/-- Normalization combines repeated monomials, while preserving their coefficients. -/
example : ofRaw ([(2, [true]), (3, [true])] : Raw Bool ℕ) =
    monomial 5 [true] := by
  simpa using ofRaw_merge (2 : ℕ) 3 [true] []

/-- Repeated variables and repeated summands both contribute to evaluation. -/
example : evaluator (RingHom.id ℕ) (fun _ : Bool => 2)
    (ofRaw [(3, [true, true]), (3, [true, true])]) = 24 := by
  rw [evaluator_ofRaw]
  decide

/-- Cartesian-product multiplication is transported to native polynomial multiplication. -/
example (xs ys : Raw Bool ℕ) : ofRaw (mulRaw xs ys) = ofRaw xs * ofRaw ys :=
  ofRaw_mulRaw xs ys

/-- Monomial permutation does not require deciding variable or coefficient equality. -/
example {X R : Type*} [CommSemiring R] (r : R) (x y : X) :
    monomial r [x, y] = monomial r [y, x] :=
  monomial_perm r (List.Perm.swap y x [])

private def idempotentEquation (p q : Polynomial Unit ℕ) : Prop :=
  p = MvPolynomial.X () * MvPolynomial.X () ∧ q = MvPolynomial.X ()

/-- A supplied equation holds even when its two polynomials are literally different. -/
example : generated idempotentEquation
    (MvPolynomial.X () * MvPolynomial.X ()) (MvPolynomial.X ()) :=
  of_equation ⟨rfl, rfl⟩

/-- The preceding equation is an actual extra equation, not a polynomial identity. -/
example : (MvPolynomial.X () * MvPolynomial.X () : Polynomial Unit ℕ) ≠
    MvPolynomial.X () := by
  intro h
  have hh := congrArg (evaluator (RingHom.id ℕ) (fun _ : Unit => 2)) h
  simp only [map_mul, MvPolynomial.eval₂Hom_X'] at hh
  contradiction

private theorem atOne_sound (p q : Polynomial Unit ℕ) (h : idempotentEquation p q) :
    evaluator (RingHom.id ℕ) (fun _ : Unit => 1) p =
      evaluator (RingHom.id ℕ) (fun _ : Unit => 1) q := by
  rcases h with ⟨rfl, rfl⟩
  simp

/-- Sound interpretations respect consequences of equations in arbitrary scalar contexts. -/
example {p q : Polynomial Unit ℕ} (h : generated idempotentEquation p q) (r : Polynomial Unit ℕ) :
    evaluator (RingHom.id ℕ) (fun _ : Unit => 1) (p * r + 1) =
      evaluator (RingHom.id ℕ) (fun _ : Unit => 1) (q * r + 1) := by
  exact generated_sound _ atOne_sound
    ((generated idempotentEquation).add ((generated idempotentEquation).mul h
      ((generated idempotentEquation).refl r)) ((generated idempotentEquation).refl 1))

/-- The constructed quotient carries the declared rule as literal equality of classes. -/
example : (generated idempotentEquation).mk'
    (MvPolynomial.X () * MvPolynomial.X ()) =
      (generated idempotentEquation).mk' (MvPolynomial.X ()) :=
  (quotient_eq_iff _ _ _).mpr (of_equation ⟨rfl, rfl⟩)

/-- Interpretation really factors through the quotient; a representative is not required. -/
example (p : Polynomial Unit ℕ) :
    lift idempotentEquation (evaluator (RingHom.id ℕ) (fun _ : Unit => 1)) atOne_sound
      ((generated idempotentEquation).mk' p) =
        evaluator (RingHom.id ℕ) (fun _ : Unit => 1) p :=
  lift_mk _ _ _ p

private def coefficientParity : RingCon ℕ := RingCon.ker (Nat.castRingHom (ZMod 2))

/-- Source coefficient relations are allowed to identify distinct carrier values. -/
example : (2 : ℕ) ≠ 0 ∧ coefficientParity 2 0 := by
  constructor
  · decide
  · change (2 : ZMod 2) = 0
    decide

/-- Such a relation is preserved by the free-scalar bridge, via native quotient coefficients. -/
example :
    ofRaw (mapCoefficients coefficientParity.mk' ([(2, [true, true])] : Raw Bool ℕ)) =
      ofRaw (mapCoefficients coefficientParity.mk' ([(0, [true, true])] : Raw Bool ℕ)) := by
  apply ofRaw_coefficients_congr
  have h : coefficientParity 2 0 := by
    change (2 : ZMod 2) = 0
    decide
  exact List.Forall₂.cons ⟨h, List.Perm.refl _⟩ List.Forall₂.nil

end TensorLean.Tests.ScalarTheory
