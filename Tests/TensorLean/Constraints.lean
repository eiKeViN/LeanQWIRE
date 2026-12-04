/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Expr.Constraints
import TensorLean.Tactic.Expr

/-!
# Arbitrary-position delta-constraint consumers

The examples exercise stable factor discovery, reversed deltas, capture-free nested
contraction and the domain/support premises. Numeric discriminators supplement universal
preservation proofs; the tactic compares symbolic expressions rather than tensor entries.
-/

namespace TensorLean.Tests.Constraints

open TensorLean

private def middle : Expr Nat Unit 0 :=
  .sum (.mul (.atom 7 [.bound 0] [])
    (.mul (.delta (.free ()) (.bound 0)) (.atom 8 [] [.bound 0])))

private def last : Expr Nat Unit 0 :=
  .sum (.mul (.mul (.atom 7 [.bound 0] []) (.atom 8 [] [.bound 0]))
    (.delta (.bound 0) (.free ())))

private def reduced : Expr Nat Unit 0 :=
  .mul (.atom 7 [.free ()] []) (.atom 8 [] [.free ()])

example : middle.simplifyConstraints = reduced := rfl
example : last.simplifyConstraints = reduced := rfl
example : middle.normalize.toExpr.simplifySupported.sumCount = 1 := by decide
example : middle.simplifyConstraints.sumCount = 0 := rfl

/-- The remaining factor order is preserved; the middle delta alone is removed. -/
example : Expr.findConstraint
    ([.atom 7 [.bound 0] [], .delta (.free ()) (.bound 0), .atom 8 [] [.bound 0]] :
      List (Expr.Factor Nat Unit 1)) =
    some (.free (), [.atom 7 [.bound 0] [], .atom 8 [] [.bound 0]]) := rfl

private def nested : Expr Nat Unit 0 :=
  .sum (.sum (.mul (.atom 7 [.bound 0, .bound 1] [])
    (.mul (.delta (.bound 0) (.bound 1)) (.delta (.bound 1) (.free ())))))

/-- After inner substitution the outer constraint becomes visible and is contracted too. -/
example : nested.simplifyConstraints = .atom 7 [.free (), .free ()] [] := rfl
example : nested.simplifyConstraints.sumCount = 0 := rfl

private def loop : Expr Nat Unit 0 := .sum (.delta (.bound 0) (.bound 0))

example : loop.simplifyConstraints = .sum .one := rfl
example : loop.simplifyConstraints.sumCount = 1 := rfl

/-- An unconstrained inner binder is retained, so this pass does not claim completeness. -/
private def retainedInner : Expr Nat Unit 0 :=
  .sum (.sum (.mul (.delta (.bound 1) (.free ())) (.atom 7 [.bound 0] [])))

example : retainedInner.simplifyConstraints.sumCount = 2 := rfl

private def sparse : Domain Nat := ⟨[2, 5]⟩

private def value (a : Nat) : Var Unit 0 → Nat
  | .free _ => a
  | .bound i => Fin.elim0 i

private def score : Nat → List Nat → List Nat → Nat := fun _ xs ys => xs.sum + ys.sum

example : middle.eval sparse score (value 2) = 4 := by decide
example : middle.simplifyConstraints.eval sparse score (value 2) = 4 := by decide
example : loop.simplifyConstraints.eval sparse score (value 2) = 2 := by decide
example : loop.simplifyConstraints.eval (⟨[]⟩ : Domain Nat) score (value 2) = 0 := by decide
example : loop.simplifyConstraints.eval (⟨[2, 2, 2]⟩ : Domain Nat) score (value 2) = 3 := by decide

/-- Duplicate-freedom cannot be dropped: the delta still matches each repeated entry. -/
example : middle.eval (⟨[2, 2]⟩ : Domain Nat) score (value 2) = 8 := by decide
example : middle.simplifyConstraints.eval (⟨[2, 2]⟩ : Domain Nat) score (value 2) = 4 := by
  decide

/-- Support cannot be dropped independently of duplicate-freedom. -/
example : middle.eval sparse score (value 7) = 0 := by decide
example : middle.simplifyConstraints.eval sparse score (value 7) = 49 := by decide

/-- The actual algorithm is justified for arbitrary labels, interpretations and scalars. -/
example {G F A R : Type*} [DecidableEq F] [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    {n : Nat} (e : Expr G F n) (ρ : Var F n → A) (hρ : ∀ x, d.Supported (ρ x)) :
    e.simplifyConstraints.eval d I ρ = e.eval d I ρ :=
  Expr.eval_simplifyConstraints d hd I e ρ hρ

/-- No DecidableEq on opaque tensor labels, and no decision procedure on scalars. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (g h : G) (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (ρ : Var Unit 0 → A)
    (hρ : ∀ x, d.Supported (ρ x)) :
    (Expr.sum (.mul (.atom g [.bound 0] [])
      (.mul (.delta (.free ()) (.bound 0)) (.atom h [] [.bound 0])))).eval d I ρ =
    (Expr.mul (.atom g [.free ()] []) (.atom h [] [.free ()])).eval d I ρ := by
  tensor_expr

/-- An arbitrary unsupported scalar equation cannot be closed by cleanup. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (g h : G) (d : Domain A) (_hd : d.WellFormed)
    (I : G → List A → List A → R) (ρ : Var Unit 0 → A)
    (_hρ : ∀ x, d.Supported (ρ x))
    (hEq : (Expr.atom g [] [] : Expr G Unit 0).eval d I ρ =
      (Expr.atom h [] [] : Expr G Unit 0).eval d I ρ) :
    (Expr.atom g [] [] : Expr G Unit 0).eval d I ρ =
      (Expr.atom h [] [] : Expr G Unit 0).eval d I ρ := by
  -- The given equation closes the original goal, but symbolic cleanup alone cannot.
  fail_if_success (clear hEq; tensor_expr)
  exact hEq

end TensorLean.Tests.Constraints
