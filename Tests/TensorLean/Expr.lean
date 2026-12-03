/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Expr

/-!
# Scoped-expression consumers

These examples exercise the public expression API on sparse domains of an infinite carrier.
They distinguish hygienic substitution, raw multiplicities, empty sums and actual automatic
contraction after prenex normalization. Independent numeric examples live in `Consumers`.
-/

open TensorLean

namespace TensorLean.Tests.Expressions

private def sparse : Domain Nat := ⟨[2, 5]⟩

private def score : Unit → List Nat → List Nat → Nat :=
  fun _ xs ys => xs.sum + 10 * ys.sum

private def value (a : Nat) : Var Unit 0 → Nat
  | .free _ => a
  | .bound i => Fin.elim0 i

/-- Free-to-bound substitution under an inner sum retains the fresh variable and shifts
references to the original surrounding binder. -/
private def inner : Expr Unit Unit 1 :=
  .sum (.atom () [.bound 0, .bound 1] [.free ()])

private def intoOuter : Var Unit 1 → Var Unit 1
  | .free _ => .bound 0
  | .bound i => .bound i

example : inner.rename intoOuter =
    .sum (.atom () [.bound 0, .bound 1] [.bound 1]) := rfl

/-- The renaming API composes beneath a real binder, without unfolding its implementation. -/
example : (inner.rename intoOuter).rename intoOuter =
    inner.rename (intoOuter ∘ intoOuter) := Expr.rename_comp _ _ _

/-- A binder-constrained network with products on both sides of a contraction. -/
private def network : Expr Unit Unit 0 :=
  .sum (.mul (.mul (.delta (.bound 0) (.free ()))
      (.atom () [.bound 0] [])) (.atom () [.free ()] []))

private def reduced : Expr Unit Unit 0 := network.normalize.toExpr.simplifySupported

/-- Prenex normalization exposes the delta, and automatic supported simplification
actually removes its binder. -/
example : reduced.sumCount = 0 := by decide

example : network.sumCount = 1 := rfl
example : network.normalize.binders = 1 := by decide
example : network.normalize.factorsCount = 3 := by decide

example : network.eval sparse score (value 2) = 4 := by decide
example : reduced.eval sparse score (value 2) = 4 := by decide

/-- The concrete normalization/contraction pipeline is justified by universal preservation
lemmas rather than by its finite evaluation alone. -/
example : reduced.eval sparse score (value 2) = network.eval sparse score (value 2) := by
  have h : sparse.WellFormed := by
    unfold Domain.WellFormed sparse
    decide
  have hv : ∀ x, sparse.Supported (value 2 x) := by
    intro x
    cases x with
    | free _ => simp [Domain.Supported, sparse, value]
    | bound i => exact Fin.elim0 i
  unfold reduced
  rw [Expr.eval_simplifySupported sparse h score _ _ hv,
    Expr.Normal.eval_toExpr, Expr.eval_normalize]

/-- Reflexive delta simplification retains the summation binder and its scalar. -/
private def loop : Expr Unit Unit 0 := .sum (.delta (.bound 0) (.bound 0))

example : loop.simplifySupported.sumCount = 1 := by decide
example : loop.simplifySupported.eval sparse score (value 2) = 2 := by decide

/-- Empty selected support remains a legitimate domain and gives zero for a loop. -/
example : loop.simplifySupported.eval (⟨[]⟩ : Domain Nat) score (value 2) = 0 := by decide

/-- Raw multiplicity survives recursive simplification. -/
example : loop.simplifySupported.eval (⟨[2, 2, 2]⟩ : Domain Nat) score (value 2) = 3 :=
  by decide

private def constrained : Expr Unit Unit 0 :=
  .sum (.mul (.delta (.bound 0) (.free ())) .one)

/-- Support is essential: unrestricted contraction would change zero to one. -/
example : constrained.eval sparse score (value 7) = 0 := by decide
example : constrained.simplifySupported.eval sparse score (value 7) = 1 := by decide

/-- Duplicate-freedom is independently essential. -/
example : constrained.eval (⟨[2, 2]⟩ : Domain Nat) score (value 2) = 2 := by decide
example : constrained.simplifySupported.eval (⟨[2, 2]⟩ : Domain Nat) score (value 2) = 1 :=
  by decide

end TensorLean.Tests.Expressions
