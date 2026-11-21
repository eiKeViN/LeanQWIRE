/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.QASM.Syntax
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Closed OpenQASM parameter expressions -/

@[expose] public section

namespace LeanQWIRE.QASM.Syntax.Expr

/-- Whether a parameter expression has no unbound symbolic identifiers. -/
def closed : Syntax.Expr → Bool
  | .variable _ => false
  | .binary _ a b => a.closed && b.closed
  | .unary _ a => a.closed
  | _ => true

/-- Real meaning of exact and symbolic parameter arithmetic. -/
noncomputable def eval (environment : String → ℝ) : Syntax.Expr → ℝ
  | .rational q => q
  | .natural n => n
  | .pi => Real.pi
  | .variable name => environment name
  | .binary op a b =>
    let x := a.eval environment
    let y := b.eval environment
    match op with
    | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y | .pow => Real.rpow x y
  | .unary op a =>
    let x := a.eval environment
    match op with
    | .sin => Real.sin x | .cos => Real.cos x | .tan => Real.tan x
    | .exp => Real.exp x | .ln => Real.log x | .sqrt => Real.sqrt x | .neg => -x

/-- A sufficient real-domain certificate for parameter evaluation. Division excludes zero;
logarithms and real powers use positive inputs, square roots nonnegative inputs, and tangent
excludes its poles. Positive-base powers deliberately give a conservative domain contract. -/
def Defined (environment : String → ℝ) : Syntax.Expr → Prop
  | .binary .div left right =>
    left.Defined environment ∧ right.Defined environment ∧ right.eval environment ≠ 0
  | .binary .pow left right =>
    left.Defined environment ∧ right.Defined environment ∧ 0 < left.eval environment
  | .binary _ left right => left.Defined environment ∧ right.Defined environment
  | .unary .ln value => value.Defined environment ∧ 0 < value.eval environment
  | .unary .sqrt value => value.Defined environment ∧ 0 ≤ value.eval environment
  | .unary .tan value => value.Defined environment ∧ Real.cos (value.eval environment) ≠ 0
  | .unary _ value => value.Defined environment
  | _ => True

/-- Standard pi fractions have a certified domain exactly when their natural denominator is nonzero. -/
theorem defined_pi_div (denominator : Nat) (nonzero : denominator ≠ 0)
    (environment : String → ℝ) :
    (Syntax.Expr.binary .div .pi (.natural denominator)).Defined environment := by
  simp only [Defined, eval, true_and]
  exact Nat.cast_ne_zero.mpr nonzero

/-- Lean's totalized division-by-zero convention cannot be used as an exported phase parameter. -/
theorem not_defined_div_zero (numerator : Syntax.Expr) (environment : String → ℝ) :
    ¬ (Syntax.Expr.binary .div numerator (.natural 0)).Defined environment := by
  simp [Defined, eval]

/-- Logarithm of zero is similarly excluded before phase serialization. -/
theorem not_defined_log_zero (environment : String → ℝ) :
    ¬ (Syntax.Expr.unary .ln (.natural 0)).Defined environment := by
  simp [Defined, eval]

/-- Closed expression evaluation is independent of a symbolic environment. -/
theorem eval_closed (expression : Syntax.Expr) (h : expression.closed = true)
    (left right : String → ℝ) : expression.eval left = expression.eval right := by
  induction expression with
  | rational => rfl
  | natural => rfl
  | pi => rfl
  | «variable» => simp [closed] at h
  | binary op a b iha ihb =>
    simp only [closed, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]
  | unary op a ih => simp only [closed] at h; simp only [eval, ih h]

end LeanQWIRE.QASM.Syntax.Expr
