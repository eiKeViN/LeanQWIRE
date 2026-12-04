/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Expr.Constraints
public meta import Lean.Elab.Tactic.Basic

/-!
# Symbolic tensor-expression cleanup

`tensor_expr` compares the cleaned syntax of two expressions and discharges the domain and
valuation premises from the local context. Its proof uses universal preservation lemmas;
neither generator-label equality nor executable equality of interpreted scalar values is
required. Expressions outside the supported simplification fragment fail without a proof.
-/

open Lean Elab Tactic

/-- Prove an expression-evaluation equation by supported symbolic constraint cleanup.
The local context must contain duplicate-freedom and support for the surrounding valuation. -/
macro "tensor_expr" : tactic =>
  `(tactic| (apply TensorLean.Expr.eval_eq_of_simplifyConstraints_eq <;>
    first | assumption | rfl))
