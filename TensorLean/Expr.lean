/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Expr.Syntax
public import TensorLean.Expr.Eval
public import TensorLean.Expr.Normalize
public import TensorLean.Expr.Delta
public import TensorLean.Expr.Constraints
public import TensorLean.Expr.Tensor

/-!
# Tensor expressions

Scoped symbolic tensors, capture-free variable substitutions, verified prenex tensor-list
normalization, local delta contraction and interpretation on native tensor boundaries.
-/
