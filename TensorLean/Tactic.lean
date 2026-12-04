/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tactic.SMC
public import TensorLean.Tactic.Rewrite
public import TensorLean.Tactic.Adapter
public import TensorLean.Tactic.Expr
public import TensorLean.Tactic.Congruence

/-!
# Public TensorLean automation

Structural reasoning, verified syntax cleanup, occurrence-specific rewriting, reflective
client transport and supported tensor-expression constraint cleanup. Core semantics remain
available separately through `TensorLean` without importing this tactic facade.
-/
