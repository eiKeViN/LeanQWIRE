/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Graph
public import TensorLean.AProp.Semantics

/-!
# Agreement between graph and direct APROP interpretation

The graph assignment sum and the direct tensor interpretation agree on selected external
boundary values. A duplicate-free selected domain is required: quotient gluing identifies
vertices, while raw selected-domain contraction can retain repeated enumeration weights.
-/

@[expose] public section

namespace TensorLean.AProp

variable {G A R : Type*} {n m : ℕ} [DecidableEq A] [CommSemiring R]

/-- The actual finite graph interpretation preserves direct tensor semantics on supported
boundaries of a duplicate-free selected domain. -/
theorem toGraph_toTensor (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (t : AProp G n m) :
    Tensor.EqOn d (t.toGraph.toTensor d I) (eval d I t) := by
  induction t with
  | identity n => exact Hypergraph.toTensor_identity d hd I n
  | swap n m => exact Hypergraph.toTensor_swap d hd I n m
  | cup n => exact Hypergraph.toTensor_cup d hd I n
  | cap n => exact Hypergraph.toTensor_cap d hd I n
  | compose t s ht hs =>
      rw [toGraph_compose, FiniteGraph.toTensor_compose d hd, eval_compose]
      exact Tensor.compose_congr ht hs
  | stack t s ht hs =>
      rw [toGraph_stack, FiniteGraph.toTensor_stack, eval_stack]
      exact Tensor.stack_congr ht hs
  | generator g n m => exact FiniteGraph.toTensor_generator d hd I g n m
  | permutation ports => exact Hypergraph.toTensor_permutation d hd I ports

end TensorLean.AProp
