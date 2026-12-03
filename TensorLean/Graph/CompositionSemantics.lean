/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.ContractionSemantics

/-!
# Sequential graph interpretation

Sequential composition is a disjoint product with its common ordered boundary contracted.
The contraction theorem therefore supplies its universal tensor interpretation, including
repeated interface vertices and closed components created by gluing.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G A R V W E F : Type*} {n m k : ℕ}

/-- Sequential graph gluing interprets as tensor composition on a well-formed domain. -/
theorem toTensor_compose [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype E] [Fintype F] [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (g : Hypergraph G V E n m) (h : Hypergraph G W F m k) :
    (compose g h).toTensor d I = Tensor.compose d (g.toTensor d I) (h.toTensor d I) := by
  change (contract (composeOpen g h)).toTensor d I =
    Tensor.compose d (g.toTensor d I) (h.toTensor d I)
  rw [toTensor_contract d hd]
  funext v w
  simp only [Tensor.contract, Tensor.compose, toTensor_composeOpen,
    Tensor.left_append, Tensor.right_append]

end TensorLean.Hypergraph
