/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Tensor.Laws

/-!
# Composition as contraction

A sequential connection can be evaluated as a parallel product followed by contraction
of the common ordered boundary. The output blocks are reordered explicitly. This is the
native-index counterpart of TensorRocq's `compose_to_stack`/join operations.
-/

@[expose] public section

namespace TensorLean.Tensor

variable {A R : Type*} {n m k p : ℕ}

/-- Closing the shared ports of a reordered stack gives ordinary composition, with raw
enumeration multiplicities retained on both sides. -/
theorem compose_eq_contract_stack [Semiring R] (d : Domain A)
    (f : Tensor A R n m) (g : Tensor A R m k) :
    compose d f g = contract d (fun v w =>
      stack f g v (append (right w) (left w))) := by
  funext v w
  simp only [compose, contract, stack, left_append, right_append]

end TensorLean.Tensor
