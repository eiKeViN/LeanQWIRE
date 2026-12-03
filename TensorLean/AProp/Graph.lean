/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Syntax
public import TensorLean.Graph.Presentation

/-!
# APROP interpretation as finite incidence graphs

Each syntax constructor produces the corresponding graph operation. Sequential composition
uses actual finite quotient gluing; traversal orders follow both components and remove
repeated quotient classes. The bundle retains vertices that have no incident hyperedge.
-/

@[expose] public section

namespace TensorLean.AProp

variable {G : Type*} {n m k p q : ℕ}

/-- Compute a finite ordered-boundary graph presentation from a typed raw diagram. -/
def toGraph : {n m : ℕ} → AProp G n m → FiniteGraph G n m
  | _, _, .identity n => FiniteGraph.identity n
  | _, _, .swap n m => FiniteGraph.swap n m
  | _, _, .cup n => FiniteGraph.cup n
  | _, _, .cap n => FiniteGraph.cap n
  | _, _, .compose t s => FiniteGraph.compose (toGraph t) (toGraph s)
  | _, _, .stack t s => FiniteGraph.stack (toGraph t) (toGraph s)
  | _, _, .generator g n m => FiniteGraph.generator g n m
  | _, _, .permutation ports => FiniteGraph.permutation ports

@[simp] theorem toGraph_identity (n : ℕ) :
    toGraph (AProp.identity (G := G) n) = FiniteGraph.identity n := rfl

@[simp] theorem toGraph_swap (n m : ℕ) :
    toGraph (AProp.swap (G := G) n m) = FiniteGraph.swap n m := rfl

@[simp] theorem toGraph_cup (n : ℕ) :
    toGraph (AProp.cup (G := G) n) = FiniteGraph.cup n := rfl

@[simp] theorem toGraph_cap (n : ℕ) :
    toGraph (AProp.cap (G := G) n) = FiniteGraph.cap n := rfl

@[simp] theorem toGraph_compose (t : AProp G n m) (s : AProp G m k) :
    toGraph (.compose t s) = FiniteGraph.compose (toGraph t) (toGraph s) := rfl

@[simp] theorem toGraph_stack (t : AProp G n m) (s : AProp G p q) :
    toGraph (.stack t s) = FiniteGraph.stack (toGraph t) (toGraph s) := rfl

@[simp] theorem toGraph_generator (g : G) (n m : ℕ) :
    toGraph (.generator g n m) = FiniteGraph.generator g n m := rfl

@[simp] theorem toGraph_permutation (ports : Fin n ≃ Fin m) :
    toGraph (AProp.permutation (G := G) ports) = FiniteGraph.permutation ports := rfl

end TensorLean.AProp
