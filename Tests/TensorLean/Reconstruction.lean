/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean

/-!
# Reconstruction consumers

Candidates are generated from independently supplied incidence graphs. Certificates must
then account for all vertices, edge labels and ordered ports. Failed extraction does not
assert that no typed term exists.
-/

namespace TensorLean.Tests.Reconstruction

open TensorLean TensorLean.Hypergraph

private def serialGraph : Hypergraph Nat (Fin 3) (Fin 2) 1 1 where
  edge := ![⟨3, [0], [1]⟩, ⟨5, [1], [2]⟩]
  inputs := ![0]
  outputs := ![2]

private def serial := FiniteGraph.ofGraph serialGraph (.fin 3 2)

private def parallelGraph : Hypergraph Nat (Fin 4) (Fin 2) 2 2 where
  edge := ![⟨3, [0], [2]⟩, ⟨5, [1], [3]⟩]
  inputs := ![0, 1]
  outputs := ![2, 3]

private def parallel := FiniteGraph.ofGraph parallelGraph (.fin 4 2)

/-- A mixed layer changes arity and introduces a zero-input generator. -/
private def mixedGraph : Hypergraph Nat (Fin 6) (Fin 3) 2 3 where
  edge := ![⟨7, [0, 1], [2]⟩, ⟨8, [2], [3, 4]⟩, ⟨9, [], [5]⟩]
  inputs := ![0, 1]
  outputs := ![3, 4, 5]

private def mixed := FiniteGraph.ofGraph mixedGraph (.fin 6 3)

/-- Source's nullary-generator regression also permutes two surviving bypass wires. -/
private def bypassGraph : Hypergraph Nat (Fin 3) (Fin 1) 2 3 where
  edge _ := ⟨7, [], [2]⟩
  inputs := ![0, 1]
  outputs := ![1, 2, 0]

private def bypass := FiniteGraph.ofGraph bypassGraph (.fin 3 1)

example : (AProp.reconstructCandidate serial).isSome = true := by decide
example : (AProp.reconstructCandidate parallel).isSome = true := by decide
example : (AProp.reconstructCandidate mixed).isSome = true := by decide
example : (AProp.reconstructCandidate bypass).isSome = true := by decide

example : (AProp.reconstruct serial).isSome = true := by decide +kernel
example : (AProp.reconstruct parallel).isSome = true := by decide +kernel
example : (AProp.reconstruct mixed).isSome = true := by decide +kernel
example : (AProp.reconstruct bypass).isSome = true := by decide +kernel

private def serialResult := (AProp.reconstruct serial).get (by decide +kernel)
private def mixedResult := (AProp.reconstruct mixed).get (by decide +kernel)

/-- Actual generated certificates close both public graph and tensor consumers. -/
example : Isomorphic serial.graph serialResult.term.toGraph.graph := serialResult.isomorphic

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : Nat → List A → List A → R) :
    mixedResult.term.toGraph.toTensor d I = mixed.toTensor d I :=
  mixedResult.graph_toTensor_eq d I

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R) :
    Tensor.EqOn d (mixed.toTensor d I) (mixedResult.term.eval d I) :=
  mixedResult.toTensor_eqOn d hd I

/-- One wrong generator label cannot survive checking an otherwise plausible term. -/
example : (AProp.checkReconstruction serial
    (.compose (.generator 3 1 1) (.generator 6 1 1))).isSome = false := by decide

/-- The same two labels in the wrong serial order change the incidence constraints. -/
example : (AProp.checkReconstruction serial
    (.compose (.generator 5 1 1) (.generator 3 1 1))).isSome = false := by decide

example : (AProp.checkReconstruction parallel
    (.compose (.stack (.generator 3 1 1) (.generator 5 1 1)) (.swap 1 1))).isSome =
      false := by decide

example : (AProp.reconstructCandidate serial 0).isSome = false := by decide
example : (AProp.reconstructCandidate serial 1).isSome = false := by decide
example : (AProp.reconstruct serial 0).isSome = false := by decide

/-- Budget failure is inconclusive even when candidate extraction succeeds. -/
example : (AProp.reconstruct serial 2 { maxSteps := 0 }).isSome = false := by decide +kernel

/-- A directed cycle has no edge whose inputs are available on the empty frontier. -/
private def cycleGraph : Hypergraph Nat (Fin 2) (Fin 2) 0 0 where
  edge := ![⟨3, [0], [1]⟩, ⟨5, [1], [0]⟩]
  inputs := Fin.elim0
  outputs := Fin.elim0

private def cycle := FiniteGraph.ofGraph cycleGraph (.fin 2 2)

example : (AProp.reconstructCandidate cycle).isSome = false := by decide

/-- Typed compact constructors exist even where frontier extraction is partial. -/
example : (AProp.reconstructCandidate (FiniteGraph.cup (G := Nat) 2)).isSome = false :=
  by decide

example : (AProp.reconstructCandidate (FiniteGraph.cap (G := Nat) 2)).isSome = false :=
  by decide

/-- Repeated ports cannot be converted into a bijection of frontier positions. -/
private def repeatedGraph : Hypergraph Nat (Fin 2) (Fin 1) 2 1 where
  edge _ := ⟨7, [0, 0], [1]⟩
  inputs := ![0, 0]
  outputs := ![1]

private def repeated := FiniteGraph.ofGraph repeatedGraph (.fin 2 1)

example : (AProp.reconstructCandidate repeated).isSome = false := by decide
example : (AProp.reconstruct repeated).isSome = false := by decide

/-- Candidate generation sees no edges, so it proposes an empty wire permutation. -/
private def closedVertexGraph : Hypergraph Nat (Fin 1) (Fin 0) 0 0 where
  edge := Fin.elim0
  inputs := Fin.elim0
  outputs := Fin.elim0

private def closedVertex := FiniteGraph.ofGraph closedVertexGraph (.fin 1 0)

example : (AProp.reconstructCandidate closedVertex).isSome = true := by decide

/-- The complete checker rejects omission of a vertex with no incident ports or edges. -/
example : (AProp.checkReconstruction closedVertex (.identity 0)).isSome = false := by decide
example : (AProp.reconstruct closedVertex).isSome = false := by decide

/-- Closing a typed cup with a cap retains a scalar component after quotient gluing. -/
private def loop : AProp Nat 0 0 := .compose (.cup 1) (.cap 1)

example : (AProp.reconstructCandidate loop.toGraph).isSome = true := by decide
example : (AProp.reconstruct loop.toGraph).isSome = false := by decide

example : closedVertex.toTensor (⟨[2, 3]⟩ : Domain Nat) (fun _ _ _ => (1 : Nat))
    ![] ![] = 2 := by decide

/-- An isolated generator is an edge and can be reconstructed as a scalar. -/
private def scalarGraph : Hypergraph Nat (Fin 0) (Fin 1) 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private def scalar := FiniteGraph.ofGraph scalarGraph (.fin 0 1)

example : (AProp.reconstruct scalar).isSome = true := by decide
example : (AProp.reconstruct (FiniteGraph.identity (G := Nat) 0) 0).isSome = true := by decide

end TensorLean.Tests.Reconstruction
