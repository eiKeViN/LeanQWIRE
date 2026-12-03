/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean

/-!
# Boundary-hypergraph consumer regressions

Finite evaluation distinguishes ordered incidence, repeated ports, independent edge
identities and closed vertices. Sparse domains use the infinite carrier `Nat`.
-/

namespace TensorLean.Tests.Graph

open TensorLean TensorLean.Hypergraph

private def sparse : Domain Nat := ⟨[2, 5]⟩

private def score : Nat → List Nat → List Nat → Nat :=
  fun label xs ys => label + xs.foldl (fun a b => 10 * a + b) 0 +
    100 * ys.foldl (fun a b => 10 * a + b) 0

/-- A scalar generator has an edge even when there are no vertices or ports. -/
private def scalar (label : Nat) : Hypergraph Nat Empty Unit 0 0 where
  edge _ := ⟨label, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

example : (scalar 7).toTensor sparse score ![] ![] = 7 := by decide

/-- Two identical edge data retain distinct identities, and therefore multiply twice. -/
private def parallel : Hypergraph Nat Empty (Fin 2) 0 0 where
  edge _ := ⟨3, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

example : parallel.toTensor sparse score ![] ![] = 9 := by decide
example : parallel.toTensor sparse score ![] ![] ≠ (scalar 3).toTensor sparse score ![] ![] :=
  by decide

/-- An unreferenced vertex is a closed component, even with no edges. -/
private def isolated : Hypergraph Nat Unit Empty 0 0 where
  edge := Empty.elim
  inputs := Fin.elim0
  outputs := Fin.elim0

example : isolated.toTensor sparse score ![] ![] = 2 := by decide
example : isolated.toTensor (⟨[2, 2, 5]⟩ : Domain Nat) score ![] ![] = 3 := by decide
example : isolated.toTensor (⟨[]⟩ : Domain Nat) score ![] ![] = 0 := by decide

/-- An empty vertex set still admits its unique empty assignment over empty support. -/
example : (scalar 7).toTensor (⟨[]⟩ : Domain Nat) score ![] ![] = 7 := by decide

/-- Two boundary ports can refer to the same vertex; their external values must agree. -/
private def repeatedBoundary : Hypergraph Nat Unit Empty 2 0 where
  edge := Empty.elim
  inputs _ := ()
  outputs := Fin.elim0

example : repeatedBoundary.toTensor sparse score ![2, 2] ![] = 1 := by decide
example : repeatedBoundary.toTensor sparse score ![2, 5] ![] = 0 := by decide
example : repeatedBoundary.toTensor sparse score ![3, 3] ![] = 0 := by decide

/-- Raw multiplicity belongs to vertices, not to the number of boundary occurrences. -/
example : repeatedBoundary.toTensor (⟨[2, 2]⟩ : Domain Nat) score ![2, 2] ![] = 2 :=
  by decide

/-- Repeated edge ports pass repeated arguments to the generator interpretation. -/
private def repeatedPorts : Hypergraph Nat Unit Unit 1 1 where
  edge _ := ⟨0, [(), ()], [()]⟩
  inputs _ := ()
  outputs _ := ()

example : repeatedPorts.toTensor sparse score ![2] ![2] = 222 := by decide
example : repeatedPorts.toTensor sparse score ![2] ![5] = 0 := by decide

/-- Incidence order remains visible independently of the ordered boundary. -/
private def ordered (reverse : Bool) : Hypergraph Nat (Fin 2) Unit 2 0 where
  edge _ := ⟨0, if reverse then [1, 0] else [0, 1], []⟩
  inputs := id
  outputs := Fin.elim0

example : (ordered false).toTensor sparse score ![2, 5] ![] = 25 := by decide
example : (ordered true).toTensor sparse score ![2, 5] ![] = 52 := by decide

/-- Vertex identification handles a transitive chain rather than only direct pairs. -/
example : Setoid.FiniteGenerated.map ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) 0 =
    Setoid.FiniteGenerated.map ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) 2 := by
  apply Quotient.sound
  decide

/-- Unrelated vertices survive the same quotient. -/
example : Setoid.FiniteGenerated.map ([(0, 1)] : List (Fin 3 × Fin 3)) 0 ≠
    Setoid.FiniteGenerated.map ([(0, 1)] : List (Fin 3 × Fin 3)) 2 := by
  intro h
  have h' := (Setoid.FiniteGenerated.map_eq_map _ _ _).mp h
  exact (by decide : ¬ (Setoid.FiniteGenerated.setoid ([(0, 1)] : List (Fin 3 × Fin 3))).r 0 2) h'

/-- Vertex renaming transports incidence and boundaries together. -/
private def renamedOrder := (ordered false).mapVertices (Equiv.swap (0 : Fin 2) 1)

private def renameWitness : Iso (ordered false) renamedOrder where
  vertices := Equiv.swap 0 1
  edges := Equiv.refl Unit
  edge_eq _ := rfl
  inputs_eq _ := rfl
  outputs_eq _ := rfl

example : renamedOrder.toTensor sparse score = (ordered false).toTensor sparse score :=
  renameWitness.toTensor_eq sparse score

example : renamedOrder.toTensor (⟨[2, 2, 5]⟩ : Domain Nat) score =
    (ordered false).toTensor (⟨[2, 2, 5]⟩ : Domain Nat) score :=
  renameWitness.toTensor_eq _ score

/-- Public generators use input-before-output order. -/
example : (generator 7 1 1).toTensor sparse score ![2] ![5] = 509 := by decide

example : (cup 1 : Hypergraph Nat (Fin 1) Empty 0 2).toTensor sparse score
    ![] ![2, 5] = 0 := by decide

example : (swap 1 2 : Hypergraph Nat (Fin 3) Empty 3 3).toTensor sparse score
    ![2, 5, 2] ![5, 2, 2] = 1 := by decide

/-- A cup followed by a cap closes one vertex, despite two matched boundary positions. -/
example : (compose (cup 1 : Hypergraph Nat (Fin 1) Empty 0 2) (cap 1)).toTensor
    sparse score ![] ![] = 2 := by decide

/-- Repeated intermediate ports force transitive identifications across composition. -/
example : (compose (identity 2 : Hypergraph Nat (Fin 2) Empty 2 2)
    repeatedBoundary).inputs 0 =
    (compose (identity 2 : Hypergraph Nat (Fin 2) Empty 2 2) repeatedBoundary).inputs 1 := by
  apply Quotient.sound
  decide

/-- Primitive and operation laws compose through the public supported tensor API,
including a noninjective intermediate interface. -/
example (d : Domain Nat) (hd : d.WellFormed) :
    Tensor.EqOn d
      ((compose (identity 2 : Hypergraph Nat (Fin 2) Empty 2 2) repeatedBoundary).toTensor
        d score)
      (repeatedBoundary.toTensor d score) := by
  rw [toTensor_compose d hd]
  exact (Tensor.compose_congr (toTensor_identity d hd score 2)
    (Tensor.EqOn.refl d _)).trans (Tensor.identity_comp d hd _)

example : (compose (identity 2 : Hypergraph Nat (Fin 2) Empty 2 2)
    repeatedBoundary).toTensor sparse score ![2, 2] ![] = 1 := by
  rw [toTensor_compose sparse (by unfold Domain.WellFormed sparse; decide) score]
  decide

example : (compose (identity 2 : Hypergraph Nat (Fin 2) Empty 2 2)
    repeatedBoundary).toTensor sparse score ![2, 5] ![] = 0 := by
  rw [toTensor_compose sparse (by unfold Domain.WellFormed sparse; decide) score]
  decide

/-- Contracting a wire preserves the now-isolated quotient class. -/
example : (contract (n := 0) (m := 0) (k := 1)
    (identity 1 : Hypergraph Nat (Fin 1) Empty 1 1)).toTensor
    sparse score ![] ![] = 2 := by decide

/-- Tensor equality at one selected dimension does not discard an isolated vertex
from the structural isomorphism relation. -/
example : (empty : Hypergraph Nat Empty Empty 0 0).toTensor (⟨[2]⟩ : Domain Nat)
    score = isolated.toTensor (⟨[2]⟩ : Domain Nat) score := by
  funext v w
  have hv : v = ![] := Subsingleton.elim _ _
  have hw : w = ![] := Subsingleton.elim _ _
  subst v w
  decide

example : ¬ Isomorphic (empty : Hypergraph Nat Empty Empty 0 0) isolated := by
  rintro ⟨i⟩
  exact Empty.elim (i.vertices.symm ())

/-- A nontrivial supplied generator relation need not be literal label equality. -/
private theorem parityRelated : Related (fun a b : Nat => a % 2 = b % 2)
    (scalar 1) (scalar 3) where
  inputs_eq := rfl
  outputs_eq := rfl
  edge_inputs_eq _ := rfl
  edge_outputs_eq _ := rfl
  label_rel _ := by change 1 % 2 = 3 % 2; decide

private def parityScore : Nat → List Nat → List Nat → Nat := fun label _ _ => label % 2

example : (scalar 3).toTensor sparse parityScore = (scalar 1).toTensor sparse parityScore :=
  parityRelated.toTensor_eq sparse parityScore parityScore
    (fun _ _ h _ _ _ _ => h)

example : RelIsomorphic (fun a b : Nat => a % 2 = b % 2) (scalar 1) (scalar 3) :=
  ⟨scalar 1, Isomorphic.refl _, parityRelated⟩

/-- The expression bridge retains the isolated vertex as a real summation binder. -/
private def indexedIsolate : Hypergraph Nat (Fin 1) (Fin 0) 0 0 where
  edge := Fin.elim0
  inputs := Fin.elim0
  outputs := Fin.elim0

example : indexedIsolate.toExpr.sumCount = 1 := by decide
example : indexedIsolate.toExpr.factorCount = 0 := by decide

/-- The universal bridge is valid without a no-duplicates hypothesis. -/
example : Expr.toTensor (⟨[2, 2, 5]⟩ : Domain Nat) score indexedIsolate.toExpr =
    indexedIsolate.toTensor (⟨[2, 2, 5]⟩ : Domain Nat) score :=
  toTensor_toExpr _ score indexedIsolate

example : Expr.toTensor (⟨[2, 2, 5]⟩ : Domain Nat) score indexedIsolate.toExpr
    ![] ![] = 3 := by decide

example : Expr.toTensor (⟨[]⟩ : Domain Nat) score indexedIsolate.toExpr ![] ![] = 0 :=
  by decide

/-- Repeated boundary occurrences become distinct deltas on the same bound index. -/
private def indexedRepeatedBoundary : Hypergraph Nat (Fin 1) (Fin 0) 2 0 where
  edge := Fin.elim0
  inputs _ := 0
  outputs := Fin.elim0

example : indexedRepeatedBoundary.toExpr.sumCount = 1 := by decide
example : indexedRepeatedBoundary.toExpr.factorCount = 2 := by decide

example : Expr.toTensor (⟨[2, 2]⟩ : Domain Nat) score indexedRepeatedBoundary.toExpr =
    indexedRepeatedBoundary.toTensor (⟨[2, 2]⟩ : Domain Nat) score :=
  toTensor_toExpr _ score indexedRepeatedBoundary

example : Expr.toTensor (⟨[2, 2]⟩ : Domain Nat) score indexedRepeatedBoundary.toExpr
    ![2, 2] ![] = 2 := by decide

example : Expr.toTensor sparse score indexedRepeatedBoundary.toExpr ![2, 5] ![] = 0 :=
  by decide

/-- Explicit enumerations bridge finite carrier types without changing their public data. -/
example : Expr.toTensor (⟨[2, 2]⟩ : Domain Nat) score
    (repeatedBoundary.toExprVia finOneEquiv.symm finZeroEquiv.symm) =
    repeatedBoundary.toTensor (⟨[2, 2]⟩ : Domain Nat) score :=
  toTensor_toExprVia _ score repeatedBoundary finOneEquiv.symm finZeroEquiv.symm

example : Expr.toTensor (⟨[2, 2]⟩ : Domain Nat) score
    (repeatedBoundary.toExprVia finOneEquiv.symm finZeroEquiv.symm) ![2, 2] ![] = 2 := by
  decide

end TensorLean.Tests.Graph
