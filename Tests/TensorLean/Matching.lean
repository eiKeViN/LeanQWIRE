/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean

/-!
# Incidence-matching consumers

Pattern boundaries may be internal host vertices. These examples distinguish a checked
incidence embedding from a decomposition or an equality of complete host tensors.
-/

namespace TensorLean.Tests.Matching

open TensorLean TensorLean.Hypergraph

private def wire : Hypergraph Nat (Fin 2) (Fin 1) 1 1 where
  edge _ := ⟨7, [0], [1]⟩
  inputs _ := 0
  outputs _ := 1

/-- The matching edge is surrounded by two additional edges. Host boundaries have
different arities and neither designate the pattern's input/output positions. -/
private def host : Hypergraph Nat (Fin 3) (Fin 3) 0 2 where
  edge := ![⟨99, [2], [2]⟩, ⟨7, [1], [0]⟩, ⟨4, [0], [2]⟩]
  inputs := Fin.elim0
  outputs _ := 2

private def vertices : Fin 2 ≃. Fin 3 :=
  ((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 1), (1, 0)]).get (by decide)

private def edges : Fin 1 ≃. Fin 3 := PEquiv.single 0 1

example : (checkEmbeddingShape wire host vertices edges).isSome = true := by decide

private def checked : EmbeddingShape wire host :=
  (checkEmbeddingShape wire host vertices edges).get (by decide)

example : checked.inputImages 0 = 1 := by decide
example : checked.outputImages 0 = 0 := by decide
example : checked.inputImages 0 ≠ host.outputs 0 := by decide
example : checked.outputImages 0 ≠ host.outputs 1 := by decide

/-- The checker rejects an undefined vertex or edge even when existing pairs fit. -/
example : (checkEmbeddingShape wire host (PEquiv.single 0 1) edges).isSome = false := by
  decide

example : (checkEmbeddingShape wire host vertices (⊥ : Fin 1 ≃. Fin 3)).isSome = false :=
  by decide

/-- A total partial bijection still fails if it reverses directed incidence. -/
example : (checkEmbeddingShape wire host
    (((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 0), (1, 1)]).get (by decide))
    edges).isSome = false := by decide

/-- Partial-map extension rejects collapsing distinct pattern vertices. -/
example : ((⊥ : Fin 2 ≃. Fin 3).insertPairs [(0, 1), (1, 1)]).isSome = false := by
  decide

/-- A host edge cannot be reused for two distinct pattern edge identities. -/
private def parallelWire : Hypergraph Nat (Fin 2) (Fin 2) 1 1 where
  edge _ := ⟨7, [0], [1]⟩
  inputs _ := 0
  outputs _ := 1

private def singleHost : Hypergraph Nat (Fin 3) (Fin 1) 0 2 where
  edge _ := ⟨7, [1], [0]⟩
  inputs := Fin.elim0
  outputs _ := 2

example : (checkEmbeddingShape parallelWire singleHost vertices
    (PEquiv.single 0 0)).isSome = false := by decide

example : ¬Nonempty (EmbeddingShape parallelWire singleHost) := by
  rintro ⟨s⟩
  have h := s.edges.injective (Subsingleton.elim (s.edges 0) (s.edges 1))
  exact (by decide : (0 : Fin 2) ≠ 1) h

private def sparse : Domain Nat := ⟨[2, 5]⟩

private def score : Nat → List Nat → List Nat → Nat :=
  fun label xs ys => label + xs.sum + 10 * ys.sum

private theorem labels : checked.LabelsRelated Eq := by
  intro e
  have he : e = 0 := Fin.eq_zero e
  subst e
  decide

/-- Successful checking transports the selected edge product under arbitrary supported
host assignments. It does not equate the pattern with the additional host edges. -/
example (d : Domain Nat) (ρ : Fin 3 → Nat) (hρ : ∀ v, d.Supported (ρ v)) :
    checked.selectedValue score ρ = wire.value score (ρ ∘ checked.vertices) :=
  checked.selectedValue_eq labels d score score
    (fun _ _ h _ _ _ _ => by cases h; rfl) ρ hρ

example : checked.selectedValue score ![2, 5, 2] = 32 := by decide
example : host.value score ![2, 5, 2] = 121 * 32 * 26 := by decide

/-- Repeating a pattern port requires the same repeated target vertex. -/
private def repeated : Hypergraph Nat (Fin 2) (Fin 1) 1 1 :=
  { wire with edge := fun _ => ⟨7, [0, 0], [1]⟩ }

private def repeatedHost (split : Bool) : Hypergraph Nat (Fin 3) (Fin 3) 0 2 :=
  { host with edge := ![⟨99, [2], [2]⟩,
    ⟨7, if split then [1, 2] else [1, 1], [0]⟩, ⟨4, [0], [2]⟩] }

example : (checkEmbeddingShape repeated (repeatedHost false) vertices edges).isSome = true :=
  by decide

example : (checkEmbeddingShape repeated (repeatedHost true) vertices edges).isSome = false :=
  by decide

/-- Isolated pattern vertices also require distinct images, rather than being dropped. -/
private def isolatedPattern : Hypergraph Nat (Fin 3) (Fin 1) 1 1 where
  edge _ := ⟨7, [0], [1]⟩
  inputs _ := 0
  outputs _ := 1

example : (checkEmbeddingShape isolatedPattern host
    (((⊥ : Fin 3 ≃. Fin 3).insertPairs [(0, 1), (1, 0)]).get (by decide))
    edges).isSome = false := by decide

/-- Generator labels can contain arbitrary parameters without decidable equality. -/
example {P Q : Type*} (a : P) (b : Q) :
    (checkEmbeddingShape (wire.mapLabels (fun _ => a))
      (host.mapLabels (fun _ => b)) vertices edges).isSome = true := by
  rfl

/-- Search finds the internal edge even though the host has different external arities. -/
example : (findEmbedding wire host).isSome = true := by decide

private def searched := (findEmbedding wire host).get (by decide)

example : searched.val.inputImages 0 = 1 := by decide
example : searched.val.outputImages 0 = 0 := by decide
example : searched.val.edges 0 = 1 := by decide

/-- The searched certificate includes the label proof used by semantic consumers. -/
example (d : Domain Nat) (ρ : Fin 3 → Nat) (hρ : ∀ v, d.Supported (ρ v)) :
    searched.val.selectedValue score ρ = wire.value score (ρ ∘ searched.val.vertices) :=
  searched.val.selectedValue_eq searched.property d score score
    (fun _ _ h _ _ _ _ => by cases h; rfl) ρ hρ

example : searched.val.selectedValue score ![2, 5, 2] ≠ host.value score ![2, 5, 2] :=
  by decide

example : (findEmbedding repeated (repeatedHost false)).isSome = true := by decide
example : (findEmbedding repeated (repeatedHost true)).isSome = false := by decide
example : (findEmbedding parallelWire singleHost).isSome = false := by decide

/-- A sound nontrivial generator relation may accept where exact labels reject. -/
example : (findEmbedding wire (host.mapLabels (fun x => x + 2))).isSome = false := by decide

example : (findEmbeddingBy (fun a b : Nat => a % 2 = b % 2)
    (fun a b => decide (a % 2 = b % 2)) (fun _ _ h => of_decide_eq_true h)
    wire (host.mapLabels (fun x => x + 2))).isSome = true := by decide

/-- Incidence embeddings retain the isolated pattern vertex as a distinct host vertex.
Additional host incidences require the separate context checks of rewriting. -/
example : (findEmbedding isolatedPattern host).isSome = true := by decide

private def noEdges : Hypergraph Nat (Fin 0) (Fin 0) 0 0 where
  edge := Fin.elim0
  inputs := Fin.elim0
  outputs := Fin.elim0

example : (findEmbedding noEdges host).isSome = true := by decide

private def scalarPattern : Hypergraph Nat (Fin 0) (Fin 1) 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private def scalarHost : Hypergraph Nat (Fin 0) (Fin 2) 0 0 where
  edge := ![⟨11, [], []⟩, ⟨7, [], []⟩]
  inputs := Fin.elim0
  outputs := Fin.elim0

example : (findEmbedding scalarPattern scalarHost).isSome = true := by decide

/-- Budget exhaustion is a reported conservative failure, even for the known occurrence. -/
example : (findEmbeddingShapeByReport (fun a b : Nat => decide (a = b))
    wire host { maxSteps := 0 }).result.isSome = false := by decide

example : (findEmbeddingShapeByReport (fun a b : Nat => decide (a = b))
    wire host { maxSteps := 0 }).exhausted = true := by decide

/-- Omitting a pattern edge from search cannot bypass the final totality check. -/
example : (findEmbeddingShapeByWith (fun _ _ : Nat => true)
    ⟨[0, 1], []⟩ (.fin 3 3) wire host).isSome = false := by decide

/-- Shape matching does not require executable equality of generator parameters. -/
example {P Q : Type*} (a : P) (b : Q) :
    (findEmbeddingShape (wire.mapLabels (fun _ => a))
      (host.mapLabels (fun _ => b))).isSome = true := by rfl

/-- Parallel host edges provide two distinct occurrences despite equal labels and ports. -/
private def parallelScalarHost : Hypergraph Nat (Fin 0) (Fin 2) 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private def parallelOccurrences := findEmbeddings 3 scalarPattern parallelScalarHost

example : (findEmbeddings 0 scalarPattern parallelScalarHost).length = 0 := by decide
example : (findEmbeddings 1 scalarPattern parallelScalarHost).length = 1 := by decide
example : parallelOccurrences.length = 2 := by decide
example : (parallelOccurrences.map (fun s => s.val.edges 0)).Nodup := by decide

example : (findEmbeddings 2 scalarPattern parallelScalarHost
    { maxSteps := 0 }).length = 0 := by decide

end TensorLean.Tests.Matching
