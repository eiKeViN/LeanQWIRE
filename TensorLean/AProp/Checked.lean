/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.GraphSemantics
public import TensorLean.AProp.Reconstruct
public import TensorLean.Graph.Comparison

/-!
# Checked graph-to-term reconstruction

Candidate extraction is partial and untrusted. Acceptance separately compares the complete
original graph with the candidate's graph, including isolated vertices, incidence and labels.
The returned isomorphism proves graph preservation; the interpretation bridge then proves
supported tensor agreement for a duplicate-free selected domain.
-/

@[expose] public section

namespace TensorLean.AProp

variable {G A R : Type*} {n m : ℕ}

/-- A reconstructed term together with a checked isomorphism of its entire graph. -/
structure Reconstruction (p : FiniteGraph G n m) where
  term : AProp G n m
  iso : Hypergraph.Iso p.graph term.toGraph.graph

/-- Check a proposed term against the entire input graph. Search failure is inconclusive;
success carries an exact-label isomorphism, independently of how the term was generated. -/
def checkReconstruction [DecidableEq G] (p : FiniteGraph G n m)
    (candidate : AProp G n m) (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (Reconstruction p) :=
  let q := candidate.toGraph
  match Hypergraph.findIsoWith p.order q.order p.graph q.graph config with
  | none => none
  | some iso => some ⟨candidate, iso⟩

/-- Successful checking retains the supplied candidate, without requiring consumers to
reduce the search again to identify its term. -/
theorem checkReconstruction_term [DecidableEq G] {p : FiniteGraph G n m}
    {candidate : AProp G n m} {config : Hypergraph.Comparison.SearchConfig}
    {r : Reconstruction p} (h : checkReconstruction p candidate config = some r) :
    r.term = candidate := by
  unfold checkReconstruction at h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    rfl

/-- Extract a candidate and independently certify its graph. Unsupported graph shapes,
insufficient fuel or comparison budgets may return `none`; this is not a completeness claim. -/
def reconstruct [DecidableEq G] (p : FiniteGraph G n m)
    (fuel : ℕ := p.order.edges.length) (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (Reconstruction p) :=
  match reconstructCandidate p fuel with
  | none => none
  | some t => checkReconstruction p t config

/-- Every returned reconstruction preserves the graph relation. -/
theorem Reconstruction.isomorphic {p : FiniteGraph G n m} (r : Reconstruction p) :
    Hypergraph.Isomorphic p.graph r.term.toGraph.graph := ⟨r.iso⟩

/-- Graph semantics is preserved even for raw domains with repeated values. -/
theorem Reconstruction.graph_toTensor_eq [DecidableEq A] [CommSemiring R]
    {p : FiniteGraph G n m} (r : Reconstruction p)
    (d : Domain A) (I : G → List A → List A → R) :
    r.term.toGraph.toTensor d I = p.toTensor d I := r.iso.toTensor_eq d I

/-- The checked term and original graph agree on supported boundary values.
Duplicate-free enumeration is needed only for the graph-to-direct-tensor bridge. -/
theorem Reconstruction.toTensor_eqOn [DecidableEq A] [CommSemiring R]
    {p : FiniteGraph G n m} (r : Reconstruction p)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    Tensor.EqOn d (p.toTensor d I) (eval d I r.term) := by
  rw [← r.graph_toTensor_eq d I]
  exact toGraph_toTensor d hd I r.term

/-- A checked graph round trip preserves the direct interpretation of the original term. -/
theorem Reconstruction.roundTrip_semanticEq [DecidableEq A] [CommSemiring R]
    {t : AProp G n m} (r : Reconstruction t.toGraph)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    SemanticEq d I t r.term :=
  (toGraph_toTensor d hd I t).symm.trans (r.toTensor_eqOn d hd I)

end TensorLean.AProp
