/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Checked
public import TensorLean.Graph.Rewriting
public import TensorLean.Graph.Rewrite.Decomposition

/-!
# Checked typed-diagram rewriting

Matching and context extraction operate on incidence graphs, independently of the original
syntax tree. A successful result retains the selected-occurrence decomposition and checked
reconstructions of both its context and its replacement graph. The semantic theorem consumes
the rule's direct tensor equality; graph matching alone is not a proof of that equality.

The executable helper is partial. Failed matching, context reconstruction, result
reconstruction or comparison returns `none`, without substituting an arbitrary generator.
-/

@[expose] public section

namespace TensorLean.AProp

variable {G A R : Type*} {n m i j : ℕ}

/-- The source helper's two surrounding terms and ordered bypass register.
This representation is a directed subfamily of compact graph contexts. -/
structure SandwichContext (G : Type*) (n m i j : ℕ) where
  bypass : ℕ
  before : AProp G n (bypass + i)
  after : AProp G (bypass + j) m

/-- Insert a typed rule between the surrounding terms, preserving the bypass wires. -/
def SandwichContext.plug (context : SandwichContext G n m i j) (hole : AProp G i j) :
    AProp G n m :=
  .compose (.compose context.before (.stack (.identity context.bypass) hole)) context.after

/-- Direct tensor congruence for the source sandwich helper works even on raw domains.
Well-formedness is needed when a graph decomposition is used to certify this context. -/
theorem SandwichContext.plug_congr [DecidableEq A] [Semiring R]
    (context : SandwichContext G n m i j) {d : Domain A}
    {I : G → List A → List A → R} {lhs rhs : AProp G i j}
    (rule : SemanticEq d I lhs rhs) :
    SemanticEq d I (context.plug lhs) (context.plug rhs) :=
  Tensor.compose_congr
    (Tensor.compose_congr (Tensor.EqOn.refl d _)
      (Tensor.stack_congr (Tensor.EqOn.refl d _) rule)) (Tensor.EqOn.refl d _)

/-- Checked reconstructions of the two surrounding graphs proposed by source decomposition.
These local certificates do not assert that the whole sandwich reconstructs the host or
realizes the requested occurrence; that requires an independent whole-context certificate. -/
structure SandwichReconstruction {host : FiniteGraph G n m}
    (candidate : Hypergraph.Decomposition.SandwichCandidate host i j) where
  beforeReconstruction : Reconstruction candidate.before
  afterReconstruction : Reconstruction candidate.after

/-- Turn the checked surrounding terms into the source helper's typed context. -/
def SandwichReconstruction.context {host : FiniteGraph G n m}
    {candidate : Hypergraph.Decomposition.SandwichCandidate host i j}
    (r : SandwichReconstruction candidate) : SandwichContext G n m i j :=
  ⟨candidate.k, r.beforeReconstruction.term, r.afterReconstruction.term⟩

/-- Check proposed source surrounds against their complete individual graphs.
No claim about reconstruction of the original host is inferred from these two checks. -/
def checkSandwich [DecidableEq G] {host : FiniteGraph G n m}
    (candidate : Hypergraph.Decomposition.SandwichCandidate host i j)
    (beforeCandidate : AProp G n (candidate.k + i))
    (afterCandidate : AProp G (candidate.k + j) m)
    (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (SandwichReconstruction candidate) :=
  match checkReconstruction candidate.before beforeCandidate config with
  | none => none
  | some beforeReconstruction =>
      match checkReconstruction candidate.after afterCandidate config with
      | none => none
      | some afterReconstruction => some ⟨beforeReconstruction, afterReconstruction⟩

/-- Reconstruct both source surrounds without introducing a default generator on failure. -/
def reconstructSandwich [DecidableEq G] {host : FiniteGraph G n m}
    (candidate : Hypergraph.Decomposition.SandwichCandidate host i j)
    (config : Hypergraph.Comparison.SearchConfig := {})
    (beforeFuel : ℕ := candidate.before.order.edges.length)
    (afterFuel : ℕ := candidate.after.order.edges.length) :
    Option (SandwichReconstruction candidate) :=
  match reconstruct candidate.before beforeFuel config with
  | none => none
  | some beforeReconstruction =>
      match reconstruct candidate.after afterFuel config with
      | none => none
      | some afterReconstruction => some ⟨beforeReconstruction, afterReconstruction⟩

/-- A checked occurrence and its reconstructed context and replacement term.
The original term is related to the decomposition by its entire graph, rather than by
requiring the matched rule to be a syntax subtree. -/
structure RewriteResult (target : AProp G n m) (lhs rhs : AProp G i j) where
  decomposition : GraphRewrite.Decomposition lhs.toGraph target.toGraph
  contextReconstruction : Reconstruction decomposition.context
  resultReconstruction : Reconstruction (decomposition.replace rhs.toGraph)

/-- The replacement syntax returned after complete graph reconstruction checking. -/
def RewriteResult.term {target : AProp G n m} {lhs rhs : AProp G i j}
    (r : RewriteResult target lhs rhs) : AProp G n m := r.resultReconstruction.term

/-- The reconstructed compact context, with its oppositely directed hole interface. -/
def RewriteResult.contextTerm {target : AProp G n m} {lhs rhs : AProp G i j}
    (r : RewriteResult target lhs rhs) : AProp G (n + j) (m + i) :=
  r.contextReconstruction.term

/-- Retain a supplied reconstruction pair only after checking both complete graphs.
This permits callers to propose compact terms outside the automatic frontier extractor. -/
def checkRewrite [DecidableEq G] {target : AProp G n m} {lhs : AProp G i j}
    (rhs : AProp G i j) (decomposition : GraphRewrite.Decomposition lhs.toGraph target.toGraph)
    (contextCandidate : AProp G (n + j) (m + i)) (resultCandidate : AProp G n m)
    (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (RewriteResult target lhs rhs) :=
  match checkReconstruction decomposition.context contextCandidate config with
  | none => none
  | some contextReconstruction =>
      match checkReconstruction (decomposition.replace rhs.toGraph) resultCandidate config with
      | none => none
      | some resultReconstruction =>
          some ⟨decomposition, contextReconstruction, resultReconstruction⟩

/-- Reconstruct a certified context and its actual replacement graph.
An omitted fuel uses the relevant graph's supplied edge traversal; `some 0` explicitly
requests zero fuel. The replacement graph is built once, after context reconstruction. -/
def reconstructRewrite [DecidableEq G] {target : AProp G n m} {lhs : AProp G i j}
    (rhs : AProp G i j) (decomposition : GraphRewrite.Decomposition lhs.toGraph target.toGraph)
    (config : Hypergraph.Comparison.SearchConfig := {})
    (contextFuel : Option ℕ := none) (resultFuel : Option ℕ := none) :
    Option (RewriteResult target lhs rhs) :=
  match reconstruct decomposition.context
      (contextFuel.getD decomposition.context.order.edges.length) config with
  | none => none
  | some contextReconstruction =>
      let replacementGraph := decomposition.replace rhs.toGraph
      match reconstruct replacementGraph (resultFuel.getD replacementGraph.order.edges.length)
          config with
      | none => none
      | some resultReconstruction =>
          some ⟨decomposition, contextReconstruction, resultReconstruction⟩

/-- Select a graph occurrence, certify its whole context, and reconstruct the replacement.
An exhausted budget or unsupported reconstruction fails conservatively. -/
def rewrite [DecidableEq G] (target : AProp G n m) (lhs rhs : AProp G i j)
    (occurrence : ℕ := 0) (config : Hypergraph.Comparison.SearchConfig := {}) :
    Option (RewriteResult target lhs rhs) :=
  match GraphRewrite.decompose lhs.toGraph target.toGraph occurrence config with
  | none => none
  | some decomposition => reconstructRewrite rhs decomposition config

/-- Rule equality in direct tensor semantics transfers to graph semantics only on a
duplicate-free selected domain. No decidable equality on generator labels is required. -/
theorem SemanticEq.toGraph [DecidableEq A] [CommSemiring R]
    {d : Domain A} (hd : d.WellFormed) {I : G → List A → List A → R}
    {lhs rhs : AProp G i j} (rule : SemanticEq d I lhs rhs) :
    Tensor.EqOn d (lhs.toGraph.toTensor d I) (rhs.toGraph.toTensor d I) :=
  Tensor.EqOn.trans (toGraph_toTensor d hd I lhs)
    (Tensor.EqOn.trans rule (toGraph_toTensor d hd I rhs).symm)

/-- The returned term realizes the reconstructed context filled with the replacement.
This statement needs no rule equation: it describes the successful result's construction. -/
theorem RewriteResult.plug_semanticEq [DecidableEq A] [CommSemiring R]
    {target : AProp G n m} {lhs rhs : AProp G i j} (r : RewriteResult target lhs rhs)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R) :
    Tensor.EqOn d (Tensor.plug d (eval d I r.contextTerm) (eval d I rhs))
      (eval d I r.term) := by
  have hgraph := r.resultReconstruction.toTensor_eqOn d hd I
  change Tensor.EqOn d ((r.decomposition.context.plug rhs.toGraph).toTensor d I)
    (eval d I r.term) at hgraph
  rw [GraphContext.toTensor_plug d hd I] at hgraph
  exact (Tensor.plug_congr (r.contextReconstruction.toTensor_eqOn d hd I)
    (toGraph_toTensor d hd I rhs)).symm.trans hgraph

/-- Every accepted typed rewrite preserves supported direct tensor semantics when the
chosen rule does. The whole-context certificate and both interpretation bridges discharge
the connection from graph matching to the original and returned syntax. -/
theorem RewriteResult.semanticEq [DecidableEq A] [CommSemiring R]
    {target : AProp G n m} {lhs rhs : AProp G i j} (r : RewriteResult target lhs rhs)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (rule : SemanticEq d I lhs rhs) : SemanticEq d I target r.term :=
  (toGraph_toTensor d hd I target).symm.trans
    ((r.decomposition.replace_semanticEq d hd I (rule.toGraph hd)).trans
      (r.resultReconstruction.toTensor_eqOn d hd I))

end TensorLean.AProp
