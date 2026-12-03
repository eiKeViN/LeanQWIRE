/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Rewrite.Restrict
public import TensorLean.Graph.Matching
public import Mathlib.Logic.Relation

/-!
# Source-style predecessor decomposition and bypass interfaces

Selected edge identities determine a bounded predecessor region, a selected region and the
remaining edges. The source cutsets record connections between these regions; the bypass
interface also retains wires having no generator. The executable sandwich proposal uses all
ordered boundary occurrences of the matched pattern, including repeated/shared vertices.

This module constructs candidates, not rewrite certificates. A candidate must independently
reconstruct the entire host graph and the selected occurrence before it can justify a rewrite.
No graph monogamy, boundary injectivity or decomposition completeness is assumed.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G V E : Type*} {n m : ℕ} [DecidableEq V]

/-- An edge can precede another when an output of the first occurs among inputs of the second.
Repeated ports remain valid; only membership is used to discover dependency paths. -/
def EdgePrecedes (g : Hypergraph G V E n m) (e f : E) : Prop :=
  ((g.edge e).outputs.any fun v => decide (v ∈ (g.edge f).inputs)) = true

instance (g : Hypergraph G V E n m) (e f : E) : Decidable (g.EdgePrecedes e f) :=
  inferInstanceAs (Decidable (_ = true))

theorem edgePrecedes_iff (g : Hypergraph G V E n m) (e f : E) :
    g.EdgePrecedes e f ↔ ∃ v ∈ (g.edge e).outputs, v ∈ (g.edge f).inputs := by
  simp [EdgePrecedes]

/-- Directed edge dependency uses Mathlib's native transitive closure. -/
abbrev EdgePath (g : Hypergraph G V E n m) : E → E → Prop :=
  Relation.TransGen g.EdgePrecedes

namespace Decomposition

/-- One predecessor layer, restricted to the explicit host traversal. -/
def predecessorStep (g : Hypergraph G V E n m) (all frontier : List E) : List E :=
  all.filter fun e => frontier.any fun f => decide (g.EdgePrecedes e f)

theorem mem_predecessorStep (g : Hypergraph G V E n m) (all frontier : List E) (e : E) :
    e ∈ predecessorStep g all frontier ↔
      e ∈ all ∧ ∃ f ∈ frontier, g.EdgePrecedes e f := by
  simp [predecessorStep]

variable [DecidableEq E]

/-- Collect predecessor layers up to the supplied fuel. This follows the source's bounded
predecessor construction; failure to discover a path is not a non-reachability proof. -/
def predecessorClosure (g : Hypergraph G V E n m) (all : List E) :
    ℕ → List E → List E
  | 0, _ => []
  | fuel + 1, frontier =>
      let previous := predecessorStep g all frontier
      (previous ++ predecessorClosure g all fuel previous).eraseDups

/-- Every returned predecessor really has a nonempty native dependency path to a frontier edge. -/
theorem predecessorClosure_sound (g : Hypergraph G V E n m) (all : List E)
    (fuel : ℕ) (frontier : List E) {e : E}
    (he : e ∈ predecessorClosure g all fuel frontier) :
    ∃ f ∈ frontier, g.EdgePath e f := by
  induction fuel generalizing frontier with
  | zero => simp [predecessorClosure] at he
  | succ fuel ih =>
      simp only [predecessorClosure, List.mem_eraseDups, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨_, f, hf, hef⟩ := (mem_predecessorStep g all frontier e).mp he
        exact ⟨f, hf, Relation.TransGen.single hef⟩
      · obtain ⟨middle, hm, path⟩ := ih (predecessorStep g all frontier) he
        obtain ⟨_, f, hf, hmf⟩ := (mem_predecessorStep g all frontier middle).mp hm
        exact ⟨f, hf, path.trans (Relation.TransGen.single hmf)⟩

/-- All port occurrences of selected edges. Discovery forgets multiplicity only when testing
membership; the graph candidates retain each ordered incidence list unchanged. -/
def referencedVertices (g : Hypergraph G V E n m) (edges : List E) : List V :=
  edges.flatMap fun e => (g.edge e).inputs ++ (g.edge e).outputs

/-- A genuine closed vertex has neither edge incidence nor an external boundary occurrence. -/
def Isolated [Fintype E] (g : Hypergraph G V E n m) (v : V) : Prop :=
  (∀ e, v ∉ (g.edge e).inputs ∧ v ∉ (g.edge e).outputs) ∧
    (∀ i, v ≠ g.inputs i) ∧ ∀ j, v ≠ g.outputs j

instance [Fintype E] (g : Hypergraph G V E n m) (v : V) : Decidable (Isolated g v) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop) ∧ (_ : Prop)))

variable {G : Type*} {n m : ℕ}

/-- Data proposed by source-style predecessor partitioning. Its cut lists use the chosen
vertex traversal; subsequent whole-graph checking accounts for every actual carrier element. -/
structure Parts (host : FiniteGraph G n m) where
  selected : List host.Edge
  beforeEdges : List host.Edge
  afterEdges : List host.Edge
  selectedVertices : List host.Vertex
  beforeVertices : List host.Vertex
  afterVertices : List host.Vertex
  sourceInputs : List host.Vertex
  sourceOutputs : List host.Vertex
  bypass : List host.Vertex

/-- Compute the three edge regions and the source `i`, `j`, `k` cutsets. Host isolates are
retained on the right. Repeated traversal entries may conservatively obstruct later checking. -/
def analyze (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ := host.order.edges.length) : Parts host :=
  let selected := selected.eraseDups
  let beforeEdges :=
    (predecessorClosure host.graph host.order.edges fuel selected).filter (· ∉ selected)
  let afterEdges := host.order.edges.filter fun e => e ∉ selected ∧ e ∉ beforeEdges
  let selectedVertices := referencedVertices host.graph selected
  let beforeVertices := referencedVertices host.graph beforeEdges ++ List.ofFn host.graph.inputs
  let isolated := host.order.vertices.filter fun v => Isolated host.graph v
  let afterVertices :=
    referencedVertices host.graph afterEdges ++ List.ofFn host.graph.outputs ++ isolated
  let sourceInputs := host.order.vertices.filter fun v =>
    v ∈ selectedVertices ∧ v ∈ beforeVertices
  let sourceOutputs := host.order.vertices.filter fun v =>
    v ∈ selectedVertices ∧ v ∈ afterVertices
  let bypass := host.order.vertices.filter fun v =>
    v ∈ beforeVertices ∧ v ∈ afterVertices ∧ v ∉ selectedVertices
  ⟨selected, beforeEdges, afterEdges, selectedVertices, beforeVertices, afterVertices,
    sourceInputs, sourceOutputs, bypass⟩

/-- Before-region edges are distinct from the selected region. -/
theorem before_not_selected (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) {e : host.Edge} (he : e ∈ (analyze host selected fuel).beforeEdges) :
    e ∉ (analyze host selected fuel).selected := by
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- The source left region consists only of actual predecessors of the selected region. -/
theorem before_hasPath (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) {e : host.Edge} (he : e ∈ (analyze host selected fuel).beforeEdges) :
    ∃ f ∈ (analyze host selected fuel).selected, host.graph.EdgePath e f :=
  predecessorClosure_sound host.graph host.order.edges fuel _ (List.mem_filter.mp he).1

/-- The remaining region excludes both earlier regions. -/
theorem after_not_selected_before (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) {e : host.Edge} (he : e ∈ (analyze host selected fuel).afterEdges) :
    e ∉ (analyze host selected fuel).selected ∧
      e ∉ (analyze host selected fuel).beforeEdges := by
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- Every edge in the supplied host traversal belongs to one of the three regions. -/
theorem edge_partition (host : FiniteGraph G n m) (selected : List host.Edge) (fuel : ℕ)
    {e : host.Edge} (he : e ∈ host.order.edges) :
    e ∈ (analyze host selected fuel).selected ∨
      e ∈ (analyze host selected fuel).beforeEdges ∨
      e ∈ (analyze host selected fuel).afterEdges := by
  by_cases hs : e ∈ (analyze host selected fuel).selected
  · exact Or.inl hs
  by_cases hb : e ∈ (analyze host selected fuel).beforeEdges
  · exact Or.inr (Or.inl hb)
  · right; right
    apply List.mem_filter.mpr
    refine ⟨he, ?_⟩
    change decide (e ∉ (analyze host selected fuel).selected ∧
      e ∉ (analyze host selected fuel).beforeEdges) = true
    exact decide_eq_true (And.intro hs hb)

/-- The source input cut records selected vertices also present in the left region. -/
theorem mem_sourceInputs (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) (v : host.Vertex) :
    v ∈ (analyze host selected fuel).sourceInputs ↔
      v ∈ host.order.vertices ∧ v ∈ (analyze host selected fuel).selectedVertices ∧
        v ∈ (analyze host selected fuel).beforeVertices := by
  change v ∈ host.order.vertices.filter (fun x =>
    x ∈ (analyze host selected fuel).selectedVertices ∧
      x ∈ (analyze host selected fuel).beforeVertices) ↔ _
  simp only [List.mem_filter, decide_eq_true_iff]

/-- The source output cut records selected vertices also present in the right region. -/
theorem mem_sourceOutputs (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) (v : host.Vertex) :
    v ∈ (analyze host selected fuel).sourceOutputs ↔
      v ∈ host.order.vertices ∧ v ∈ (analyze host selected fuel).selectedVertices ∧
        v ∈ (analyze host selected fuel).afterVertices := by
  change v ∈ host.order.vertices.filter (fun x =>
    x ∈ (analyze host selected fuel).selectedVertices ∧
      x ∈ (analyze host selected fuel).afterVertices) ↔ _
  simp only [List.mem_filter, decide_eq_true_iff]

/-- Bypass vertices join both surrounding regions while avoiding the selected graph. -/
theorem mem_bypass (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) (v : host.Vertex) :
    v ∈ (analyze host selected fuel).bypass ↔
      v ∈ host.order.vertices ∧ v ∈ (analyze host selected fuel).beforeVertices ∧
        v ∈ (analyze host selected fuel).afterVertices ∧
          v ∉ (analyze host selected fuel).selectedVertices := by
  change v ∈ host.order.vertices.filter (fun x =>
    x ∈ (analyze host selected fuel).beforeVertices ∧
      x ∈ (analyze host selected fuel).afterVertices ∧
        x ∉ (analyze host selected fuel).selectedVertices) ↔ _
  simp only [List.mem_filter, decide_eq_true_iff]

/-- Every discovered isolated vertex is retained in the right context region. -/
theorem isolated_mem_afterVertices (host : FiniteGraph G n m) (selected : List host.Edge)
    (fuel : ℕ) {v : host.Vertex} (hv : v ∈ host.order.vertices)
    (hi : Isolated host.graph v) : v ∈ (analyze host selected fuel).afterVertices := by
  change v ∈ _ ++ _ ++ host.order.vertices.filter (fun x => Isolated host.graph x)
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hv, by simpa using hi⟩)

/-- The proposed source sandwich, retaining inclusion metadata for checking its occurrence.
This record itself does not assert that plugging the selected graph reconstructs the host. -/
structure SandwichCandidate (host : FiniteGraph G n m) (i j : ℕ) where
  parts : Parts host
  before : FiniteGraph G n (parts.bypass.length + i)
  after : FiniteGraph G (parts.bypass.length + j) m
  beforeVertices : before.Vertex ↪ host.Vertex
  beforeEdges : before.Edge ↪ host.Edge
  afterVertices : after.Vertex ↪ host.Vertex
  afterEdges : after.Edge ↪ host.Edge

/-- Bypass width selected by the source decomposition. -/
def SandwichCandidate.k {host : FiniteGraph G n m} {i j : ℕ}
    (c : SandwichCandidate host i j) : ℕ := c.parts.bypass.length

/-- Propose source left/right contexts from a selected incidence embedding. Each restriction
checks its own port closure; complete host reconstruction and occurrence alignment are separate. -/
def sandwichCandidate (host : FiniteGraph G n m) {i j : ℕ} (lhs : FiniteGraph G i j)
    (s : EmbeddingShape lhs.graph host.graph) (fuel : ℕ := host.order.edges.length) :
    Option (SandwichCandidate host i j) :=
  let parts := analyze host (lhs.order.edges.map s.edges) fuel
  let bypass : Fin parts.bypass.length → host.Vertex := parts.bypass.get
  let leftOutputs := Tensor.append bypass s.inputImages
  let rightInputs := Tensor.append bypass s.outputImages
  let leftVertices := parts.beforeVertices ++ parts.bypass ++ List.ofFn s.inputImages
  let rightVertices := parts.afterVertices ++ parts.bypass ++ List.ofFn s.outputImages
  match FiniteGraph.restrict? host (· ∈ leftVertices) (· ∈ parts.beforeEdges)
      host.graph.inputs leftOutputs with
  | none => none
  | some left =>
      match FiniteGraph.restrict? host (· ∈ rightVertices) (· ∈ parts.afterEdges)
          rightInputs host.graph.outputs with
      | none => none
      | some right =>
          some ⟨parts, left.toFiniteGraph, right.toFiniteGraph,
            left.vertexInclusion, left.edgeInclusion, right.vertexInclusion, right.edgeInclusion⟩

end Decomposition
end TensorLean.Hypergraph
