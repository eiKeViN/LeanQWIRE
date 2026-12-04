/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Presentation
public import TensorLean.Tensor.Laws

/-!
# Compact graph contexts

A context has external inputs and outputs together with an oppositely directed hole
interface. Plugging a graph separates both carriers and then identifies every ordered
hole-boundary occurrence. The whole quotient carrier is retained, including isolated
vertices and closed components. Boundary maps need not be injective or disjoint.
-/

@[expose] public section

namespace TensorLean

namespace Tensor

variable {A R : Type*} {n m i j : ℕ}

/-- Interpret a compact one-hole context by closing both ordered hole interfaces.
The first closed block supplies the hole outputs and the second its inputs. -/
def plug [Semiring R] (d : Domain A) (context : Tensor A R (n + j) (m + i))
    (hole : Tensor A R i j) : Tensor A R n m :=
  contract (k := j + i) d (fun v w =>
    context (append (left v) (left (right v)))
      (append (left w) (right (right w))) * hole (right (right v)) (left (right w)))

/-- The contraction formula uses the raw selected-domain enumeration. -/
theorem plug_apply [Semiring R] (d : Domain A)
    (context : Tensor A R (n + j) (m + i)) (hole : Tensor A R i j)
    (v : Boundary A n) (w : Boundary A m) :
    plug d context hole v w = (d.power (j + i)).sum (fun u =>
      context (append v (left u)) (append w (right u)) * hole (right u) (left u)) := by
  simp only [plug, contract, left_append, right_append]

/-- Compact tensor contexts respect supported equality even for raw domains. -/
theorem plug_congr [Semiring R] {d : Domain A}
    {context context' : Tensor A R (n + j) (m + i)} {hole hole' : Tensor A R i j}
    (hc : EqOn d context context') (hp : EqOn d hole hole') :
    EqOn d (plug d context hole) (plug d context' hole') := by
  apply contract_congr
  intro v w hv hw
  have hvi := (d.supported_power _ _).mp hv
  have hwi := (d.supported_power _ _).mp hw
  apply congrArg₂ (· * ·)
  · apply hc
    · apply (d.supported_power _ _).mpr
      intro a
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · simpa [append, left, right] using hvi (Fin.castAdd (j + i) b)
      · simpa [append, left, right] using hvi (Fin.natAdd n (Fin.castAdd i b))
    · apply (d.supported_power _ _).mpr
      intro a
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · simpa [append, left, right] using hwi (Fin.castAdd (j + i) b)
      · simpa [append, left, right] using hwi (Fin.natAdd m (Fin.natAdd j b))
  · apply hp
    · exact (d.supported_power _ _).mpr (fun a => hvi (Fin.natAdd n (Fin.natAdd j a)))
    · exact (d.supported_power _ _).mpr (fun a => hwi (Fin.natAdd m (Fin.castAdd i a)))

end Tensor

namespace FiniteGraph

variable {G A R : Type*} {n m k : ℕ}

/-- Close final boundary blocks using a shared cached generated-relation table. -/
def contract (g : FiniteGraph G (n + k) (m + k)) : FiniteGraph G n m :=
  let pairs := Hypergraph.contractPairs g.graph
  let table := Setoid.FiniteGenerated.relationTable pairs
  let decision : DecidableRel (Setoid.FiniteGenerated.setoid pairs).r :=
    fun x y => decidable_of_iff ((x, y) ∈ table)
      (Setoid.FiniteGenerated.mem_relationTable pairs x y)
  let vertexFintype :=
    @Quotient.fintype g.Vertex inferInstance
      (Setoid.FiniteGenerated.setoid pairs) decision
  let vertexDecidableEq : DecidableEq (Setoid.FiniteGenerated.Carrier pairs) :=
    @Quotient.decidableEq g.Vertex (Setoid.FiniteGenerated.setoid pairs) decision
  { Vertex := Setoid.FiniteGenerated.Carrier pairs
    Edge := g.Edge
    vertexFintype := vertexFintype
    vertexDecidableEq := vertexDecidableEq
    edgeFintype := inferInstance
    edgeDecidableEq := inferInstance
    graph := Hypergraph.contract g.graph
    order := ⟨(g.order.vertices.map (Setoid.FiniteGenerated.map pairs)).eraseDups,
      g.order.edges⟩ }

private theorem toTensor_instances [DecidableEq A] [CommSemiring R]
    {V E : Type} (v v' : Fintype V) (dv dv' : DecidableEq V) (e e' : Fintype E)
    (d : Domain A) (I : G → List A → List A → R) (g : Hypergraph G V E n m) :
    @Hypergraph.toTensor G A R V E n m v dv e _ _ d I g =
      @Hypergraph.toTensor G A R V E n m v' dv' e' _ _ d I g := by
  cases Subsingleton.elim v v'
  cases Subsingleton.elim dv dv'
  cases Subsingleton.elim e e'
  rfl

/-- Closing a finite presentation interprets as contraction on a duplicate-free domain. -/
theorem toTensor_contract [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (g : FiniteGraph G (n + k) (m + k)) :
    (contract g).toTensor d I = Tensor.contract d (g.toTensor d I) := by
  calc
    _ = (Hypergraph.contract g.graph).toTensor d I :=
      toTensor_instances _ _ _ _ _ _ d I _
    _ = _ := Hypergraph.toTensor_contract d hd I g.graph

end FiniteGraph

/-- A compact context for an `i`-input, `j`-output hole and `n`-input, `m`-output exterior.
The trailing inputs receive hole outputs; trailing outputs feed hole inputs. -/
abbrev GraphContext (G : Type*) (n m i j : ℕ) := FiniteGraph G (n + j) (m + i)

namespace GraphContext

variable {G A R : Type*} {n m i j : ℕ}

/-- Separate the context and hole carriers and move both hole interfaces into final blocks.
The stable carrier orientation is context first, hole second. -/
abbrev plugOpen (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    FiniteGraph G (n + (j + i)) (m + (j + i)) :=
  let _vertexDecidableEq : DecidableEq (context.Vertex ⊕ hole.Vertex) := Sum.decidableEq
  let _edgeDecidableEq : DecidableEq (context.Edge ⊕ hole.Edge) := Sum.decidableEq
  { Vertex := context.Vertex ⊕ hole.Vertex
    Edge := context.Edge ⊕ hole.Edge
    vertexFintype := inferInstance
    vertexDecidableEq := inferInstance
    edgeFintype := inferInstance
    edgeDecidableEq := inferInstance
    graph := {
      edge := (Hypergraph.stack context.graph hole.graph).edge
      inputs := Tensor.append (Sum.inl ∘ fun a => context.graph.inputs (Fin.castAdd j a))
        (Tensor.append (Sum.inl ∘ fun b => context.graph.inputs (Fin.natAdd n b))
          (Sum.inr ∘ hole.graph.inputs))
      outputs := Tensor.append (Sum.inl ∘ fun a => context.graph.outputs (Fin.castAdd i a))
        (Tensor.append (Sum.inr ∘ hole.graph.outputs)
          (Sum.inl ∘ fun b => context.graph.outputs (Fin.natAdd m b))) }
    order := ⟨context.order.vertices.map Sum.inl ++ hole.order.vertices.map Sum.inr,
      context.order.edges.map Sum.inl ++ hole.order.edges.map Sum.inr⟩ }

/-- Plug by actual quotient gluing of every ordered boundary occurrence.
All closed and isolated quotient classes remain in the finite carrier. -/
def plug (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    FiniteGraph G n m := FiniteGraph.contract (plugOpen context hole)

/-- The map of context vertices into the glued graph; it need not be injective. -/
def contextVertex (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    context.Vertex → (plug context hole).Vertex :=
  Setoid.FiniteGenerated.map (Hypergraph.contractPairs (plugOpen context hole).graph) ∘ Sum.inl

/-- The map of hole vertices into the glued graph; it need not be injective. -/
def holeVertex (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    hole.Vertex → (plug context hole).Vertex :=
  Setoid.FiniteGenerated.map (Hypergraph.contractPairs (plugOpen context hole).graph) ∘ Sum.inr

/-- Context edges retain their independent identities through plugging. -/
def contextEdge (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    context.Edge ↪ (plug context hole).Edge := Function.Embedding.inl

/-- Hole edges retain their independent identities through plugging. -/
def holeEdge (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    hole.Edge ↪ (plug context hole).Edge := Function.Embedding.inr

/-- Every ordered hole output is glued to the corresponding final context input. -/
theorem hole_output_eq (context : GraphContext G n m i j) (hole : FiniteGraph G i j)
    (b : Fin j) :
    holeVertex context hole (hole.graph.outputs b) =
      contextVertex context hole (context.graph.inputs (Fin.natAdd n b)) := by
  symm
  apply Setoid.FiniteGenerated.map_pair
  apply List.mem_ofFn.mpr
  refine ⟨Fin.castAdd i b, ?_⟩
  simp [plugOpen, Tensor.append]

/-- Every ordered hole input is glued to the corresponding final context output. -/
theorem hole_input_eq (context : GraphContext G n m i j) (hole : FiniteGraph G i j)
    (a : Fin i) :
    holeVertex context hole (hole.graph.inputs a) =
      contextVertex context hole (context.graph.outputs (Fin.natAdd m a)) := by
  apply Setoid.FiniteGenerated.map_pair
  apply List.mem_ofFn.mpr
  refine ⟨Fin.natAdd j a, ?_⟩
  simp [plugOpen, Tensor.append]

/-- Plugging keeps each exterior input at its context vertex. -/
@[simp] theorem plug_inputs (context : GraphContext G n m i j) (hole : FiniteGraph G i j)
    (a : Fin n) :
    (plug context hole).graph.inputs a =
      contextVertex context hole (context.graph.inputs (Fin.castAdd j a)) := by
  change Setoid.FiniteGenerated.map _ ((plugOpen context hole).graph.inputs
      (Fin.castAdd (j + i) a)) = _
  simp only [plugOpen, contextVertex, Tensor.append, Fin.append_left]
  rfl

/-- Plugging keeps each exterior output at its context vertex. -/
@[simp] theorem plug_outputs (context : GraphContext G n m i j) (hole : FiniteGraph G i j)
    (a : Fin m) :
    (plug context hole).graph.outputs a =
      contextVertex context hole (context.graph.outputs (Fin.castAdd i a)) := by
  change Setoid.FiniteGenerated.map _ ((plugOpen context hole).graph.outputs
      (Fin.castAdd (j + i) a)) = _
  simp only [plugOpen, contextVertex, Tensor.append, Fin.append_left]
  rfl

/-- The context edge namespace is the left disjoint summand. -/
@[simp] theorem contextEdge_apply (context : GraphContext G n m i j)
    (hole : FiniteGraph G i j) (e : context.Edge) :
    contextEdge context hole e = Sum.inl e := rfl

/-- The hole edge namespace is the right disjoint summand. -/
@[simp] theorem holeEdge_apply (context : GraphContext G n m i j)
    (hole : FiniteGraph G i j) (e : hole.Edge) :
    holeEdge context hole e = Sum.inr e := rfl

/-- Context incidence is transported by its vertex map, retaining ordered repeats. -/
@[simp] theorem edge_contextEdge (context : GraphContext G n m i j)
    (hole : FiniteGraph G i j) (e : context.Edge) :
    (plug context hole).graph.edge (contextEdge context hole e) =
      (context.graph.edge e).mapVertices (contextVertex context hole) := by
  change ((context.graph.edge e).mapVertices Sum.inl).mapVertices
      (Setoid.FiniteGenerated.map (Hypergraph.contractPairs (plugOpen context hole).graph)) = _
  rw [Hyperedge.mapVertices_comp]
  rfl

/-- Hole incidence is transported by its vertex map, retaining ordered repeats. -/
@[simp] theorem edge_holeEdge (context : GraphContext G n m i j)
    (hole : FiniteGraph G i j) (e : hole.Edge) :
    (plug context hole).graph.edge (holeEdge context hole e) =
      (hole.graph.edge e).mapVertices (holeVertex context hole) := by
  change ((hole.graph.edge e).mapVertices Sum.inr).mapVertices
      (Setoid.FiniteGenerated.map (Hypergraph.contractPairs (plugOpen context hole).graph)) = _
  rw [Hyperedge.mapVertices_comp]
  rfl

private theorem eq_append_iff {X : Type*} {a b : ℕ}
    (v : Fin (a + b) → X) (x : Fin a → X) (y : Fin b → X) :
    v = Tensor.append x y ↔ Tensor.left v = x ∧ Tensor.right v = y := by
  rw [eq_comm, Hypergraph.append_eq_iff]
  exact and_congr eq_comm eq_comm

/-- Before gluing, the state sum factors into the context and hole interpretations.
This equality retains raw multiplicities and imposes no well-formedness premise. -/
theorem toTensor_plugOpen [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : G → List A → List A → R)
    (context : GraphContext G n m i j) (hole : FiniteGraph G i j)
    (v : Boundary A (n + (j + i))) (w : Boundary A (m + (j + i))) :
    (plugOpen context hole).toTensor d I v w =
      context.toTensor d I (Tensor.append (Tensor.left v) (Tensor.left (Tensor.right v)))
        (Tensor.append (Tensor.left w) (Tensor.right (Tensor.right w))) *
      hole.toTensor d I (Tensor.right (Tensor.right v)) (Tensor.left (Tensor.right w)) := by
  let _vertexDecidableEq : DecidableEq (context.Vertex ⊕ hole.Vertex) := Sum.decidableEq
  unfold FiniteGraph.toTensor Hypergraph.toTensor
  calc
    _ = d.assignmentSum (fun ρ : context.Vertex ⊕ hole.Vertex → A =>
        (if context.graph.BoundaryMatches (ρ ∘ Sum.inl)
            (Tensor.append (Tensor.left v) (Tensor.left (Tensor.right v)))
            (Tensor.append (Tensor.left w) (Tensor.right (Tensor.right w)))
          then context.graph.value I (ρ ∘ Sum.inl) else 0) *
        (if hole.graph.BoundaryMatches (ρ ∘ Sum.inr)
            (Tensor.right (Tensor.right v)) (Tensor.left (Tensor.right w))
          then hole.graph.value I (ρ ∘ Sum.inr) else 0)) := by
      apply d.assignmentSum_congr
      intro ρ _
      change context.Vertex ⊕ hole.Vertex → A at ρ
      have hb : (plugOpen context hole).graph.BoundaryMatches ρ v w ↔
          context.graph.BoundaryMatches (ρ ∘ Sum.inl)
              (Tensor.append (Tensor.left v) (Tensor.left (Tensor.right v)))
              (Tensor.append (Tensor.left w) (Tensor.right (Tensor.right w))) ∧
            hole.graph.BoundaryMatches (ρ ∘ Sum.inr)
              (Tensor.right (Tensor.right v)) (Tensor.left (Tensor.right w)) := by
        dsimp only [plugOpen]
        simp only [Hypergraph.BoundaryMatches, Hypergraph.comp_append,
          Hypergraph.append_eq_iff, eq_append_iff]
        simp only [Function.comp_def]
        tauto
      have hv : (plugOpen context hole).graph.value I ρ =
          context.graph.value I (ρ ∘ Sum.inl) * hole.graph.value I (ρ ∘ Sum.inr) :=
        Hypergraph.value_stack I context.graph hole.graph ρ
      simp only [hb, hv]
      split_ifs <;> simp_all
    _ = _ := by
      convert d.assignmentSum_mul
        (fun ρ : context.Vertex → A =>
          if context.graph.BoundaryMatches ρ
            (Tensor.append (Tensor.left v) (Tensor.left (Tensor.right v)))
            (Tensor.append (Tensor.left w) (Tensor.right (Tensor.right w)))
          then context.graph.value I ρ else 0)
        (fun ρ : hole.Vertex → A =>
          if hole.graph.BoundaryMatches ρ
            (Tensor.right (Tensor.right v)) (Tensor.left (Tensor.right w))
          then hole.graph.value I ρ else 0) using 1
      congr 1

/-- Actual graph gluing realizes compact tensor plugging on a duplicate-free domain. -/
theorem toTensor_plug [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (context : GraphContext G n m i j) (hole : FiniteGraph G i j) :
    (plug context hole).toTensor d I =
      Tensor.plug d (context.toTensor d I) (hole.toTensor d I) := by
  rw [plug, FiniteGraph.toTensor_contract d hd]
  unfold Tensor.plug
  congr 1
  funext v w
  exact toTensor_plugOpen d I context hole v w

/-- A rule valid on supported graph boundaries remains valid in any compact graph context.
Duplicate-freedom is used by quotient gluing, not by the tensor congruence. -/
theorem plug_congr [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (context : GraphContext G n m i j) {lhs rhs : FiniteGraph G i j}
    (rule : Tensor.EqOn d (lhs.toTensor d I) (rhs.toTensor d I)) :
    Tensor.EqOn d ((plug context lhs).toTensor d I) ((plug context rhs).toTensor d I) := by
  rw [toTensor_plug d hd, toTensor_plug d hd]
  exact Tensor.plug_congr (Tensor.EqOn.refl d _) rule

/-- Graph-semantic rule equality is stable under actual compact-context replacement. -/
theorem plug_semanticEq [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (context : GraphContext G n m i j) {lhs rhs : FiniteGraph G i j}
    (rule : Hypergraph.SemanticEq d I lhs.graph rhs.graph) :
    Hypergraph.SemanticEq d I (plug context lhs).graph (plug context rhs).graph :=
  plug_congr d hd I context rule

end GraphContext
end TensorLean
