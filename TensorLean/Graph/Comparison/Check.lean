/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Comparison.Basic
public import ForMathlib.Basic.PEquiv

/-!
# Checked isomorphism candidates

Candidate generation can use any search strategy. This module first checks totality of its
two partial bijections and then rechecks every ordered port and boundary. Returned shapes
therefore carry the full structural guarantee independently of candidate enumeration.
-/

@[expose] public section

namespace TensorLean.Hypergraph

variable {G H V W E F : Type*} {n m : ℕ}

namespace IsoShape

/-- The incidence and boundary conditions rechecked after candidate bijections are total. -/
def Compatible (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (vertices : V ≃ W) (edges : E ≃ F) : Prop :=
  (∀ e, (h.edge (edges e)).inputs = (g.edge e).inputs.map vertices ∧
    (h.edge (edges e)).outputs = (g.edge e).outputs.map vertices) ∧
  (∀ i, h.inputs i = vertices (g.inputs i)) ∧
  (∀ i, h.outputs i = vertices (g.outputs i))

instance [Fintype E] [DecidableEq W] (g : Hypergraph G V E n m)
    (h : Hypergraph H W F n m) (vertices : V ≃ W) (edges : E ≃ F) :
    Decidable (Compatible g h vertices edges) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop) ∧ (_ : Prop)))

instance [Fintype E] {g : Hypergraph G V E n m} {h : Hypergraph H W F n m}
    (s : IsoShape g h) (r : G → H → Prop) [DecidableRel r] :
    Decidable (s.LabelsRelated r) :=
  inferInstanceAs (Decidable (∀ e, r (g.edge e).label (h.edge (s.edges e)).label))

end IsoShape

/-- Recheck all incidence and boundaries of two supplied, already bijective maps. -/
def checkIsoShapeOfEquivs [Fintype E] [DecidableEq W]
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (vertices : V ≃ W) (edges : E ≃ F) : Option (IsoShape g h) :=
  if hs : IsoShape.Compatible g h vertices edges then
    some {
      vertices := vertices
      edges := edges
      edge_inputs_eq := fun e => (hs.1 e).1
      edge_outputs_eq := fun e => (hs.1 e).2
      inputs_eq := hs.2.1
      outputs_eq := hs.2.2 }
  else none

/-- A failed structural guard cannot yield a shape through the checked acceptance path. -/
@[simp] theorem checkIsoShapeOfEquivs_isSome [Fintype E] [DecidableEq W]
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (vertices : V ≃ W) (edges : E ≃ F) :
    (checkIsoShapeOfEquivs g h vertices edges).isSome = true ↔
      IsoShape.Compatible g h vertices edges := by
  unfold checkIsoShapeOfEquivs
  split <;> simp_all

/-- Promote both partial bijections and check every structural equation before accepting. -/
def checkIsoShape [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq W]
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (vertices : V ≃. W) (edges : E ≃. F) : Option (IsoShape g h) :=
  match vertices.toEquiv?, edges.toEquiv? with
  | some vertices', some edges' => checkIsoShapeOfEquivs g h vertices' edges'
  | _, _ => none

/-- Exact-label checking produces an actual graph isomorphism, not a Boolean assertion. -/
def checkIso [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq W] [DecidableEq G]
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m)
    (vertices : V ≃. W) (edges : E ≃. F) : Option (Iso g h) :=
  match checkIsoShape g h vertices edges with
  | some s => if hr : s.LabelsRelated Eq then some (s.toIso hr) else none
  | none => none

/-- The exact candidate-test Boolean reports only a successful proof-producing check. -/
def isoCandidateTest [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq W] [DecidableEq G]
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m)
    (vertices : V ≃. W) (edges : E ≃. F) : Bool :=
  (checkIso g h vertices edges).isSome

/-- Candidate acceptance implies exact graph isomorphism; rejection makes no completeness claim. -/
theorem isoCandidateTest_sound [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq W] [DecidableEq G]
    (g : Hypergraph G V E n m) (h : Hypergraph G W F n m)
    (vertices : V ≃. W) (edges : E ≃. F)
    (accepted : isoCandidateTest g h vertices edges = true) : Isomorphic g h := by
  obtain ⟨i, _⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨i⟩

end TensorLean.Hypergraph
