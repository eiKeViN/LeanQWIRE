/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Syntax
public import TensorLean.Graph.Presentation
public import ForMathlib.Basic.PEquiv

/-!
# Partial frontier reconstruction of typed diagrams

The candidate builder follows directed edges whose input ports are present on the current
wire frontier. It inserts a permutation, the selected generator and identities on bypass
wires, then continues with the new frontier. The no-edge case reconstructs an arbitrary
wire permutation. This is candidate generation only: isolated vertices and other graph
information are not by themselves certificates of a successful reconstruction. The caller
must compare the resulting term graph with the original graph using the checked T4 API.
-/

@[expose] public section

universe u v w

namespace TensorLean.AProp

namespace Reconstruction

variable {G : Type u}

/-- Transport a candidate only after computing the two boundary-size equalities. Computing
the witnesses with the sizes keeps closed proposals reducible during kernel evaluation. -/
def castTo {n m : ℕ} (n' m' : ℕ) (t : AProp G n m) : Option (AProp G n' m') :=
  if hn : n = n' then
    if hm : m = m' then some (t.cast hn hm) else none
  else none

/-- Avoid constructing quotient gluings for sequential identity units. This optimization
only shapes an untrusted proposal; the reconstructed graph is still independently checked. -/
def smartCompose {n m k : ℕ} (left : AProp G n m) (right : AProp G m k) :
    AProp G n k :=
  match left, right with
  | .identity _, right => right
  | left, .identity _ => left
  | left, right => .compose left right

/-- Omit zero-wire identity factors instead of enlarging the generated graph presentation. -/
def smartStack {n m p q : ℕ} (left : AProp G n m) (right : AProp G p q) :
    AProp G (n + p) (m + q) :=
  match left, right with
  | .identity 0, right =>
      match castTo _ _ right with
      | some t => t
      | none => .stack (.identity 0) right
  | left, .identity 0 => left
  | left, right => .stack left right

/-- Represent an identity port bijection by an identity node, so later composition can
remove it before graph translation introduces quotient carriers. -/
def smartPermutation {n m : ℕ} (ports : Fin n ≃ Fin m) : AProp G n m :=
  if hn : n = m then
    if ports = finCongr hn then (AProp.identity (G := G) n).cast rfl hn
    else .permutation ports
  else .permutation ports

variable {V : Type v} [DecidableEq V]

/-- Propose a bijection of ordered list positions by equal vertex names. Repeated or missing
names may prevent this first-match proposal from becoming a total partial equivalence. -/
def permutationBetween (xs ys : List V) : Option (Fin xs.length ≃ Fin ys.length) :=
  let pairs := (List.finRange xs.length).filterMap fun i =>
    ((List.finRange ys.length).find? (fun j => xs[i] = ys[j])).map fun j => (i, j)
  match (⊥ : Fin xs.length ≃. Fin ys.length).insertPairs pairs with
  | none => none
  | some p => p.toEquiv?

variable {G : Type u} {E : Type w} [DecidableEq E] {n m : ℕ}

/-- Reconstruct an edge-ordered candidate between two finite wire frontiers.
Each step selects the first edge whose ordered input ports can be exposed on the frontier;
it does not backtrack over edge orders. Every extraction consumes one unit of fuel. Failure
asserts no nonexistence result, and returned syntax must still be checked against the input. -/
def fromFrontier (g : Hypergraph G V E n m) :
    ℕ → List E → (inputs outputs : List V) →
      Option (AProp G inputs.length outputs.length)
  | _, [], inputs, outputs =>
      match permutationBetween inputs outputs with
      | none => none
      | some e => some (smartPermutation e)
  | 0, _ :: _, _, _ => none
  | fuel + 1, remaining, inputs, outputs =>
      let selected : Option ((frontier : List V) ×
          (AProp G inputs.length frontier.length × List E)) :=
        remaining.findSome? fun e =>
          let edge := g.edge e
          let bypass := inputs.filter (fun x => x ∉ edge.inputs)
          let prepared := edge.inputs ++ bypass
          let frontier := edge.outputs ++ bypass
          match permutationBetween inputs prepared with
          | none => none
          | some order =>
              match castTo inputs.length (edge.inputs.length + bypass.length)
                  (smartPermutation order) with
              | none => none
              | some reorder =>
                  let layer := smartStack
                    (.generator edge.label edge.inputs.length edge.outputs.length)
                    (.identity bypass.length)
                  match castTo inputs.length frontier.length (smartCompose reorder layer) with
                  | none => none
                  | some initial => some ⟨frontier, initial, remaining.erase e⟩
      match selected with
      | none => none
      | some ⟨frontier, initial, rest⟩ =>
          match fromFrontier g fuel rest frontier outputs with
          | none => none
          | some suffix => some (smartCompose initial suffix)

end Reconstruction

/-- Propose a typed diagram by directed frontier extraction. All edges in the selected order
are considered, but malformed orders or unsupported graph shapes may fail conservatively.
`some t` alone does not establish that `t` represents the original graph. -/
def reconstructCandidate {G : Type u} {n m : ℕ} (p : FiniteGraph G n m)
    (fuel : ℕ := p.order.edges.length) : Option (AProp G n m) :=
  match Reconstruction.fromFrontier p.graph fuel p.order.edges
      (List.ofFn p.graph.inputs) (List.ofFn p.graph.outputs) with
  | none => none
  | some t => Reconstruction.castTo n m t

end TensorLean.AProp
