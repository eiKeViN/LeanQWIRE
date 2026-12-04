/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean

/-!
# Checked graph rewrite consumers

Occurrences are incidence embeddings rather than syntax-tree positions. Acceptance must
retain the selected occurrence, the entire context and every closed quotient class.
-/

namespace TensorLean.Tests.Rewriting

open TensorLean TensorLean.Hypergraph

private def h : AProp Nat 1 1 := .generator 7 1 1
private def k : AProp Nat 1 1 := .generator 8 1 1
private def relatedH : AProp Nat 1 1 := .generator 9 1 1
private def hh : AProp Nat 1 1 := .compose h h

/-- TensorRocq's Clifford+T test: the two matched boxes cross a swap and two stacks. -/
private def crossing : AProp Nat 2 2 :=
  .compose (.compose (.stack h (.identity 1)) (.swap 1 1))
    (.stack (.identity 1) h)

private def serial : AProp Nat 1 1 := .compose h h
private def bypass : AProp Nat 2 2 := .stack hh (.identity 1)

private def sourceBypassGraph : Hypergraph Nat (Fin 4) (Fin 2) 2 2 where
  edge := ![⟨7, [0], [1]⟩, ⟨7, [1], [2]⟩]
  inputs := ![0, 3]
  outputs := ![2, 3]

private abbrev sourceBypass := FiniteGraph.ofGraph sourceBypassGraph (.fin 4 2)

private def singleGraph : Hypergraph Nat (Fin 2) (Fin 1) 1 1 where
  edge _ := ⟨7, [0], [1]⟩
  inputs := ![0]
  outputs := ![1]

private abbrev single := FiniteGraph.ofGraph singleGraph (.fin 2 1)

private def sourceOccurrence : EmbeddingShape single.graph sourceBypass.graph where
  vertices := ⟨(![1, 2] : Fin 2 → Fin 4), by
    change ∀ a b : Fin 2, (![1, 2] : Fin 2 → Fin 4) a = (![1, 2] : Fin 2 → Fin 4) b → a = b
    decide⟩
  edges := ⟨(fun _ : Fin 1 => (1 : Fin 2)), fun a b _ =>
    @Subsingleton.elim (Fin 1) inferInstance a b⟩
  edge_inputs_eq _ := rfl
  edge_outputs_eq _ := rfl

/-- A genuine isolate sits beside a matched box; replacing that box must retain it. -/
private def isolatedHostGraph : Hypergraph Nat (Fin 3) (Fin 1) 1 1 where
  edge _ := ⟨7, [0], [1]⟩
  inputs := ![0]
  outputs := ![1]

private abbrev isolatedHost := FiniteGraph.ofGraph isolatedHostGraph (.fin 3 1)

/-- A compact hole can share its input and output vertex and repeat ordered ports. -/
private def sharedGraph : Hypergraph Nat (Fin 1) (Fin 1) 2 1 where
  edge _ := ⟨7, [0, 0], [0]⟩
  inputs := ![0, 0]
  outputs := ![0]

private abbrev shared := FiniteGraph.ofGraph sharedGraph (.fin 1 1)

private def sharedHostGraph : Hypergraph Nat (Fin 2) (Fin 1) 2 1 where
  edge _ := ⟨7, [0, 0], [0]⟩
  inputs := ![0, 0]
  outputs := ![0]

private abbrev sharedHost := FiniteGraph.ofGraph sharedHostGraph (.fin 2 1)

/-- Matching the two selected edges would remove an interior still used by another edge. -/
private def danglingHostGraph : Hypergraph Nat (Fin 4) (Fin 3) 1 1 where
  edge := ![⟨7, [0], [1]⟩, ⟨7, [1], [2]⟩, ⟨9, [1], [3]⟩]
  inputs := ![0]
  outputs := ![2]

private abbrev danglingHost := FiniteGraph.ofGraph danglingHostGraph (.fin 4 3)

/-- A nonconvex match remains valid when all contacts are exposed hole-boundary vertices. -/
private def nonconvexHostGraph : Hypergraph Nat (Fin 4) (Fin 3) 1 1 where
  edge := ![⟨7, [0], [1]⟩, ⟨9, [1], [2]⟩, ⟨7, [2], [3]⟩]
  inputs := ![0]
  outputs := ![3]

private abbrev nonconvexHost := FiniteGraph.ofGraph nonconvexHostGraph (.fin 4 3)

private def scalarGraph : Hypergraph Nat (Fin 0) (Fin 1) 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private abbrev scalar := FiniteGraph.ofGraph scalarGraph (.fin 0 1)

private def doubleScalarGraph : Hypergraph Nat (Fin 0) (Fin 2) 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private abbrev doubleScalar := FiniteGraph.ofGraph doubleScalarGraph (.fin 0 2)

private def firstScalarOccurrence : EmbeddingShape scalar.graph doubleScalar.graph where
  vertices := Function.Embedding.refl _
  edges := ⟨(fun _ : Fin 1 => (0 : Fin 2)), fun a b _ =>
    @Subsingleton.elim (Fin 1) inferInstance a b⟩
  edge_inputs_eq _ := rfl
  edge_outputs_eq _ := rfl

private def scalarContext : GraphContext Nat 0 0 0 0 := scalar
private def scalarPlug := GraphContext.plug scalarContext scalar

/-- The complete graph has an automorphism exchanging these equal-labelled scalar edges. -/
private def wrongOccurrenceIso :=
  (findIsoWith scalarPlug.order doubleScalar.order scalarPlug.graph doubleScalar.graph).get
    (by decide +kernel)

private def closedVertexGraph : Hypergraph Nat (Fin 1) (Fin 0) 0 0 where
  edge := Fin.elim0
  inputs := Fin.elim0
  outputs := Fin.elim0

private abbrev closedVertex := FiniteGraph.ofGraph closedVertexGraph (.fin 1 0)

/-- Predecessor extraction separates the earlier box and the untouched wire. -/
example :
    ((Decomposition.analyze sourceBypass [(1 : Fin 2)]).beforeEdges.map
      (fun e : Fin 2 => e.val)) = [0] ∧
    ((Decomposition.analyze sourceBypass [(1 : Fin 2)]).afterEdges.map
      (fun e : Fin 2 => e.val)) = [] ∧
    ((Decomposition.analyze sourceBypass [(1 : Fin 2)]).sourceInputs.map
      (fun v : Fin 4 => v.val)) = [1] ∧
    ((Decomposition.analyze sourceBypass [(1 : Fin 2)]).sourceOutputs.map
      (fun v : Fin 4 => v.val)) = [2] ∧
    ((Decomposition.analyze sourceBypass [(1 : Fin 2)]).bypass.map
      (fun v : Fin 4 => v.val)) = [3] := by decide

example : (Decomposition.sandwichCandidate sourceBypass single sourceOccurrence).isSome =
    true := by decide +kernel

private def sourceSandwich :=
  (Decomposition.sandwichCandidate sourceBypass single sourceOccurrence).get (by decide +kernel)

example : sourceSandwich.k = 1 := by decide
example : (AProp.reconstructSandwich sourceSandwich).isSome = true := by decide +kernel

private def sourceSandwichTerms :=
  (AProp.reconstructSandwich sourceSandwich).get (by decide +kernel)

/-- The independently reconstructed source surrounds recover the entire bypass host. -/
example : (AProp.checkReconstruction sourceBypass
    (sourceSandwichTerms.context.plug h)).isSome = true := by decide +kernel

example : (AProp.rewrite crossing hh (.identity 1)).isSome = true := by decide +kernel
example : (AProp.rewrite serial hh (.identity 1)).isSome = true := by decide +kernel
example : (AProp.rewrite bypass hh (.identity 1)).isSome = true := by decide +kernel

private def crossingResult :=
  (AProp.rewrite crossing hh (.identity 1)).get (by decide +kernel)

/-- The accepted replacement has the expected complete swap graph. -/
example : (AProp.checkReconstruction crossingResult.term.toGraph (.swap 1 1)).isSome =
    true := by decide +kernel

private def crossingSwap :=
  (AProp.checkReconstruction crossingResult.term.toGraph (.swap 1 1)).get (by decide +kernel)

private theorem crossingFromInvolution {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R)
    (involution : AProp.SemanticEq d I hh (.identity 1)) :
    AProp.SemanticEq d I crossing (.swap 1 1) := by
  have ht : crossingSwap.term = .swap 1 1 :=
    AProp.checkReconstruction_term (Option.some_get (by decide +kernel)).symm
  have hs : AProp.SemanticEq d I crossingResult.term (.swap 1 1) := by
    simpa only [ht] using crossingSwap.roundTrip_semanticEq d hd I
  exact (crossingResult.semanticEq d hd I involution).trans hs

private def booleans : Domain Bool := ⟨[false, true]⟩
private def flip : Nat → List Bool → List Bool → Nat :=
  fun _ xs ys => if ys = xs.map Bool.not then 1 else 0

/-- The local rule is proved for an actual interpretation before rewriting the crossing. -/
private theorem flipInvolution : AProp.SemanticEq booleans flip hh (.identity 1) := by
  intro v w _ _
  have hv : v = ![v 0] := by
    funext a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    rfl
  have hw : w = ![w 0] := by
    funext a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    rfl
  rw [hv, hw]
  cases v 0 <;> cases w 0 <;> decide +kernel

example : AProp.SemanticEq booleans flip crossing (.swap 1 1) :=
  crossingFromInvolution booleans (by simp [Domain.WellFormed, booleans]) flip flipInvolution

/-- Distinct serial occurrences yield differently labelled output graphs. -/
example : (AProp.rewrite serial h k 0).isSome = true := by decide +kernel
example : (AProp.rewrite serial h k 1).isSome = true := by decide +kernel
example : (AProp.rewrite serial h k 2).isSome = false := by decide +kernel

private def firstResult := (AProp.rewrite serial h k 0).get (by decide +kernel)
private def secondResult := (AProp.rewrite serial h k 1).get (by decide +kernel)

example : (AProp.checkReconstruction firstResult.term.toGraph secondResult.term).isSome =
    false := by decide +kernel

example : (AProp.rewrite firstResult.term h k).isSome = true := by decide +kernel

private def twiceResult := (AProp.rewrite firstResult.term h k).get (by decide +kernel)

example : (AProp.checkReconstruction twiceResult.term.toGraph (.compose k k)).isSome =
    true := by decide +kernel

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R)
    (rule : AProp.SemanticEq d I h k) : AProp.SemanticEq d I serial twiceResult.term :=
  (firstResult.semanticEq d hd I rule).trans (twiceResult.semanticEq d hd I rule)

/-- Shape alone never discharges the exact generator-label obligation. -/
example : (GraphRewrite.decompose k.toGraph serial.toGraph).isSome = false :=
  by decide +kernel

/-- Generator equivalence may relate different exact labels; acceptance retains that obligation. -/
private abbrev parity (a b : Nat) : Prop := a % 2 = b % 2
private def parityShape :=
  (GraphRewrite.decomposeShapeBy (fun a b => decide (parity a b))
    h.toGraph relatedH.toGraph).get (by decide +kernel)

private theorem parityLabels : parityShape.shape.LabelsRelated parity := by decide +kernel

example : (GraphRewrite.decompose h.toGraph relatedH.toGraph).isSome = false :=
  by decide +kernel

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R)
    (compatible : ∀ a b, parity a b → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I a xs ys = I b xs ys)
    (rhs : FiniteGraph Nat 1 1)
    (rule : Tensor.EqOn d (h.toGraph.toTensor d I) (rhs.toTensor d I)) :
    Tensor.EqOn d (relatedH.toGraph.toTensor d I)
      ((GraphContext.plug parityShape.context rhs).toTensor d I) :=
  parityShape.replace_semanticEq parityLabels d hd I compatible rule

example : (GraphRewrite.decompose hh.toGraph danglingHost).isSome = false :=
  by decide +kernel

/-- Whole-host isomorphism cannot silently select another equal-labelled occurrence. -/
example : (GraphRewrite.checkDecomposition firstScalarOccurrence scalarContext
    wrongOccurrenceIso).isSome = false := by decide +kernel

example : (GraphRewrite.decomposeAt scalar doubleScalar firstScalarOccurrence).isSome =
    true := by decide +kernel

example : (GraphRewrite.decompose (AProp.stack h h).toGraph nonconvexHost).isSome = true :=
  by decide +kernel

example : (GraphRewrite.decompose h.toGraph isolatedHost).isSome = true := by decide +kernel
private def isolatedDecomposition :=
  (GraphRewrite.decompose h.toGraph isolatedHost).get (by decide +kernel)

example : Fintype.card (isolatedDecomposition.replace k.toGraph).Vertex = 3 :=
  by decide +kernel

example : (GraphRewrite.decompose shared sharedHost).isSome = true := by decide +kernel
private def sharedDecomposition :=
  (GraphRewrite.decompose shared sharedHost).get (by decide +kernel)

example : Fintype.card (sharedDecomposition.replace shared).Vertex = 2 := by decide +kernel

/-- The empty graph and a nullary generator remain actual graphs with different edge sets. -/
example : (GraphRewrite.decompose (FiniteGraph.identity (G := Nat) 0) scalar).isSome =
    true := by decide +kernel
example : (GraphRewrite.decompose scalar scalar).isSome = true := by decide +kernel
example : (GraphRewrite.decompose scalar (FiniteGraph.identity (G := Nat) 0)).isSome =
    false := by decide +kernel

/-- A closed vertex inside the selected hole belongs to that hole, rather than its context. -/
example : (GraphRewrite.decompose closedVertex closedVertex).isSome = true := by decide +kernel

example : (AProp.rewrite (.identity 0 : AProp Nat 0 0) (.identity 0)
    (.generator 7 0 0)).isSome = true := by decide +kernel

/-- A closed class is retained by graph cutting and rejected by incomplete term extraction. -/
example : (AProp.rewrite (.compose (.cup 1) (.cap 1) : AProp Nat 0 0)
    (.identity 0) (.identity 0)).isSome = false := by decide +kernel

/-- A supplied semantic certificate remains usable for abstract parameters with no equality test. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    {n m i j : Nat} {lhs : FiniteGraph G i j} {host : FiniteGraph G n m}
    (D : GraphRewrite.Decomposition lhs host) (rhs : FiniteGraph G i j)
    (d : Domain A) (hd : d.WellFormed) (I : G → List A → List A → R)
    (rule : Tensor.EqOn d (lhs.toTensor d I) (rhs.toTensor d I)) :
    Tensor.EqOn d (host.toTensor d I) ((D.replace rhs).toTensor d I) :=
  D.replace_semanticEq d hd I rule

/-- Term-level certificates also separate executable label search from semantic use. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    {n m i j : Nat} {target : AProp G n m} {lhs rhs : AProp G i j}
    (r : AProp.RewriteResult target lhs rhs) (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (rule : AProp.SemanticEq d I lhs rhs) :
    AProp.SemanticEq d I target r.term := r.semanticEq d hd I rule

/-- Semantic certificates do not require deciding equality of generator parameters. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    {n m i j : Nat} (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (context : GraphContext G n m i j)
    (lhs rhs : FiniteGraph G i j)
    (rule : Tensor.EqOn d (lhs.toTensor d I) (rhs.toTensor d I)) :
    Tensor.EqOn d ((GraphContext.plug context lhs).toTensor d I)
      ((GraphContext.plug context rhs).toTensor d I) :=
  GraphContext.plug_congr d hd I context rule

private def loopContext : GraphContext Nat 0 0 1 1 := FiniteGraph.identity 1
private def wire : FiniteGraph Nat 1 1 := FiniteGraph.identity 1
private def duplicates : Domain Nat := ⟨[7, 7]⟩
private def one : Nat → List Nat → List Nat → Nat := fun _ _ _ => 1

/-- Gluing a repeated interface really closes a vertex class, retaining its scalar sum. -/
example : Fintype.card (GraphContext.plug loopContext wire).Vertex = 1 := by decide

/-- Raw enumeration duplicates obstruct the graph-gluing formula without its WF premise. -/
example : (GraphContext.plug loopContext wire).toTensor duplicates one ![] ![] = 2 ∧
    Tensor.plug duplicates (loopContext.toTensor duplicates one)
      (wire.toTensor duplicates one) ![] ![] = 16 := by decide +kernel

example : ¬ duplicates.WellFormed := by simp [Domain.WellFormed, duplicates]

end TensorLean.Tests.Rewriting
