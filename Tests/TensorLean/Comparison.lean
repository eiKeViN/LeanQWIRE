/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean

/-!
# Checked comparison consumers

Independent examples distinguish complete structural certificates, delayed generator
relations and tensor equality. Finite candidate tests exercise both acceptance and rejection.
-/

namespace TensorLean.Tests.Comparison

open TensorLean TensorLean.Hypergraph

/-- Repeated ports, differently labelled edges, ordered boundaries and an isolated vertex. -/
private def network : Hypergraph Nat (Fin 4) (Fin 2) 2 1 where
  edge := ![⟨3, [0, 0], [1]⟩, ⟨5, [1], [2]⟩]
  inputs := ![0, 2]
  outputs := ![1]

private def vertexRename : Fin 4 ≃ Fin 4 := Equiv.swap 0 2
private def edgeRename : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private def renamed := (network.mapVertices vertexRename).reindexEdges edgeRename.symm

example : isoCandidateTest network renamed vertexRename.toPEquiv edgeRename.toPEquiv = true :=
  by decide

private def checkedIso : Iso network renamed :=
  (checkIso network renamed vertexRename.toPEquiv edgeRename.toPEquiv).get (by decide)

/-- The actual accepted certificate gives universal tensor equality, including raw domains. -/
example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : Nat → List A → List A → R) :
    renamed.toTensor d I = network.toTensor d I := checkedIso.toTensor_eq d I

example : Isomorphic network renamed :=
  isoCandidateTest_sound network renamed vertexRename.toPEquiv edgeRename.toPEquiv (by decide)

/-- Correct incidence does not excuse an unmapped isolated vertex. -/
private def incompleteVertices : Fin 4 ≃. Fin 4 :=
  ((⊥ : Fin 4 ≃. Fin 4).insertPairs [(0, 2), (1, 1), (2, 0)]).get (by decide)

example : (checkIsoShape network renamed incompleteVertices edgeRename.toPEquiv).isSome =
    false := by decide

/-- A genuine bijection still fails if it contradicts ordered boundary positions. -/
example : (checkIsoShape network renamed (PEquiv.refl (Fin 4))
    edgeRename.toPEquiv).isSome = false := by decide

/-- Source and target edge identities cannot be silently identified or omitted. -/
example : (checkIsoShape network renamed vertexRename.toPEquiv
    (PEquiv.single 0 1)).isSome = false := by decide

private def changedLabels := renamed.mapLabels (fun n => n + 2)

example : (checkIsoShape network changedLabels vertexRename.toPEquiv
    edgeRename.toPEquiv).isSome = true := by decide

example : isoCandidateTest network changedLabels vertexRename.toPEquiv edgeRename.toPEquiv =
    false := by decide

private def parityShape : IsoShape network changedLabels :=
  (checkIsoShape network changedLabels vertexRename.toPEquiv edgeRename.toPEquiv).get
    (by decide)

private theorem parityLabels : parityShape.LabelsRelated
    (fun a b : Nat => a % 2 = b % 2) := by
  intro e
  refine Fin.cases (by decide) (fun i => ?_) e
  have hi : i = 0 := Fin.eq_zero i
  subst i
  decide

example : RelIsomorphic (fun a b : Nat => a % 2 = b % 2) network changedLabels :=
  parityShape.toRelIsomorphic parityLabels

private def parityScore : Nat → List Nat → List Nat → Nat :=
  fun label xs ys => label % 2 + xs.sum + ys.sum

/-- A nontrivial label relation closes the semantic bridge without exact label equality. -/
example (d : Domain Nat) : changedLabels.toTensor d parityScore =
    network.toTensor d parityScore :=
  parityShape.toTensor_eq parityLabels d parityScore parityScore
    (fun _ _ h _ _ _ _ => by simp only [parityScore, h])

example : (parityShape.checkLabels (fun a b : Nat => a % 2 = b % 2)
    (fun a b => decide (a % 2 = b % 2))
    (fun _ _ h => of_decide_eq_true h)).isSome = true := by decide

/-- Even a sound filter can reject: failed search/filtering is not an inequivalence proof. -/
example : (parityShape.checkLabels (fun a b : Nat => a % 2 = b % 2)
    (fun _ _ => false) (fun _ _ h => (Bool.false_ne_true h).elim)).isSome = false := by decide

/-- Edge port order is checked independently of labels, arity and the boundary order. -/
private def portOrder (reverse : Bool) : Hypergraph Nat (Fin 2) (Fin 1) 2 0 where
  edge _ := ⟨7, if reverse then [1, 0] else [0, 1], []⟩
  inputs := id
  outputs := Fin.elim0

example : (checkIsoShape (portOrder false) (portOrder true)
    (PEquiv.refl (Fin 2)) (PEquiv.refl (Fin 1))).isSome = false := by decide

/-- Ordered boundary repetition is checked, including graphs with no edges. -/
private def boundary (split : Bool) : Hypergraph Nat (Fin 2) (Fin 0) 2 0 where
  edge := Fin.elim0
  inputs := if split then ![0, 1] else ![0, 0]
  outputs := Fin.elim0

example : (checkIsoShape (boundary false) (boundary true)
    (PEquiv.refl (Fin 2)) (PEquiv.refl (Fin 0))).isSome = false := by decide

private def parallel : Hypergraph Nat (Fin 0) (Fin 2) 0 0 where
  edge _ := ⟨3, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private def scalar : Hypergraph Nat (Fin 0) (Fin 1) 0 0 where
  edge _ := ⟨3, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

example : (checkIsoShape parallel scalar (PEquiv.refl (Fin 0))
    (PEquiv.single 0 0)).isSome = false := by decide

private def isolated (n : Nat) : Hypergraph Nat (Fin n) (Fin 0) 0 0 where
  edge := Fin.elim0
  inputs := Fin.elim0
  outputs := Fin.elim0

example : (checkIsoShape (isolated 1) (isolated 0)
    (⊥ : Fin 1 ≃. Fin 0) (PEquiv.refl (Fin 0))).isSome = false := by decide

example : isoCandidateTest (isolated 0) (isolated 0)
    (PEquiv.refl (Fin 0)) (PEquiv.refl (Fin 0)) = true := by decide

/-- Labels may carry arbitrary mathematical parameters without decidable equality. -/
private def parameterShape {P Q : Type*} (a : P) (b : Q) :
    IsoShape (network.mapLabels (fun _ => a)) (renamed.mapLabels (fun _ => b)) :=
  (checkIsoShape (network.mapLabels (fun _ => a)) (renamed.mapLabels (fun _ => b))
    vertexRename.toPEquiv edgeRename.toPEquiv).get (by rfl)

example {P Q : Type*} (a : P) (b : Q) (r : P → Q → Prop) (hab : r a b) :
    RelIsomorphic r (network.mapLabels (fun _ => a)) (renamed.mapLabels (fun _ => b)) :=
  (parameterShape a b).toRelIsomorphic (fun _ => hab)

/-- Source-guided search finds the actual vertex and edge renamings. -/
example : (findIsoShapeBy (fun a b : Nat => decide (a = b)) network renamed).isSome =
    true := by decide

example : isoPartialTest network renamed = true := by decide
example : isoPartialTest network changedLabels = false := by decide

/-- The complete public Boolean interface produces the universal semantic conclusion. -/
example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (I : Nat → List A → List A → R) :
    renamed.toTensor d I = network.toTensor d I :=
  isoPartialTest_toTensor network renamed {} (by decide) d I

example : (findRelIsoBy (fun a b : Nat => a % 2 = b % 2)
    (fun a b => decide (a % 2 = b % 2)) (fun _ _ h => of_decide_eq_true h)
    network changedLabels).isSome = true := by decide

example : (findIsoShapeBy (fun a b : Nat => decide (a = b)) network changedLabels).isSome =
    false := by decide

example : (findIsoShapeBy (fun a b : Nat => decide (a % 2 = b % 2))
    network changedLabels).isSome = true := by decide

example : (findIsoShape (portOrder false) (portOrder true)).isSome = false := by decide
example : (findIsoShape (boundary false) (boundary true)).isSome = false := by decide
example : (findIsoShape parallel scalar).isSome = false := by decide
example : (findIsoShape (isolated 1) (isolated 0)).isSome = false := by decide
example : (findIsoShape (isolated 0) (isolated 0)).isSome = true := by decide

/-- A zero budget rejects an existing isomorphism conservatively. -/
example : (findIsoShapeByReport (fun a b : Nat => decide (a = b)) network renamed
    { maxSteps := 0 }).result.isSome = false := by decide

example : (findIsoShapeByReport (fun a b : Nat => decide (a = b)) network renamed
    { maxSteps := 0 }).exhausted = true := by decide

/-- Omitting a closed vertex from a supplied order cannot produce a false certificate. -/
example : (findIsoShapeByWith (fun a b : Nat => decide (a = b))
    ⟨[0, 1, 2], [0, 1]⟩ (.fin 4 2) network renamed).isSome = false := by decide

/-- Missing edge identities are also rejected by the independent final checker. -/
example : (findIsoShapeByWith (fun a b : Nat => decide (a = b))
    ⟨[0, 1, 2, 3], [0]⟩ (.fin 4 2) network renamed).isSome = false := by decide

/-- Parallel identical edges have several bijections; first-success search checks one. -/
example : (findIsoShapeByReport (fun a b : Nat => decide (a = b))
    parallel parallel).checkedCandidates = 1 := by decide

/-- Explicit orders support different carrier types, including closed scalar components. -/
private def unitScalar : Hypergraph Nat Unit Unit 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

private def finScalar : Hypergraph Nat (Fin 1) (Fin 1) 0 0 where
  edge _ := ⟨7, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

example : (findIsoShapeByWith (fun a b : Nat => decide (a = b))
    (.ofEquivs finOneEquiv.symm finOneEquiv.symm) (.fin 1 1)
    unitScalar finScalar).isSome = true := by decide

private def differentCarriers : Iso unitScalar finScalar :=
  (checkIso unitScalar finScalar finOneEquiv.symm.toPEquiv finOneEquiv.symm.toPEquiv).get
    (by decide)

example (d : Domain Nat) (I : Nat → List Nat → List Nat → Nat) :
    finScalar.toTensor d I = unitScalar.toTensor d I := differentCarriers.toTensor_eq d I

example : unitScalar.toTensor (⟨[2, 2, 5]⟩ : Domain Nat) (fun label _ _ => label)
    ![] ![] = 21 := by decide

end TensorLean.Tests.Comparison
