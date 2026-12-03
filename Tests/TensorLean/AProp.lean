/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean

/-!
# Typed diagram consumers

Arity-polymorphic generators, selected-domain contraction and compact structure are used
through the public entry point. Labels may contain mathematical parameters without
decidable equality. Graph bridges are observed only on the selected boundary support.
-/

namespace TensorLean.Tests.AProp

open TensorLean

private def selected : Domain Nat := ⟨[1, 2]⟩

private def score : Nat → List Nat → List Nat → Nat :=
  fun label xs ys => label + xs.sum + ys.sum

/-- The first generator changes two wires to one; the second layer produces three. -/
private def mixed : AProp Nat 2 3 :=
  .compose (.generator 7 2 1) (.stack (.generator 8 1 2) (.generator 9 0 1))

example : mixed.eval selected score ![1, 2] ![2, 1, 2] = 3168 := by decide

/-- The same label can occur at unrelated arities. -/
example : (.stack (.generator 7 2 3) (.generator 7 0 1) : AProp Nat 2 4).size = 3 := rfl

/-- Swaps move whole ordered blocks, retaining the order within each block. -/
example : (.swap 2 3 : AProp Nat 5 5).eval selected score
    ![1, 2, 3, 4, 5] ![3, 4, 5, 1, 2] = 1 := by decide

example : (.swap 2 3 : AProp Nat 5 5).eval selected score
    ![1, 2, 3, 4, 5] ![3, 5, 4, 1, 2] = 0 := by decide

/-- Cups and caps correlate ordered blocks; closing three wires gives dimension cubed. -/
private def closedThree : AProp Nat 0 0 := .compose (.cup 3) (.cap 3)

example : closedThree.eval selected score ![] ![] = 8 := by decide

example : (.cup 2 : AProp Nat 0 4).eval selected score ![] ![1, 2, 1, 2] = 1 := by decide
example : (.cap 2 : AProp Nat 4 0).eval selected score ![1, 2, 2, 1] ![] = 0 := by decide

/-- Direct contraction retains duplicate enumeration entries. -/
example : (.compose (.identity 1) (.identity 1) : AProp Nat 1 1).eval
    (⟨[7, 7]⟩ : Domain Nat) score ![7] ![7] = 2 := by decide

example : (.compose (.identity 1) (.identity 1) : AProp Nat 1 1).eval
    (⟨[]⟩ : Domain Nat) score ![7] ![7] = 0 := by decide

/-- Empty intermediate registers have one assignment, even on an empty domain. -/
example : (.compose (.generator 3 0 0) (.generator 5 0 0) : AProp Nat 0 0).eval
    (⟨[]⟩ : Domain Nat) score ![] ![] = 15 := by decide

example {P Q : Type*} (f : P → Q) (g : Q → Nat) (t : AProp P 2 3) :
    (t.mapLabels f).mapLabels g = t.mapLabels (g ∘ f) := by simp

/-- Relabelling does not ask whether parameter values have decidable equality. -/
example {P Q A R : Type*} [DecidableEq A] [Semiring R]
    (d : Domain A) (f : P → Q) (I : Q → List A → List A → R) (t : AProp P 2 3) :
    (t.mapLabels f).eval d I = t.eval d (fun p => I (f p)) :=
  AProp.eval_mapLabels d I f t

example {P : Type*} (t : AProp P 2 3) (h : 2 + 0 = 2) :
    (t.cast h.symm rfl).cast h rfl = t := by simp

example {P Q : Type*} {n m : Nat} (t : AProp P (n + 1) m) (f : P → Q) :
    (t.cast (Nat.add_comm n 1) rfl).mapLabels f =
      (t.mapLabels f).cast (Nat.add_comm n 1) rfl := by simp

/-- Related parameters close a structural semantic comparison without deciding labels. -/
example {P Q A R : Type*} [DecidableEq A] [Semiring R]
    (r : P → Q → Prop) (p : P) (q : Q) (hpq : r p q)
    (d : Domain A) (I : P → List A → List A → R) (J : Q → List A → List A → R)
    (hIJ : ∀ p q, r p q → ∀ xs ys,
      (∀ a ∈ xs, d.Supported a) → (∀ a ∈ ys, d.Supported a) → I p xs ys = J q xs ys) :
    Tensor.EqOn d
      ((.stack (.generator p 2 3) (.identity 1) : AProp P 3 4).eval d I)
      ((.stack (.generator q 2 3) (.identity 1) : AProp Q 3 4).eval d J) :=
  (AProp.Related.stack (.generator 2 3 hpq) (.identity 1)).eval_eqOn d I J hIJ

/-- Arbitrary labels and boundary sizes enter the graph bridge without equality on labels. -/
example {P A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : P → List A → List A → R)
    {n m : Nat} (t : AProp P n m) :
    Tensor.EqOn d (t.toGraph.toTensor d I) (t.eval d I) :=
  AProp.toGraph_toTensor d hd I t

example : mixed.toGraph.toTensor selected score ![1, 2] ![2, 1, 2] = 3168 := by
  calc
    _ = mixed.eval selected score ![1, 2] ![2, 1, 2] :=
      AProp.toGraph_toTensor selected (by simp [Domain.WellFormed, selected]) score mixed _ _
        (by rw [Domain.supported_power]; simp [Domain.Supported, selected, Fin.forall_fin_succ])
        (by rw [Domain.supported_power]; simp [Domain.Supported, selected, Fin.forall_fin_succ])
    _ = _ := by decide

example : closedThree.toGraph.toTensor selected score ![] ![] = 8 := by
  calc
    _ = closedThree.eval selected score ![] ![] :=
      AProp.toGraph_toTensor selected (by simp [Domain.WellFormed, selected]) score
        closedThree _ _ (by simp) (by simp)
    _ = _ := by decide

/-- The support restriction is observable on the infinite carrier Nat. -/
example : (.identity 1 : AProp Nat 1 1).toGraph.toTensor
    (⟨[7]⟩ : Domain Nat) score ![8] ![8] = 0 ∧
    (.identity 1 : AProp Nat 1 1).eval (⟨[7]⟩ : Domain Nat) score ![8] ![8] = 1 := by decide

/-- A raw duplicate domain cannot be substituted for the graph bridge's premise. -/
example : (.identity 1 : AProp Nat 1 1).toGraph.toTensor
    (⟨[7, 7]⟩ : Domain Nat) score ![7] ![7] = 2 ∧
    (.identity 1 : AProp Nat 1 1).eval (⟨[7, 7]⟩ : Domain Nat) score ![7] ![7] = 1 := by decide

example : (.identity 1 : AProp Nat 1 1).toGraph.toTensor
    (⟨[]⟩ : Domain Nat) score ![7] ![7] = 0 ∧
    (.identity 1 : AProp Nat 1 1).eval (⟨[]⟩ : Domain Nat) score ![7] ![7] = 1 := by decide

private def source120 : AProp Nat 3 3 :=
  (AProp.permutationOfList 3 [1, 2, 0]).get (by decide)

private def source201 : AProp Nat 3 3 :=
  (AProp.permutationOfList 3 [2, 0, 1]).get (by decide)

private def source12043 : AProp Nat 5 5 :=
  (AProp.permutationOfList 5 [1, 2, 0, 4, 3]).get (by decide)

private def swaps120 : AProp Nat 3 3 :=
  .compose (.stack (.swap 1 1) (.identity 1)) (.stack (.identity 1) (.swap 1 1))

private def swaps201 : AProp Nat 3 3 :=
  .compose (.stack (.identity 1) (.swap 1 1)) (.stack (.swap 1 1) (.identity 1))

example : source120.eval selected score ![10, 20, 30] ![20, 30, 10] = 1 := by decide
example : source201.eval selected score ![10, 20, 30] ![30, 10, 20] = 1 := by decide
example : source12043.eval selected score
    ![10, 20, 30, 40, 50] ![20, 30, 10, 50, 40] = 1 := by decide

example : (AProp.decodePermutation 0 []).isSome = true := by decide
example : (AProp.decodePermutation 3 [1, 1, 0]).isSome = false := by decide
example : (AProp.decodePermutation 3 [1, 3, 0]).isSome = false := by decide
example : (AProp.decodePermutation 3 [1, 0]).isSome = false := by decide

private def checked120 :=
  (AProp.checkReconstruction source120.toGraph swaps120).get (by decide)

private def checked201 :=
  (AProp.checkReconstruction source201.toGraph swaps201).get (by decide)

private theorem accepts12043 :
    (AProp.checkReconstruction source12043.toGraph (.stack swaps120 (.swap 1 1))).isSome =
      true := by decide +kernel

private def checked12043 :=
  (AProp.checkReconstruction source12043.toGraph (.stack swaps120 (.swap 1 1))).get
    accepts12043

/-- Source permutation equations hold for every supported interpretation and carrier. -/
example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R) :
    AProp.SemanticEq d I source120 swaps120 := checked120.roundTrip_semanticEq d hd I

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R) :
    AProp.SemanticEq d I source201 swaps201 := checked201.roundTrip_semanticEq d hd I

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R) :
    AProp.SemanticEq d I source12043 (.stack swaps120 (.swap 1 1)) :=
  by
    have hterm : checked12043.term = .stack swaps120 (.swap 1 1) :=
      AProp.checkReconstruction_term (Option.some_get accepts12043).symm
    simpa only [hterm] using checked12043.roundTrip_semanticEq d hd I

private def checkedInverse120 :=
  (AProp.checkReconstruction (AProp.compose source120 source201).toGraph (.identity 3)).get
    (by decide)

private def inverse12043 : AProp Nat 5 5 :=
  (AProp.permutationOfList 5 [2, 0, 1, 4, 3]).get (by decide)

private def checkedInverse12043 :=
  (AProp.checkReconstruction (AProp.compose source12043 inverse12043).toGraph (.identity 5)).get
    (by decide)

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R) :
    AProp.SemanticEq d I (.compose source120 source201) (.identity 3) :=
  checkedInverse120.roundTrip_semanticEq d hd I

example {A R : Type*} [DecidableEq A] [CommSemiring R]
    (d : Domain A) (hd : d.WellFormed) (I : Nat → List A → List A → R) :
    AProp.SemanticEq d I (.compose source12043 inverse12043) (.identity 5) :=
  checkedInverse12043.roundTrip_semanticEq d hd I

end TensorLean.Tests.AProp
