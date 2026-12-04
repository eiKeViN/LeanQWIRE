/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Tactic.RewriteData

/-!
# Supplied rewrite-map consumers

The payload below was produced by native search for the first box in a two-box chain.
The kernel tests consume only those literal maps and ordinary candidate syntax; matching
and reconstruction search are absent from their proof terms.
-/

open TensorLean TensorLean.Tactic

namespace Tests.TensorLean.RewriteData

private def a : AProp (Fin 2) 1 1 := .generator 0 1 1
private def b : AProp (Fin 2) 1 1 := .generator 1 1 1
private def target : AProp (Fin 2) 1 1 := .compose a a
private def result : AProp (Fin 2) 1 1 := .compose b a
private def context : AProp (Fin 2) 2 2 := .compose (.swap 1 1) (.stack a (.identity 1))

private def payload : RewriteCandidate where
  contextSource := "untrusted context text"
  resultSource := "untrusted result text"
  occurrenceVertices := [0, 1]
  occurrenceEdges := [0]
  contextVertices := [0, 1, 2]
  contextEdges := [0]
  resultVertices := [0, 1, 2]
  resultEdges := [1, 0]

/-- A full explicit-map check accepts the intended selected occurrence and replacement. -/
example : (checkRewriteCandidate target a b context result payload).isSome = true := by
  decide +kernel

/-- Source strings do not contribute mathematical evidence. -/
example : checkRewriteCandidate target a b context result
    { payload with contextSource := "different text", resultSource := "invalid Lean" } =
    checkRewriteCandidate target a b context result payload := rfl

/-- Out-of-range positions do not get silently dropped or shifted. -/
example : (checkRewriteCandidate target a b context result
    { payload with occurrenceVertices := [0, 999] }).isSome = false := by decide +kernel

example : (checkRewriteCandidate target a b context result
    { payload with occurrenceVertices := [0, 1, 2] }).isSome = false := by decide +kernel

/-- Selecting the other equal-labelled occurrence cannot reuse the first result maps. -/
example : (checkRewriteCandidate target a b context result
    { payload with occurrenceEdges := [1] }).isSome = false := by decide +kernel

/-- Context maps must be bijective over the complete finite carriers. -/
example : (checkRewriteCandidate target a b context result
    { payload with contextVertices := [0, 1, 1] }).isSome = false := by decide +kernel

example : (checkRewriteCandidate target a b context result
    { payload with contextVertices := [0, 1] }).isSome = false := by decide +kernel

/-- Result labels, edge identities and order are checked independently of reconstruction. -/
example : (checkRewriteCandidate target a b context result
    { payload with resultEdges := [0, 1] }).isSome = false := by decide +kernel

example : (checkRewriteCandidate target a b context target payload).isSome = false := by
  decide +kernel

/-- A shape-only incidence occurrence cannot waive its generator-label obligations. -/
example : (checkRewriteCandidate target b a context result payload).isSome = false := by
  decide +kernel

/-- Public soundness transports the literal finite certificate to opaque mathematical labels. -/
example {G A R : Type*} [DecidableEq A] [CommSemiring R]
    (labels : Fin 2 → G) (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R)
    (rule : AProp.SemanticEq d I (a.mapLabels labels) (b.mapLabels labels)) :
    AProp.SemanticEq d I (target.mapLabels labels) (result.mapLabels labels) :=
  checkRewriteCandidate_mapLabels target a b context result payload
    (by decide +kernel) labels d hd I rule

example : cleanupSyntax (.compose (.identity 1) a) = a := rfl

example : cleanupSyntax (.stack (.identity 2) (.identity 3) : AProp (Fin 0) 5 5) =
    .identity 5 := rfl

example : cleanupSyntax (.stack (.identity 0) a) = a := rfl

example : cleanupSyntax (.swap 0 3 : AProp (Fin 0) 3 3) = .identity 3 := rfl

example : cleanupSyntax (.compose (.cup 0) (.cap 0) : AProp (Fin 0) 0 0) =
    .identity 0 := rfl

/-- Syntax cleanup keeps a nonzero compact loop, even though frontier extraction cannot
reconstruct every such closed component. -/
example : cleanupSyntax (.compose (.cup 1) (.cap 1) : AProp (Fin 0) 0 0) =
    .compose (.cup 1) (.cap 1) := rfl

end Tests.TensorLean.RewriteData
