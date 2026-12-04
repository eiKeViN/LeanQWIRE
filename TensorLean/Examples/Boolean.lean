/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Theory
import TensorLean.Tactic

/-!
# Boolean generators and the source abstract Boolean presentation

The ten presentation equations include both negation rules even though the source names
only eight base-law lemmas. The three active source reduction examples are consequences
of that same presentation. Commented-out source scaling benchmarks add no extra rules.
-/

@[expose] public section

namespace TensorLean.Examples.Boolean

open TensorLean

/-- The six source Boolean generators. -/
inductive Generator where
  | truth | falsity | conjunction | disjunction | negation | discard
  deriving DecidableEq, Repr

def truth : AProp Generator 0 1 := .generator .truth 0 1
def falsity : AProp Generator 0 1 := .generator .falsity 0 1
def conjunction : AProp Generator 2 1 := .generator .conjunction 2 1
def disjunction : AProp Generator 2 1 := .generator .disjunction 2 1
def negation : AProp Generator 1 1 := .generator .negation 1 1
def discard : AProp Generator 1 0 := .generator .discard 1 0

local infixr:80 " ⊗ₐ " => AProp.stack
local infixl:70 " ≫ₐ " => AProp.compose
local notation "ι" => (AProp.identity (G := Generator) 1)

/-- Exactly the ten equations of `Examples/BoolExample.v`. -/
def presentation : List (Theory.Rule Generator) :=
  [⟨1, 1, (truth ⊗ₐ ι) ≫ₐ conjunction, ι⟩,
   ⟨1, 1, (falsity ⊗ₐ ι) ≫ₐ conjunction, discard ≫ₐ falsity⟩,
   ⟨2, 1, conjunction, (.swap 1 1) ≫ₐ conjunction⟩,
   ⟨1, 1, (truth ⊗ₐ ι) ≫ₐ disjunction, discard ≫ₐ truth⟩,
   ⟨1, 1, (falsity ⊗ₐ ι) ≫ₐ disjunction, ι⟩,
   ⟨2, 1, disjunction, (.swap 1 1) ≫ₐ disjunction⟩,
   ⟨0, 0, truth ≫ₐ discard, .identity 0⟩,
   ⟨0, 0, falsity ≫ₐ discard, .identity 0⟩,
   ⟨0, 1, truth ≫ₐ negation, falsity⟩,
   ⟨0, 1, falsity ≫ₐ negation, truth⟩]

def signature : Theory.Signature Generator := .ofList (⊥ : Setoid Generator) presentation

variable {A : Type*} [DecidableEq A] (d : Domain A)
local notation:50 t " ≈ " s => Theory.Equivalent d signature t s

theorem T_AND : ((truth ⊗ₐ ι) ≫ₐ conjunction) ≈ ι := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem F_AND : ((falsity ⊗ₐ ι) ≫ₐ conjunction) ≈ (discard ≫ₐ falsity) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem AND_comm : conjunction ≈ ((.swap 1 1) ≫ₐ conjunction) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem F_OR : ((falsity ⊗ₐ ι) ≫ₐ disjunction) ≈ ι := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem T_OR : ((truth ⊗ₐ ι) ≫ₐ disjunction) ≈ (discard ≫ₐ truth) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem OR_comm : disjunction ≈ ((.swap 1 1) ≫ₐ disjunction) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem T_disc : (truth ≫ₐ discard) ≈ (.identity 0) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem F_disc : (falsity ≫ₐ discard) ≈ (.identity 0) := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

/-- Both negation equations are actual source rules, rather than additional axioms. -/
theorem T_NEG : (truth ≫ₐ negation) ≈ falsity := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

theorem F_NEG : (falsity ≫ₐ negation) ≈ truth := by
  apply Theory.rules_hold
  simp [signature, Theory.Signature.ofList, Theory.rulesOfList, presentation]

variable (hd : d.WellFormed)
include hd

/-- The first active source example, using a proved rule in the graph-rewrite engine. -/
theorem test : ((truth ⊗ₐ truth) ≫ₐ conjunction) ≈ truth := by
  tensor_rw (T_AND d) at lhs
  tensor_smc

/-- The false/OR example exercises a different presentation rule. -/
theorem test_rw : ((falsity ⊗ₐ falsity) ≫ₐ disjunction) ≈ falsity := by
  tensor_rw (F_OR d) at lhs
  tensor_smc

/-- The quoted-notation variant has the same typed source equation. -/
theorem test_rw' : ((truth ⊗ₐ truth) ≫ₐ conjunction) ≈ truth := test d hd

end TensorLean.Examples.Boolean
