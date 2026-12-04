/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Algebra

/-! # Typed diagrams of the source Hopf examples -/

@[expose] public section

namespace TensorLean.Examples.Hopf

open TensorLean

/-- The source's six independent generator labels. -/
abbrev Label := Fin 6

def mul : AProp Label 2 1 := Algebra.mul 0
def unit : AProp Label 0 1 := Algebra.unit 1
def comul : AProp Label 1 2 := Algebra.comul 2
def counit : AProp Label 1 0 := Algebra.counit 3
def antipode : AProp Label 1 1 := .generator 4 1 1
def alternate : AProp Label 1 1 := .generator 5 1 1

/-- Typed identities avoid backwards inference through compound boundary arities. -/
def wire (n : ℕ) : AProp Label n n := Algebra.wire n

/-- The source ordered block swap. -/
def crossing (n m : ℕ) : AProp Label (n + m) (m + n) := Algebra.crossing n m

/-- Infer both factors' boundaries before checking their boundary sums. -/
@[elab_without_expected_type]
abbrev stack {n m n' m' : ℕ} (f : AProp Label n m) (g : AProp Label n' m') :=
  AProp.stack f g

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

/-- The source's middle-wire crossing. -/
def middle : AProp Label 4 4 := (wire 1 ⊗ₐ crossing 1 1) ⊗ₐ wire 1

def mul2 : AProp Label 4 2 := Algebra.mul2 0
def unit2 : AProp Label 0 2 := Algebra.unit2 1
def comul2 : AProp Label 2 4 := Algebra.comul2 2
def counit2 : AProp Label 2 0 := Algebra.counit2 3
def antipode2 : AProp Label 2 2 := antipode ⊗ₐ antipode

/-- The source list `[0,3,1,4,2,5]` interleaves two three-wire registers. -/
def shuffle3 : AProp Label 6 6 :=
  Algebra.ungroupPairs

def mul3 : AProp Label 6 3 := shuffle3 ≫ₐ ((mul ⊗ₐ mul) ⊗ₐ mul)
def unit3 : AProp Label 0 3 := (unit ⊗ₐ unit) ⊗ₐ unit

/-- Transpose a three-by-three wire array without a permutation-decoder proof term. -/
def groupTriples : AProp Label 9 9 :=
  .permutation (((Equiv.swap (1 : Fin 9) 3).trans (Equiv.swap 2 6)).trans (Equiv.swap 5 7))

def convolutionLeft : AProp Label 2 1 := mul ≫ₐ antipode
def convolutionRight : AProp Label 2 1 := crossing 1 1 ≫ₐ (antipode ⊗ₐ antipode) ≫ₐ mul

def antipodeSquared : AProp Label 1 1 := antipode ≫ₐ antipode

end TensorLean.Examples.Hopf
