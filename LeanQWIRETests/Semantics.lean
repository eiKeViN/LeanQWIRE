/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE
public import Mathlib.Tactic

/-! # Semantic regression cases

Check rejected cleanup and unnormalized dynamic branching, including off-diagonal inputs.
-/

@[expose] public section

namespace LeanQWIRETests
open LeanQWIRE

/-- Safe cleanup keeps the input weight even when its assertion is wrong. -/
theorem wrong_cleanup_safe :
    (Circuit.seq (.gate (.init false)) (.gate (.assert true))).denote .safe
      (1 : Matrix Unit Unit ℂ) () () = 1 := by
  simp [Circuit.denote, Gate.denote]

/-- Asserted cleanup drops the entire incorrectly asserted branch. -/
theorem wrong_cleanup_asserted :
    (Circuit.seq (.gate (.init false)) (.gate (.assert true))).denote .asserted
      (1 : Matrix Unit Unit ℂ) () () = 0 := by
  simp [Circuit.denote, Gate.denote]

/-- A false ancilla assertion cannot satisfy the semantic contract. -/
theorem wrong_cleanup_invalid :
    ¬ (Circuit.seq (.gate (.init false)) (.gate (.assert true))).ValidAncilla := by
  intro h
  have h' := congrArg (fun f : MatrixMap Unit Unit ℂ => f 1 () ()) h
  exact one_ne_zero (wrong_cleanup_safe.symm.trans (h'.trans wrong_cleanup_asserted))

/-- Dynamic lifting transfers each diagonal branch with its original weight. -/
theorem lift_weighted (mode : Mode) (ρ : Matrix (Bool × Unit) (Bool × Unit) ℂ) (i j : Bool) :
    (Circuit.lift (.gate (.new false)) (.gate (.new true))).denote mode ρ i j =
      if i = j then ρ (i, ()) (i, ()) else 0 := by
  cases i <;> cases j <;>
    simp [Circuit.denote, Gate.denote, MatrixMap.submatrix]

/-- Replacing cleanup by identity is sound under an arbitrary typed outer circuit context. -/
theorem cleanup_in_context {a b : Wire}
    (K : CircuitContext .unit .unit a b) (mode : Mode) (v : Bool) :
    (K.fill (.seq (.gate (.init v)) (.gate (.assert v)))).denote mode =
      (K.fill (.id .unit)).denote mode := by
  apply K.denote_fill_congr
  exact init_assert_same mode v

end LeanQWIRETests
