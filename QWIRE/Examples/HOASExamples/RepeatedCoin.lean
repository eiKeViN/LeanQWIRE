/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Examples.HOASExamples.Basic

/-! # Repeated dynamic-lift coin tosses

The recursion stops at the first zero; its final bit is one exactly when all `n` tosses were one.
This follows `HOASExamples.coin_flips_lift` and its generalized scalar correctness theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace QWIRE.Examples

/-- A real dynamic-lift recursion, rather than a directly specified biased distribution. -/
noncomputable def repeatedCoin : Nat → Circuit .unit .bit
  | 0 => .gate (.new true)
  | n + 1 => coin.seq
      ((Circuit.relabel (.symm (.unitRight .bit))).seq
        (.lift (.gate (.new false)) (repeatedCoin n)))

/-- The surviving one-branch has weight `2⁻ⁿ`, and discarded alternatives sum to its complement.
The statement includes arbitrary input mass and both assertion interpretations. -/
theorem repeatedCoin_correct (n : Nat) (mode : Mode) (ρ : Matrix Unit Unit ℂ)
    (i j : Bool) :
    (repeatedCoin n).denote mode ρ i j =
      if i = j then
        if i then ρ () () / (2 : ℂ) ^ n else ρ () () * (1 - 1 / (2 : ℂ) ^ n)
      else 0 := by
  induction n generalizing ρ with
  | zero =>
    cases i <;> cases j <;> simp [repeatedCoin, Circuit.denote, Gate.denote]
  | succ n ih =>
    change (MatrixMap.prepareBasis false
      (fun _ _ : Unit => coin.denote mode ρ false false)) i j +
      (repeatedCoin n).denote mode (fun _ _ : Unit => coin.denote mode ρ true true) i j = _
    rw [coin_correct mode ρ false false, coin_correct mode ρ true true]
    simp only [ite_true]
    rw [ih]
    cases i <;> cases j <;>
      simp [pow_succ, div_eq_mul_inv] <;> ring

theorem repeatedCoin_assertionFree (n : Nat) : (repeatedCoin n).AssertionFree := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simpa [repeatedCoin, coin, Gates.circuit, Circuit.AssertionFree, Gate.AssertionFree] using ih

end QWIRE.Examples
