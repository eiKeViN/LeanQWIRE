/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.GCD.Basic
import Lean.Elab.Tactic.Omega

/-! # Logarithmic termination bound for Euclidean continued-fraction steps

Each pair of nonterminal transitions reduces the positive remainder by at least
half. A denominator at most 2^m therefore needs at most 2m+1 divisions. The
function records divisions until zero rather than evaluating a real-number oracle.
-/

@[expose] public section
namespace Nat

def euclidSteps (a b : Nat) : Nat :=
  if hb : b = 0 then 0 else 1 + euclidSteps b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

@[simp] theorem euclidSteps_zero (a : Nat) : euclidSteps a 0 = 0 := by
  rw [euclidSteps]; rfl

theorem euclidSteps_one (a : Nat) : euclidSteps a 1 = 1 := by
  rw [euclidSteps]
  simp only [Nat.one_ne_zero, ↓reduceDIte, Nat.mod_one, euclidSteps_zero, Nat.add_zero]

theorem two_mul_mod_lt_of_lt {b r : Nat} (hr : 0 < r) (hrb : r < b) :
    2 * (b % r) < b := by
  by_cases h : 2*r ≤ b
  · have hm := Nat.mod_lt b hr
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : r ≤ b)]
    rw [Nat.mod_eq_of_lt (by omega : b-r < r)]
    omega

theorem euclidSteps_le_of_le_two_pow (m a b : Nat) (hb : b ≤ 2^m) :
    euclidSteps a b ≤ 2*m+1 := by
  induction m generalizing a b with
  | zero =>
    have hb' : b = 0 ∨ b = 1 := by simp at hb; omega
    rcases hb' with rfl | rfl
    · simp only [euclidSteps_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_le]
    · simp only [euclidSteps_one, Nat.mul_zero, Nat.zero_add, Nat.le_refl]
  | succ m ih =>
    by_cases h0 : b = 0
    · subst b; simp only [euclidSteps_zero, Nat.zero_le]
    · have hp : 0 < b := Nat.pos_of_ne_zero h0
      by_cases hr : a % b = 0
      · rw [euclidSteps]
        simp only [h0, ↓reduceDIte, hr, euclidSteps_zero, Nat.add_zero]
        omega
      · have hrpos : 0 < a % b := Nat.pos_of_ne_zero hr
        have hsmall := two_mul_mod_lt_of_lt hrpos (Nat.mod_lt a hp)
        have hpow : b % (a % b) ≤ 2^m := by
          rw [Nat.pow_succ] at hb
          omega
        have hi := ih (a % b) (b % (a % b)) hpow
        rw [euclidSteps, dite_eq_right h0, euclidSteps, dite_eq_right hr]
        omega

end Nat
