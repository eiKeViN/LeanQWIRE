/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

/-! # Modular addition flags and binary weighted sums

These elementary natural-number interfaces connect comparator flags and bitwise
constant-add loops to their arithmetic specifications.
-/

@[expose] public section
namespace Nat
open scoped BigOperators

/-- For reduced addends, comparing the result with the preserved first addend
recovers precisely the complement of the modular-reduction flag. -/
theorem le_add_mod_iff_add_lt {M x y : Nat} (hx : x < M) (hy : y < M) :
    x ≤ (x+y)%M ↔ x+y < M := by
  by_cases hsum : x+y < M
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hlo : M ≤ x+y := by omega
    have hrem : x+y-M < M := by omega
    rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt hrem]
    omega

/-- Boolean form consumed by reversible comparator uncomputation. -/
theorem not_decide_le_add_eq_decide_le_add_mod {M x y : Nat}
    (hx : x < M) (hy : y < M) :
    (!decide (M ≤ x+y)) = decide (x ≤ (x+y)%M) := by
  by_cases h : x+y < M
  · have hlo : ¬ M ≤ x+y := by omega
    have hrem : x ≤ (x+y)%M := (le_add_mod_iff_add_lt hx hy).mpr h
    simp only [hlo, hrem, decide_false, decide_true, Bool.not_false]
  · have hlo : M ≤ x+y := by omega
    have hrem : ¬ x ≤ (x+y)%M := fun hh => h ((le_add_mod_iff_add_lt hx hy).mp hh)
    simp only [hlo, hrem, decide_false, decide_true, Bool.not_true]

/-- The low n binary digits represent exactly reduction modulo 2^n. -/
theorem sum_testBit_mul_two_pow (x n : Nat) :
    (∑ i ∈ Finset.range n, 2^i * (x.testBit i).toNat) = x % 2^n := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]

/-- A prefix of the controlled-add loop computes multiplication by the low bits. -/
theorem sum_modular_bit_weights_prefix (M C x n : Nat) :
    (∑ i : Fin n, if x.testBit i.val then (C*2^i.val)%M else 0)%M =
      (C*(x%2^n))%M := by
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat => if x.testBit i then (C*2^i)%M else 0) n]
  have hi (i : Nat) :
      (if x.testBit i then (C*2^i)%M else 0) =
        (C*(2^i*(x.testBit i).toNat))%M := by
    cases x.testBit i <;> simp
  simp_rw [hi]
  rw [← Finset.sum_nat_mod, ← Finset.mul_sum, sum_testBit_mul_two_pow]

/-- Controlled constant modular additions compute multiplication, with no digit
reconstruction premise left to the caller. -/
theorem sum_modular_bit_weights {M C x n : Nat} (hx : x < 2^n) :
    (∑ i : Fin n, if x.testBit i.val then (C*2^i.val)%M else 0)%M = (C*x)%M := by
  rw [sum_modular_bit_weights_prefix, Nat.mod_eq_of_lt hx]

end Nat
