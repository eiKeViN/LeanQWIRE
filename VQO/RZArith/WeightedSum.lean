/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Data.Nat.ModEqArithmetic

/-! # Numeric invariant for the Fourier modular accumulation loop

The source visits little-endian weights in increasing order, reading the
corresponding reversed coordinate of its normal big-endian control word.
The invariant includes an arbitrary reduced initial accumulator.
-/

@[expose] public section
namespace VQO.RZArith
open scoped BigOperators

/-- The numeric recurrence of source `rz_modmult'`, independent of its circuit. -/
def weightedAccumulate (M A X B : Nat) : Nat → Nat
  | 0 => B
  | n + 1 => if X.testBit n then
      (weightedAccumulate M A X B n + (2 ^ n * A) % M) % M
    else weightedAccumulate M A X B n

theorem weightedAccumulate_sum {M A X B : Nat} (hB : B < M) (n : Nat) :
    weightedAccumulate M A X B n =
      (B + ∑ i ∈ Finset.range n, if X.testBit i then (2 ^ i * A) % M else 0) % M := by
  induction n with
  | zero => simp [weightedAccumulate, Nat.mod_eq_of_lt hB]
  | succ n ih =>
    rw [weightedAccumulate, ih, Finset.sum_range_succ]
    cases hb : X.testBit n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · simp only [↓reduceIte]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega

/-- No coprimality or reduced-constant restriction is needed for accumulation. -/
theorem weightedAccumulate_correct {M A X B : Nat} (hB : B < M) (n : Nat) :
    weightedAccumulate M A X B n = (B + A * (X % 2 ^ n)) % M := by
  rw [weightedAccumulate_sum hB]
  have hw : (∑ i ∈ Finset.range n, if X.testBit i then (2 ^ i * A) % M else 0) % M =
      (A * (X % 2 ^ n)) % M := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [Nat.mul_comm] using Nat.sum_modular_bit_weights_prefix M A X n
  rw [Nat.add_mod B, hw, ← Nat.add_mod]

theorem weightedAccumulate_full {M A X B n : Nat} (hB : B < M) (hX : X < 2 ^ n) :
    weightedAccumulate M A X B n = (B + A * X) % M := by
  rw [weightedAccumulate_correct hB, Nat.mod_eq_of_lt hX]

theorem weightedAccumulate_lt {M A X B : Nat} (hB : B < M) (n : Nat) :
    weightedAccumulate M A X B n < M := by
  rw [weightedAccumulate_correct hB]
  exact Nat.mod_lt _ (by omega)

/-- The supplied inverse clears a reduced input after the forward accumulation. -/
theorem inverse_mul_mod {M A Ainv X : Nat} (hX : X < M)
    (hinv : A * Ainv % M = 1) :
    (Ainv * ((A * X) % M)) % M = X := by
  calc
    _ = (Ainv * (A * X)) % M := by simp only [Nat.mul_mod, Nat.mod_mod]
    _ = ((A * Ainv) * X) % M := by congr 1; ac_rfl
    _ = ((A * Ainv) % M * X) % M := by simp only [Nat.mul_mod, Nat.mod_mod]
    _ = X := by rw [hinv, Nat.one_mul, Nat.mod_eq_of_lt hX]

end VQO.RZArith
