/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SemanticComputations
public import VyZX.CoreData.ScalarGenerators

/-! # Exact finite-register calculations for the source examples

The enumeration helpers decompose actual Boolean-register sums. They do not replace
the graph interpretation with a second interpreter.
-/
@[expose] public section
namespace VyZX.Examples
open scoped BigOperators Matrix

def bits3 (a b c : Bool) : SQIR.Register 3 := ![a, b, c]
def bits4 (a b c d : Bool) : SQIR.Register 4 := ![a, b, c, d]

theorem cap_entry (y : SQIR.Register 0) (x : SQIR.Register 2) :
    capMatrix y x = if x 0 = x 1 then 1 else 0 := rfl

private def registerThreeEquiv : SQIR.Register 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p := bits3 p.1 p.2.1 p.2.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

private def registerFourEquiv : SQIR.Register 4 ≃ Bool × Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p := bits4 p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv _ := rfl

theorem sum_register_three (f : SQIR.Register 3 → ℂ) :
    (∑ x, f x) =
      ((f (bits3 true true false) + f (bits3 true true true)) +
        (f (bits3 true false false) + f (bits3 true false true))) +
      ((f (bits3 false true false) + f (bits3 false true true)) +
        (f (bits3 false false false) + f (bits3 false false true))) := by
  rw [← registerThreeEquiv.symm.sum_comp]
  change (∑ p : Bool × Bool × Bool, f (bits3 p.1 p.2.1 p.2.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

theorem sum_register_four (f : SQIR.Register 4 → ℂ) :
    (∑ x, f x) =
      (((f (bits4 true true true false) + f (bits4 true true true true)) +
        (f (bits4 true true false false) + f (bits4 true true false true))) +
       ((f (bits4 true false true false) + f (bits4 true false true true)) +
        (f (bits4 true false false false) + f (bits4 true false false true)))) +
      (((f (bits4 false true true false) + f (bits4 false true true true)) +
        (f (bits4 false true false false) + f (bits4 false true false true))) +
       ((f (bits4 false false true false) + f (bits4 false false true true)) +
        (f (bits4 false false false false) + f (bits4 false false false true)))) := by
  rw [← registerFourEquiv.symm.sum_comp]
  change (∑ p : Bool × Bool × Bool × Bool, f (bits4 p.1 p.2.1 p.2.2.1 p.2.2.2)) = _
  simp [Fintype.sum_prod_type, add_assoc, add_comm]

theorem phase_nat_pi (a : Nat) : phase ((a : ℝ) * Real.pi) = (-1 : ℂ) ^ a := by
  unfold phase
  push_cast
  rw [mul_assoc, Complex.exp_nat_mul]
  simp

theorem phase_nat_pi_sq (a : Nat) : phase ((a : ℝ) * Real.pi) ^ 2 = 1 := by
  rw [phase_nat_pi, ← pow_mul, Nat.mul_comm a 2, pow_mul]
  simp

theorem phase_pi_nat_sq (a : Nat) : phase (Real.pi * (a : ℝ)) ^ 2 = 1 := by
  simpa only [mul_comm] using phase_nat_pi_sq a

theorem xSpider_one_zero (α : ℝ) (y : SQIR.Register 0) (x : SQIR.Register 1) :
    xSpiderMatrix 1 0 α y x =
      if x 0 then (1 - phase α) / (Real.sqrt 2 : ℂ)
      else (1 + phase α) / (Real.sqrt 2 : ℂ) := by
  change (xSpiderMatrix 1 0 α)ᵀ x y = _
  rw [xSpiderMatrix_transpose]
  exact xSpider_zero_one α x y

/-- Every one-wire red phase has the standard exact two-by-two coefficients. -/
theorem xSpider_one_one (α : ℝ) (y x : SQIR.Register 1) :
    xSpiderMatrix 1 1 α y x =
      if y 0 = x 0 then (1 + phase α) / 2 else (1 - phase α) / 2 := by
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      hadamard_entry, hy, hx]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [sqrtTwo_sq]
  all_goals ring

end VyZX.Examples
