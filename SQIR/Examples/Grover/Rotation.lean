/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeLowering
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Module

/-! # Exact two-dimensional Grover evolution

The reflection convention I−2|u><u| retains (-1)^i in the full output vector.
-/

@[expose] public section
namespace SQIR.Examples.Grover

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def rotationState (a : ℝ) (g b : V) : V :=
  (Real.sin a : ℂ) • g + (Real.cos a : ℂ) • b

/-- The two basis-action equations imply the entire interference step. -/
theorem rotation_step (L : V →ₗ[ℂ] V) (θ a : ℝ) (g b : V)
    (hg : L g = (-(Real.cos (2*θ)) : ℂ) • g + (Real.sin (2*θ) : ℂ) • b)
    (hb : L b = (-(Real.sin (2*θ)) : ℂ) • g - (Real.cos (2*θ) : ℂ) • b) :
    L (rotationState a g b) = (-1 : ℂ) • rotationState (a+2*θ) g b := by
  simp only [rotationState, map_add, map_smul, hg, hb, Real.sin_add, Real.cos_add,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  module

/-- Exact iteration formula, including the source's alternating global sign. -/
theorem rotation_iterate (L : V →ₗ[ℂ] V) (θ : ℝ) (g b : V)
    (hg : L g = (-(Real.cos (2*θ)) : ℂ) • g + (Real.sin (2*θ) : ℂ) • b)
    (hb : L b = (-(Real.sin (2*θ)) : ℂ) • g - (Real.cos (2*θ) : ℂ) • b)
    (i : Nat) :
    (L^[i]) (rotationState θ g b) =
      (-1 : ℂ)^i • rotationState (((2*i+1 : Nat) : ℝ)*θ) g b := by
  induction i with
  | zero => simp [rotationState]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, rotation_step L θ _ g b hg hb]
    have ha : (((2*(i+1)+1 : Nat) : ℝ)*θ) = (((2*i+1 : Nat) : ℝ)*θ)+2*θ := by
      push_cast; ring
    rw [ha, pow_succ, smul_smul]

/-- Matrix semantics of the actual repeated program equals iterated vector action. -/
theorem repeat_action {n : Nat} (U : UnitaryProgram n) (i : Nat) (ψ : Register n → ℂ) :
    (U.repeat i).matrix.val.mulVec ψ = (U.matrix.val.mulVec^[i]) ψ := by
  induction i generalizing ψ with
  | zero => simp [UnitaryProgram.repeat, UnitaryProgram.matrix]
  | succ i ih =>
    simp only [UnitaryProgram.repeat, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec, Function.iterate_succ_apply]
    exact ih _

/-- The full exact vector formula has the usual sine-squared good-outcome probability. -/
theorem rotation_probability {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g b : α → ℂ) (a : ℝ) (i : Nat)
    (hb : ∀ x, P x → b x = 0)
    (hg : (∑ x, if P x then Complex.normSq (g x) else 0) = 1) :
    (∑ x, if P x then Complex.normSq (((-1 : ℂ)^i • rotationState a g b) x) else 0) =
      Real.sin a ^ 2 := by
  have ht (x : α) :
      (if P x then Complex.normSq (((-1 : ℂ)^i • rotationState a g b) x) else 0) =
        Real.sin a ^ 2 * (if P x then Complex.normSq (g x) else 0) := by
    by_cases hp : P x
    · simp only [hp, ↓reduceIte, rotationState, Pi.smul_apply, Pi.add_apply, hb x hp,
        smul_eq_mul, mul_zero, add_zero, map_mul, map_pow, Complex.normSq_neg,
        map_one, one_pow, one_mul, Complex.normSq_ofReal, pow_two]
    · simp [hp]
  simp_rw [ht]
  rw [← Finset.mul_sum, hg, mul_one]

end SQIR.Examples.Grover
