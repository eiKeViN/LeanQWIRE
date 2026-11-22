/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Floor

/-! # Exact rational multiples of π and canonical phase normalization

The matrix convention is the existing `Qubit.phase`: `diag(1, exp(i θ))`.
Rational coefficients admit executable normalization modulo two while all semantic
results retain exact amplitude equality, including global phase.
-/

@[expose] public section

namespace Qubit

/-- Exact phase with rational coefficient of π. -/
noncomputable def phaseQ (a : ℚ) : Matrix.unitaryGroup Qubit ℂ :=
  phase ((a : ℝ) * Real.pi)

@[simp] theorem phaseQ_zero : phaseQ 0 = 1 := by simp [phaseQ]

@[simp] theorem phaseQ_zero_zero (a : ℚ) : (phaseQ a).val 0 0 = 1 := by
  simp [phaseQ]

@[simp] theorem phaseQ_one_one (a : ℚ) :
    (phaseQ a).val 1 1 = Complex.exp (((a : ℝ) * Real.pi : ℝ) * Complex.I) := by
  simp [phaseQ]

@[simp] theorem phaseQ_zero_one (a : ℚ) : (phaseQ a).val 0 1 = 0 := by
  simp [phaseQ]

@[simp] theorem phaseQ_one_zero (a : ℚ) : (phaseQ a).val 1 0 = 0 := by
  simp [phaseQ]

theorem phaseQ_add (a b : ℚ) : phaseQ (a + b) = phaseQ a * phaseQ b := by
  simp only [phaseQ, Rat.cast_add, add_mul, phase_add]

@[simp] theorem phaseQ_neg (a : ℚ) : phaseQ (-a) = (phaseQ a)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← phaseQ_add, neg_add_cancel, phaseQ_zero]

theorem phaseQ_sub (a b : ℚ) : phaseQ (a - b) = phaseQ a * (phaseQ b)⁻¹ := by
  rw [sub_eq_add_neg, phaseQ_add, phaseQ_neg]

theorem phaseQ_commute (a b : ℚ) : Commute (phaseQ a) (phaseQ b) := by
  unfold Commute SemiconjBy
  rw [← phaseQ_add, ← phaseQ_add, add_comm]

@[simp] theorem phaseQ_one_eq_Z : phaseQ 1 = Z := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseQ, phase, Z, Complex.exp_pi_mul_I]

@[simp] theorem phaseQ_half_eq_S : phaseQ (1 / 2) = S := by
  have ht : (((1 / 2 : ℚ) : ℝ) * Real.pi) = Real.pi / 2 := by norm_num; ring
  unfold phaseQ
  rw [ht]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase, S]

@[simp] theorem phaseQ_quarter_eq_T : phaseQ (1 / 4) = T := by
  have hexp : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (1 + Complex.I) / (Real.sqrt 2 : ℝ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have hn : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
    apply (eq_div_iff hn).mpr
    push_cast
    calc
      _ = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 / 2) * (1 + Complex.I) := by ring
      _ = 1 + Complex.I := by rw [hs]; norm_num
  have ht : (((1 / 4 : ℚ) : ℝ) * Real.pi) = Real.pi / 4 := by norm_num; ring
  unfold phaseQ
  rw [ht]
  push_cast at hexp
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase, T, hexp]

@[simp] theorem phaseQ_two : phaseQ 2 = 1 := by
  rw [show (2 : ℚ) = 1 + 1 by norm_num, phaseQ_add, phaseQ_one_eq_Z, Z_sq]

/-- Integer turns are exactly identity matrices. -/
theorem phaseQ_two_mul_int (k : ℤ) : phaseQ (2 * (k : ℚ)) = 1 := by
  have he : Complex.exp ((((2 * (k : ℚ) : ℚ) : ℝ) * Real.pi : ℝ) * Complex.I) = 1 := by
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I k using 1
    congr 1
    ring
  push_cast at he
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseQ, phase, he]

/-- Adding an integer number of full turns preserves the full matrix. -/
theorem phaseQ_add_two_mul_int (a : ℚ) (k : ℤ) :
    phaseQ (a + 2 * (k : ℚ)) = phaseQ a := by
  rw [phaseQ_add, phaseQ_two_mul_int, mul_one]

theorem phaseQ_period_two (a : ℚ) : phaseQ (a + 2) = phaseQ a := by
  simpa using phaseQ_add_two_mul_int a 1

/-- Canonical rational phase in the half-open interval `[0, 2)`. -/
def normalizePhase (a : ℚ) : ℚ := a - 2 * (⌊a / 2⌋ : ℤ)

theorem normalizePhase_nonneg (a : ℚ) : 0 ≤ normalizePhase a := by
  have h := Int.floor_le (a / 2)
  dsimp [normalizePhase]
  linarith

theorem normalizePhase_lt_two (a : ℚ) : normalizePhase a < 2 := by
  have h := Int.lt_floor_add_one (a / 2)
  dsimp [normalizePhase]
  linarith

theorem normalizePhase_eq_self {a : ℚ} (h0 : 0 ≤ a) (h2 : a < 2) :
    normalizePhase a = a := by
  have hf : ⌊a / 2⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp [normalizePhase, hf]

@[simp] theorem normalizePhase_idempotent (a : ℚ) :
    normalizePhase (normalizePhase a) = normalizePhase a :=
  normalizePhase_eq_self (normalizePhase_nonneg a) (normalizePhase_lt_two a)

@[simp] theorem normalizePhase_zero : normalizePhase 0 = 0 := by simp [normalizePhase]

/-- Rational normalization changes neither relative nor global amplitude phase. -/
@[simp] theorem phaseQ_normalize (a : ℚ) : phaseQ (normalizePhase a) = phaseQ a := by
  have h := phaseQ_add_two_mul_int (normalizePhase a) ⌊a / 2⌋
  simpa only [normalizePhase, sub_add_cancel] using h.symm

/-- Canonical representatives are unchanged by any integer number of full turns. -/
theorem normalizePhase_add_two_mul_int (a : ℚ) (k : ℤ) :
    normalizePhase (a + 2 * (k : ℚ)) = normalizePhase a := by
  have hd : (a + 2 * (k : ℚ)) / 2 = a / 2 + (k : ℚ) := by ring
  simp only [normalizePhase, hd, Int.floor_add_intCast, Int.cast_add]
  ring

@[simp] theorem phaseQ_neg_one_eq_Z : phaseQ (-1) = Z := by
  rw [show (-1 : ℚ) = -(1 : ℚ) by rfl, phaseQ_neg, phaseQ_one_eq_Z]
  exact inv_eq_of_mul_eq_one_left Z_sq

@[simp] theorem phaseQ_neg_half_eq_inv_S : phaseQ (- (1 / 2)) = S⁻¹ := by
  rw [phaseQ_neg, phaseQ_half_eq_S]

@[simp] theorem phaseQ_neg_quarter_eq_inv_T : phaseQ (- (1 / 4)) = T⁻¹ := by
  rw [phaseQ_neg, phaseQ_quarter_eq_T]

end Qubit
