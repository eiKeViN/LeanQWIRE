/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Projectors
public import QuantumInfo.States.Mixed.MState

/-! # Unnormalized measurement branches, Born weights and reset channels
-/

@[expose] public section
namespace SQIR.Measurement

open scoped ComplexOrder

/-- A selected outcome is represented by its genuine single-Kraus matrix map. -/
noncomputable def branch {n : Nat} (q : Fin n) (outcome : Bool) :
    MatrixMap (Register n) (Register n) ℂ := MatrixMap.conj (projector q outcome)

@[simp] theorem branch_apply {n : Nat} (q : Fin n) (outcome : Bool)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    branch q outcome ρ a b = if a q = outcome ∧ b q = outcome then ρ a b else 0 := by
  change (projector q outcome * ρ * (projector q outcome).conjTranspose) a b = _
  rw [projector_selfadjoint]
  simp only [projector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : a q = outcome <;> by_cases hb : b q = outcome <;> simp [ha, hb]

theorem branch_isCompletelyPositive {n : Nat} (q : Fin n) (outcome : Bool) :
    (branch q outcome).IsCompletelyPositive := MatrixMap.congruence_CP _

/-- Unread measurement sums the two unnormalized branches at the original register width. -/
noncomputable def measure {n : Nat} (q : Fin n) : MatrixMap (Register n) (Register n) ℂ :=
  branch q false + branch q true

/-- Only coherences crossing the measured bit are removed; spectator coherence is retained. -/
@[simp] theorem measure_apply {n : Nat} (q : Fin n)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    measure q ρ a b = if a q = b q then ρ a b else 0 := by
  simp only [measure, LinearMap.add_apply, Matrix.add_apply, branch_apply]
  cases a q <;> cases b q <;> simp

theorem measure_isCompletelyPositive {n : Nat} (q : Fin n) :
    (measure q).IsCompletelyPositive :=
  (branch_isCompletelyPositive q false).add (branch_isCompletelyPositive q true)

theorem measure_isTracePreserving {n : Nat} (q : Fin n) :
    (measure q).IsTracePreserving := by
  intro ρ
  simp [Matrix.trace]

/-- The two branch weights sum to the original trace, without a positivity assumption. -/
theorem branch_trace_sum {n : Nat} (q : Fin n)
    (ρ : Matrix (Register n) (Register n) ℂ) :
    (branch q false ρ).trace + (branch q true ρ).trace = ρ.trace := by
  simpa only [measure, LinearMap.add_apply, Matrix.trace_add] using
    measure_isTracePreserving q ρ

/-- Positive inputs have nonnegative real branch weights and zero imaginary trace. -/
theorem branch_trace_nonneg {n : Nat} (q : Fin n) (outcome : Bool)
    {ρ : Matrix (Register n) (Register n) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (branch q outcome ρ).trace :=
  ((branch_isCompletelyPositive q outcome).IsPositive hρ).trace_nonneg

/-- Selecting either outcome cannot increase the trace of any positive input. -/
theorem branch_trace_le {n : Nat} (q : Fin n) (outcome : Bool)
    {ρ : Matrix (Register n) (Register n) ℂ} (hρ : ρ.PosSemidef) :
    (branch q outcome ρ).trace ≤ ρ.trace := by
  have hc := branch_trace_nonneg q (!outcome) hρ
  calc
    _ ≤ (branch q outcome ρ).trace + (branch q (!outcome) ρ).trace :=
      le_add_of_nonneg_right hc
    _ = ρ.trace := by cases outcome <;> simpa [add_comm] using branch_trace_sum q ρ

/-- The Born probability of an outcome, defined using the unnormalized Kraus branch. -/
noncomputable def probability {n : Nat} (q : Fin n) (outcome : Bool)
    (ρ : MState (Register n)) : ℝ := (branch q outcome ρ.m).trace.re

theorem probability_bounds {n : Nat} (q : Fin n) (outcome : Bool)
    (ρ : MState (Register n)) : 0 ≤ probability q outcome ρ ∧ probability q outcome ρ ≤ 1 := by
  constructor
  · exact (Complex.nonneg_iff.mp (branch_trace_nonneg q outcome ρ.psd)).1
  · have h := (Complex.le_def.mp (branch_trace_le q outcome ρ.psd)).1
    simpa only [probability, ρ.tr', Complex.one_re] using h

theorem probability_sum {n : Nat} (q : Fin n) (ρ : MState (Register n)) :
    probability q false ρ + probability q true ρ = 1 := by
  have h := congrArg Complex.re (branch_trace_sum q ρ.m)
  simpa only [probability, Complex.add_re, ρ.tr', Complex.one_re] using h

/-- A branch keeps precisely the trace contributions of its selected computational subspace. -/
theorem branch_trace {n : Nat} (q : Fin n) (outcome : Bool)
    (ρ : Matrix (Register n) (Register n) ℂ) :
    (branch q outcome ρ).trace = ∑ x, if x q = outcome then ρ x x else 0 := by
  simp [Matrix.trace]

/-- Repeating an outcome is idempotent and selecting the other outcome afterwards is zero. -/
theorem branch_comp_branch {n : Nat} (q : Fin n) (a b : Bool) :
    (branch q a).comp (branch q b) = if a = b then branch q a else 0 := by
  ext ρ x y
  by_cases hab : a = b
  · subst b
    simp only [ite_true, LinearMap.comp_apply, branch_apply]
    split <;> simp_all
  · cases a <;> cases b <;> simp_all [LinearMap.comp_apply, branch_apply]

@[simp] theorem measure_idempotent {n : Nat} (q : Fin n) :
    (measure q).comp (measure q) = measure q := by
  ext ρ a b
  simp only [LinearMap.comp_apply, measure_apply]
  split <;> simp_all

/-- X conjugation updates both indices, preserving spectator and off-diagonal entries. -/
theorem flip_channel_apply {n : Nat} (q : Fin n)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    MatrixMap.conj (flip q).val ρ a b =
      ρ (Function.update a q (!(a q))) (Function.update b q (!(b q))) := by
  have hf : MatrixMap.conj (flip q).val = MatrixMap.submatrix ℂ (flipPerm q).symm := by
    rw [flip_matrix]
    ext1 σ
    simp [Matrix.unitaryPerm, MatrixMap.conj, MatrixMap.submatrix, σ.submatrix_eq_mul_mul]
  rw [hf]
  rfl

/-- Reset a coordinate by measurement and a conditional X on the unwanted branch. -/
noncomputable def reset {n : Nat} (q : Fin n) (value : Bool) :
    MatrixMap (Register n) (Register n) ℂ :=
  branch q value + (MatrixMap.conj (flip q).val).comp (branch q (!value))

/-- The exact two Kraus operators: retain the matching subspace and transfer its complement. -/
theorem reset_eq_kraus {n : Nat} (q : Fin n) (value : Bool) :
    reset q value = MatrixMap.conj (projector q value) +
      MatrixMap.conj ((flip q).val * projector q (!value)) := by
  simp only [reset, branch, MatrixMap.conj_comp]

theorem reset_isCompletelyPositive {n : Nat} (q : Fin n) (value : Bool) :
    (reset q value).IsCompletelyPositive :=
  (branch_isCompletelyPositive q value).add
    ((branch_isCompletelyPositive q (!value)).comp (MatrixMap.congruence_CP _))

/-- Reset is a channel; no postselected branch is normalized internally. -/
theorem reset_isTracePreserving {n : Nat} (q : Fin n) (value : Bool) :
    (reset q value).IsTracePreserving := by
  have hx : (MatrixMap.conj (flip q).val).IsTracePreserving := by
    simpa only [Circuit.channel, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, flip]
      using Circuit.channel_isTracePreserving ([.x q] : Circuit n)
  intro ρ
  change (branch q value ρ + MatrixMap.conj (flip q).val (branch q (!value) ρ)).trace = _
  rw [Matrix.trace_add, hx]
  cases value <;> simpa [add_comm] using branch_trace_sum q ρ

/-- Reset keeps the reduced spectator matrix and fixes only the chosen coordinate. -/
@[simp] theorem reset_apply {n : Nat} (q : Fin n) (value : Bool)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    reset q value ρ a b =
      if a q = value ∧ b q = value then
        ρ (Function.update a q false) (Function.update b q false) +
        ρ (Function.update a q true) (Function.update b q true) else 0 := by
  simp only [reset, LinearMap.add_apply, Matrix.add_apply, LinearMap.comp_apply,
    flip_channel_apply, branch_apply, Function.update_self]
  cases value <;> cases ha : a q <;> cases hb : b q
  all_goals have hua := Function.update_eq_self q a
  all_goals have hub := Function.update_eq_self q b
  all_goals simp only [ha] at hua
  all_goals simp only [hb] at hub
  all_goals simp [hua, hub, add_comm]

/-- Reset preserves the reduced spectator matrix, also for inputs entangled with the target. -/
theorem reset_spectator {n : Nat} (q : Fin n) (value : Bool)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    reset q value ρ (Function.update a q false) (Function.update b q false) +
      reset q value ρ (Function.update a q true) (Function.update b q true) =
      ρ (Function.update a q false) (Function.update b q false) +
        ρ (Function.update a q true) (Function.update b q true) := by
  cases value <;> simp [Function.update_idem]

/-- An unread measurement before reset adds no additional disturbance. -/
@[simp] theorem reset_comp_measure {n : Nat} (q : Fin n) (value : Bool) :
    (reset q value).comp (measure q) = reset q value := by
  ext ρ a b
  simp only [LinearMap.comp_apply, reset_apply, measure_apply, Function.update_self,
    ite_true]

/-- A reset output already has a definite value of the measured coordinate. -/
@[simp] theorem measure_comp_reset {n : Nat} (q : Fin n) (value : Bool) :
    (measure q).comp (reset q value) = reset q value := by
  ext ρ a b
  simp only [LinearMap.comp_apply, measure_apply, reset_apply]
  by_cases hab : a q = b q <;> by_cases ha : a q = value <;>
    by_cases hb : b q = value <;> simp_all

end SQIR.Measurement
