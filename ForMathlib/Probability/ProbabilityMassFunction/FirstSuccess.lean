/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Probability.ProbabilityMassFunction.FiniteEvents

/-! # Independent retries stopping at the first successful discrete result

A fresh use of `p.bind` is an independent sample. The exact failure power belongs
to this actual recursive sampler, rather than to a separately specified score.
-/

@[expose] public section
namespace PMF
open ENNReal
variable {α : Type*}

/-- Independently sample up to `k` times, retaining the first `some` result. -/
noncomputable def firstSuccess (p : PMF (Option α)) : Nat → PMF (Option α)
  | 0 => PMF.pure none
  | k+1 => p.bind (fun result => match result with
      | none => firstSuccess p k
      | some a => PMF.pure (some a))

@[simp] theorem firstSuccess_zero (p : PMF (Option α)) : firstSuccess p 0 = PMF.pure none := rfl

/-- Retrying cannot invent a reported value outside the original sampler's support. -/
theorem mem_support_firstSuccess_some (p : PMF (Option α)) (k : Nat) (a : α)
    (h : some a ∈ (firstSuccess p k).support) : some a ∈ p.support := by
  induction k with
  | zero => simp [firstSuccess] at h
  | succ k ih =>
    change some a ∈ (p.bind (fun result => match result with
      | none => firstSuccess p k
      | some b => PMF.pure (some b))).support at h
    obtain ⟨o, ho, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    cases o with
    | none => exact ih ha
    | some b =>
      have he : a = b := by simpa only [support_pure, Set.mem_singleton_iff,
        Option.some.injEq] using ha
      simpa only [he] using ho

/-- Exact probability that all independent attempts fail. -/
@[simp] theorem firstSuccess_none (p : PMF (Option α)) (k : Nat) :
    firstSuccess p k none = (p none)^k := by
  induction k with
  | zero => simp [firstSuccess]
  | succ k ih =>
    rw [firstSuccess, PMF.bind_apply, tsum_eq_single none]
    · simp [ih, pow_succ, mul_comm]
    · intro o ho
      cases o with
      | none => exact (ho rfl).elim
      | some a => simp

/-- Any one-attempt failure upper bound amplifies to its kth power. -/
theorem firstSuccess_none_le (p : PMF (Option α)) (b : ℝ≥0∞)
    (h : p none ≤ b) (k : Nat) : firstSuccess p k none ≤ b^k := by
  rw [firstSuccess_none]
  exact pow_le_pow_left' h k

/-- The exact failure formula in ordinary real arithmetic. -/
theorem firstSuccess_none_toReal (p : PMF (Option α)) (k : Nat) :
    (firstSuccess p k none).toReal = ((p none).toReal)^k := by
  rw [firstSuccess_none, ENNReal.toReal_pow]

/-- Success and failure partition the one-attempt sampler. -/
theorem success_add_failure (p : PMF (Option α)) :
    p.toOuterMeasure {o | o.isSome} + p none = 1 := by
  rw [← p.toOuterMeasure_apply_singleton none, toOuterMeasure_apply,
    toOuterMeasure_apply, ← tsum_add]
  convert p.tsum_coe using 1
  apply tsum_congr
  intro o
  cases o <;> simp

/-- The one-attempt failure probability is the complement of success, in reals. -/
theorem failure_toReal (p : PMF (Option α)) :
    (p none).toReal = 1 - (p.toOuterMeasure {o | o.isSome}).toReal := by
  have h := congrArg ENNReal.toReal (success_add_failure p)
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top p _) (p.apply_ne_top none),
    ENNReal.toReal_one] at h
  linarith

/-- A proved single-attempt success lower bound amplifies for the actual retry sampler. -/
theorem firstSuccess_failure_bound (p : PMF (Option α)) (ε : ℝ)
    (h : ε ≤ (p.toOuterMeasure {o | o.isSome}).toReal) (k : Nat) :
    (firstSuccess p k none).toReal ≤ (1-ε)^k := by
  rw [firstSuccess_none_toReal]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  rw [failure_toReal]
  linarith

end PMF
