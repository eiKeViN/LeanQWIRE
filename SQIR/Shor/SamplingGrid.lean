/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # Nearest finite sampling grid for Shor order finding

`nearest Q r j` is computed with exact rational arithmetic. Ties are rounded
upwards, matching the pinned source's `up (x - 1/2)` convention. The signed
error interval is chosen to feed the general QPE theorem; its absolute version
feeds continued-fraction recovery. No probabilistic or quantum premise is hidden
in this deterministic grid bridge.
-/

@[expose] public section
namespace SQIR.Shor.SamplingGrid

/-- Exact nearest grid index; no real-number computation is required. -/
def nearest (Q r j : Nat) : Nat := (round ((j : ℚ) * Q / r)).toNat

private theorem round_nonneg (Q r j : Nat) :
    0 ≤ round ((j : ℚ) * Q / r) := by
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by positivity)

/-- Natural conversion loses no information because the rounded fraction is nonnegative. -/
theorem nearest_intCast (Q r j : Nat) :
    (nearest Q r j : ℤ) = round ((j : ℚ) * Q / r) := by
  exact Int.toNat_of_nonneg (round_nonneg Q r j)

/-- The same exact rounded integer, viewed in the rational field. -/
theorem nearest_ratCast (Q r j : Nat) :
    (nearest Q r j : ℚ) = (round ((j : ℚ) * Q / r) : ℚ) := by
  exact_mod_cast nearest_intCast Q r j

/-- Half-open nearest-integer cell, with upward tie breaking. -/
theorem nearest_cell (Q r j : Nat) :
    (nearest Q r j : ℚ) - 1/2 ≤ (j : ℚ)*Q/r ∧
      (j : ℚ)*Q/r < (nearest Q r j : ℚ) + 1/2 := by
  rw [nearest_ratCast]
  exact round_eq_iff.mp rfl

/-- Grid samples are strictly increasing once grid resolution is at least the order. -/
theorem nearest_strictMono {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q) :
    StrictMono (nearest Q r) := by
  intro i j hij
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hrQ' : (r : ℚ) ≤ Q := by exact_mod_cast hrQ
  have hij' : (i : ℚ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hQ : (0 : ℚ) ≤ Q := by positivity
  have hsep : (i : ℚ)*Q/r + 1 ≤ (j : ℚ)*Q/r := by
    apply (le_div_iff₀ hr').mpr
    have hi : ((i : ℚ)*Q/r)*r = (i : ℚ)*Q := div_mul_cancel₀ _ hr'.ne'
    have hijQ := mul_le_mul_of_nonneg_right hij' hQ
    nlinarith
  have hi := (nearest_cell Q r i).1
  have hj := (nearest_cell Q r j).2
  have hlt : (nearest Q r i : ℚ) < nearest Q r j := by linarith
  exact_mod_cast hlt

/-- Distinct eigenphase indices never collide in the selected sample map. -/
theorem nearest_injective {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q) :
    Function.Injective (nearest Q r) := (nearest_strictMono hr hrQ).injective

/-- Every valid eigenphase index produces a representable grid outcome. -/
theorem nearest_lt {Q r j : Nat} (hr : 0 < r) (hrQ : r ≤ Q) (hj : j < r) :
    nearest Q r j < Q := by
  have hlt := nearest_strictMono hr hrQ hj
  have hend : nearest Q r r = Q := by
    unfold nearest
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
    have he : (r : ℚ)*Q/r = Q := by field_simp
    rw [he, round_natCast]
    simp
  simpa only [hend] using hlt

/-- The finite sample used by probability sums and measurement outcomes. -/
def sample {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q) (j : Fin r) : Fin Q :=
  ⟨nearest Q r j, nearest_lt hr hrQ j.isLt⟩

theorem sample_injective {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q) :
    Function.Injective (sample hr hrQ) := by
  intro i j h
  apply Fin.ext
  exact nearest_injective hr hrQ (congrArg Fin.val h)

/-- Signed grid error in the exact interval required by general QPE. -/
theorem phase_error_rat {Q r j : Nat} (hQ : 0 < Q) (hr : 0 < r) :
    -(1 / (2 * (Q : ℚ))) ≤ (j : ℚ)/r - (nearest Q r j : ℚ)/Q ∧
      (j : ℚ)/r - (nearest Q r j : ℚ)/Q < 1/(2*(Q : ℚ)) := by
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hc := nearest_cell Q r j
  have he : (j : ℚ)/r - (nearest Q r j : ℚ)/Q =
      ((j : ℚ)*Q/r - nearest Q r j)/Q := by field_simp
  have hhalf : (1/(2*(Q : ℚ)))*Q = 1/2 := by field_simp
  rw [he]
  constructor
  · apply (le_div_iff₀ hQ').mpr
    rw [neg_mul, hhalf]
    linarith [hc.1]
  · apply (div_lt_iff₀ hQ').mpr
    rw [hhalf]
    linarith [hc.2]

/-- Real-valued signed error, directly consumable by quantum eigenphase statements. -/
theorem phase_error {Q r j : Nat} (hQ : 0 < Q) (hr : 0 < r) :
    -(1 / (2 * (Q : ℝ))) ≤ (j : ℝ)/r - (nearest Q r j : ℝ)/Q ∧
      (j : ℝ)/r - (nearest Q r j : ℝ)/Q < 1/(2*(Q : ℝ)) := by
  have h := phase_error_rat (j := j) hQ hr
  constructor
  · have hh := (Rat.cast_le (K := ℝ)).mpr h.1
    simpa using hh
  · have hh := (Rat.cast_lt (K := ℝ)).mpr h.2
    simpa using hh

/-- Absolute approximation error, directly consumable by Legendre recovery. -/
theorem approximation {Q r j : Nat} (hQ : 0 < Q) (hr : 0 < r) :
    |(nearest Q r j : ℝ)/Q - (j : ℝ)/r| ≤ 1/(2*(Q : ℝ)) := by
  rw [abs_sub_comm, abs_le]
  exact ⟨(phase_error hQ hr).1, (phase_error hQ hr).2.le⟩

/-- The stronger Shor grid resolution discharges Legendre's strict threshold. -/
theorem legendre_approximation {Q r j : Nat} (hr : 0 < r) (hrQ : r^2 < Q) :
    |(nearest Q r j : ℝ)/Q - (j : ℝ)/r| < 1/(2*(r : ℝ)^2) := by
  have hQ : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hrQ
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hbound : (r : ℝ)^2 < Q := by exact_mod_cast hrQ
  calc
    _ ≤ 1/(2*(Q : ℝ)) := approximation hQ hr
    _ < _ := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

end SQIR.Shor.SamplingGrid
