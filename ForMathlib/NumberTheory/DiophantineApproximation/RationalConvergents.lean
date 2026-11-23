/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import ForMathlib.Data.Nat.GCD.EuclideanBound

/-! # Executable rational convergents and finite Legendre recovery

The natural Euclidean recurrence is connected to Mathlib's real continued
fractions. The actual Euclidean depth gives complete finite enumeration; a proved
logarithmic bound supplies the source-style 2m+2 budget for a sample modulo 2^m.
-/

@[expose] public section
namespace Rat

/-- A computable Euclidean convergent, including the zero denominator convention. -/
def convergentOfNat : Nat → Nat → Nat → ℚ
  | 0, a, b => (a / b : Nat)
  | n+1, a, b => (a / b : Nat) + (convergentOfNat n b (a % b))⁻¹

private theorem convergentOfNat_zero_pair (n : Nat) :
    (∀ b, convergentOfNat n 0 b = 0) ∧ (∀ a, convergentOfNat n a 0 = 0) := by
  induction n with
  | zero => simp [convergentOfNat]
  | succ n ih => simp [convergentOfNat, ih.1, ih.2]

@[simp] theorem convergentOfNat_zero_left (n b : Nat) : convergentOfNat n 0 b = 0 :=
  (convergentOfNat_zero_pair n).1 b

@[simp] theorem convergentOfNat_zero_right (n a : Nat) : convergentOfNat n a 0 = 0 :=
  (convergentOfNat_zero_pair n).2 a

/-- Euclidean denominator descent gives a simple sufficient termination bound. -/
theorem convergentOfNat_eventually (a b n : Nat) (hn : b ≤ n) :
    convergentOfNat n a b = (a : ℚ) / b := by
  induction b using Nat.strong_induction_on generalizing a n with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b; simp
    cases n with
    | zero => omega
    | succ n =>
      have hr : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hrn : a % b ≤ n := by omega
      rw [convergentOfNat, ih (a % b) hr b n hrn, inv_div]
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      have he : ((a % b : Nat) : ℚ) + (b : ℚ) * (a / b : Nat) = a := by
        exact_mod_cast Nat.mod_add_div a b
      field_simp [hbq]
      nlinarith

/-- Stabilization uses the actual number of Euclidean divisions, not the sample value. -/
theorem convergentOfNat_eventually_steps (a b n : Nat) (hn : Nat.euclidSteps a b ≤ n) :
    convergentOfNat n a b = (a : ℚ) / b := by
  induction b using Nat.strong_induction_on generalizing a n with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b; simp
    have hstep : Nat.euclidSteps a b = 1 + Nat.euclidSteps b (a % b) := by
      rw [Nat.euclidSteps, dite_eq_right hb]
    rw [hstep] at hn
    cases n with
    | zero => omega
    | succ n =>
      have hr : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hrn : Nat.euclidSteps b (a % b) ≤ n := by omega
      rw [convergentOfNat, ih (a % b) hr b n hrn, inv_div]
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      have he : ((a % b : Nat) : ℚ) + (b : ℚ) * (a / b : Nat) = a := by
        exact_mod_cast Nat.mod_add_div a b
      field_simp [hbq]
      nlinarith

private theorem floor_nat_ratio (a b : Nat) (hb : 0 < b) :
    ⌊(a : ℝ) / b⌋ = (a / b : Nat) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : ((a % b : Nat) : ℝ) < b := by exact_mod_cast Nat.mod_lt a hb
  have he : ((a % b : Nat) : ℝ) + (b : ℝ) * (a / b : Nat) = a := by
    exact_mod_cast Nat.mod_add_div a b
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [Int.cast_natCast, le_div_iff₀ hbR]
    have := Nat.cast_nonneg (α := ℝ) (a % b)
    nlinarith
  · rw [Int.cast_natCast, div_lt_iff₀ hbR]
    nlinarith

private theorem fract_nat_ratio (a b : Nat) (hb : 0 < b) :
    Int.fract ((a : ℝ) / b) = ((a % b : Nat) : ℝ) / b := by
  rw [Int.fract, floor_nat_ratio a b hb, Int.cast_natCast]
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have he : ((a % b : Nat) : ℝ) + (b : ℝ) * (a / b : Nat) = a := by
    exact_mod_cast Nat.mod_add_div a b
  field_simp [hbR]
  nlinarith

/-- Executable convergents coincide with the existing continued-fraction semantics. -/
theorem convergentOfNat_eq_real (n a b : Nat) :
    convergentOfNat n a b = Real.convergent ((a : ℝ) / b) n := by
  induction n generalizing a b with
  | zero =>
    by_cases hb : b = 0
    · subst b; simp [convergentOfNat]
    · rw [convergentOfNat, Real.convergent_zero, floor_nat_ratio a b (Nat.pos_of_ne_zero hb)]
      norm_cast
  | succ n ih =>
    by_cases hb : b = 0
    · subst b; simp
    · rw [convergentOfNat, Real.convergent_succ, floor_nat_ratio a b (Nat.pos_of_ne_zero hb),
        fract_nat_ratio a b (Nat.pos_of_ne_zero hb), inv_div, ← ih]
      norm_cast

/-- Every real convergent of a rational sample occurs by its actual Euclidean depth. -/
theorem convergentOfNat_index_bound (a b n : Nat) :
    ∃ k ≤ Nat.euclidSteps a b,
      convergentOfNat k a b = Real.convergent ((a : ℝ) / b) n := by
  by_cases hn : n ≤ Nat.euclidSteps a b
  · exact ⟨n, hn, convergentOfNat_eq_real n a b⟩
  · refine ⟨Nat.euclidSteps a b, le_refl _, ?_⟩
    rw [← convergentOfNat_eq_real,
      convergentOfNat_eventually_steps a b _ (le_refl _),
      convergentOfNat_eventually_steps a b n (by omega)]

/-- Complete finite list of denominators for a natural rational sample. -/
def convergentDenominators (a b : Nat) : List Nat :=
  (List.range (Nat.euclidSteps a b + 1)).map (fun n => (convergentOfNat n a b).den)

/-- Legendre proximity supplies a denominator in the actual executable finite list. -/
theorem denominator_mem_convergentDenominators {a b : Nat} {q : ℚ}
    (h : |(a : ℝ) / b - q| < 1 / (2 * (q.den : ℝ)^2)) :
    q.den ∈ convergentDenominators a b := by
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent h
  obtain ⟨k, hk, he⟩ := convergentOfNat_index_bound a b n
  apply List.mem_map.mpr
  refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
  rw [he, ← hn]

/-- A QPE precision of m bits needs at most the source 2m+2 candidate positions. -/
theorem denominator_mem_precision_budget {a b m : Nat} {q : ℚ}
    (hb : b ≤ 2^m)
    (h : |(a : ℝ) / b - q| < 1 / (2 * (q.den : ℝ)^2)) :
    q.den ∈ (List.range (2*m+2)).map (fun n => (convergentOfNat n a b).den) := by
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent h
  obtain ⟨k, hk, he⟩ := convergentOfNat_index_bound a b n
  apply List.mem_map.mpr
  refine ⟨k, List.mem_range.mpr ?_, ?_⟩
  · have := Nat.euclidSteps_le_of_le_two_pow m a b hb
    omega
  · rw [he, ← hn]

/-- The denominator of a natural ratio is reduced by exactly the natural gcd. -/
theorem den_natRatio (j r : Nat) (hr : r ≠ 0) :
    ((j : ℚ) / r).den = r / j.gcd r := by
  have he : (j : ℚ) / r = mkRat (j : Int) r := by
    rw [mkRat_eq_divInt, divInt_eq_div]
    simp
  rw [he, den_mkRat]
  simp [hr, Nat.gcd_comm]

@[simp] theorem den_natRatio_of_coprime {j r : Nat} (hr : r ≠ 0) (hjr : j.Coprime r) :
    ((j : ℚ) / r).den = r := by
  rw [den_natRatio j r hr, hjr.gcd_eq_one, Nat.div_one]

private theorem num_natCast_add (k : Nat) (q : ℚ) :
    ((k : ℚ) + q).num = (k : Int) * q.den + q.num := by
  have h := Rat.add_num_den' (k : ℚ) q
  simp only [num_natCast, den_natCast, natCast_add_den, Nat.cast_one,
    mul_one] at h
  exact mul_right_cancel₀ (by exact_mod_cast q.den_ne_zero) h

private theorem num_pos_of_pos {q : ℚ} (h : 0 < q) : 0 < q.num := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h.le
  have hz : q.num ≠ 0 := by
    intro hz
    exact (ne_of_gt h) (Rat.num_eq_zero.mp hz)
  omega

private theorem num_natCast_add_inv (k : Nat) (q : ℚ) (hq : 0 < q) :
    ((k : ℚ) + q⁻¹).num = (k : Int) * q.num + q.den := by
  have hp := num_pos_of_pos hq
  rw [num_natCast_add, den_inv_of_ne_zero (ne_of_gt hq), num_inv,
    Int.sign_eq_one_of_pos hp, one_mul, Int.natCast_natAbs, abs_of_pos hp]

theorem convergentOfNat_nonneg (n a b : Nat) : 0 ≤ convergentOfNat n a b := by
  induction n generalizing a b with
  | zero => simp [convergentOfNat]
  | succ n ih =>
    rw [convergentOfNat]
    exact add_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (ih _ _))

theorem floor_le_convergentOfNat (n a b : Nat) :
    (a / b : Nat) ≤ convergentOfNat n a b := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [convergentOfNat]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (convergentOfNat_nonneg _ _ _))

private theorem convergentOfNat_pos_of_le (n a b : Nat) (hb : 0 < b) (hba : b ≤ a) :
    0 < convergentOfNat n a b := by
  have hq : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hba)
  have hqR : (1 : ℚ) ≤ (a / b : Nat) := by exact_mod_cast hq
  exact lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1)
    (le_trans hqR (floor_le_convergentOfNat n a b))

/-- Numerators and normalized denominators of the actual nonnegative rational
convergents are nondecreasing, including the stable tail after termination. -/
theorem convergentOfNat_num_den_le_succ (n a b : Nat) :
    (convergentOfNat n a b).num ≤ (convergentOfNat (n+1) a b).num ∧
      (convergentOfNat n a b).den ≤ (convergentOfNat (n+1) a b).den := by
  induction n generalizing a b with
  | zero =>
    constructor
    · rw [convergentOfNat, convergentOfNat, num_natCast_add, num_natCast]
      have hden : (1 : Int) ≤ (convergentOfNat 0 b (a%b))⁻¹.den := by
        exact_mod_cast (convergentOfNat 0 b (a%b))⁻¹.den_pos
      have hnum : 0 ≤ (convergentOfNat 0 b (a%b))⁻¹.num :=
        Rat.num_nonneg.mpr (inv_nonneg.mpr (convergentOfNat_nonneg _ _ _))
      have hk : (0 : Int) ≤ (a/b : Nat) := Nat.cast_nonneg _
      nlinarith
    · simp only [convergentOfNat, den_natCast]
      exact Nat.one_le_iff_ne_zero.mpr (convergentOfNat 1 a b).den_ne_zero
  | succ n ih =>
    by_cases hb : b = 0
    · subst b; simp
    by_cases hr : a % b = 0
    · simp [convergentOfNat, hr]
    have hp : 0 < a % b := Nat.pos_of_ne_zero hr
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hq := convergentOfNat_pos_of_le n b (a%b) hp hlt.le
    have hq' := convergentOfNat_pos_of_le (n+1) b (a%b) hp hlt.le
    obtain ⟨hnum,hden⟩ := ih b (a%b)
    have hleft : convergentOfNat (n+1) a b =
        (a/b : Nat) + (convergentOfNat n b (a%b))⁻¹ := rfl
    have hright : convergentOfNat (n+1+1) a b =
        (a/b : Nat) + (convergentOfNat (n+1) b (a%b))⁻¹ := rfl
    simp only [hleft, hright]
    constructor
    · simp only [num_natCast_add_inv _ _ hq,
        num_natCast_add_inv _ _ hq']
      have hm := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg (α:=Int) (a/b))
      have hd : ((convergentOfNat n b (a%b)).den : Int) ≤
          (convergentOfNat (n+1) b (a%b)).den := by exact_mod_cast hden
      linarith
    · simp only [natCast_add_den,
        den_inv_of_ne_zero (ne_of_gt hq), den_inv_of_ne_zero (ne_of_gt hq')]
      exact_mod_cast (show ((convergentOfNat n b (a%b)).num.natAbs : Int) ≤
          (convergentOfNat (n+1) b (a%b)).num.natAbs by
        simpa only [Int.natCast_natAbs, abs_of_pos (num_pos_of_pos hq),
          abs_of_pos (num_pos_of_pos hq')] using hnum)

/-- Normalized denominators are monotone for every natural rational sample. -/
theorem monotone_convergentOfNat_den (a b : Nat) :
    Monotone (fun n => (convergentOfNat n a b).den) :=
  monotone_nat_of_le_succ (fun n => (convergentOfNat_num_den_le_succ n a b).2)

end Rat
