/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-! # Normalized cyclic Fourier coefficients for finite counting bases -/
@[expose] public section
noncomputable section
namespace ZMod
open scoped BigOperators ComplexConjugate
variable {r : Nat} [NeZero r]

/-- One over square root of the cycle length, with counting rather than averaged norm. -/
def fourierScale (r : Nat) : ℂ := (Real.sqrt r : ℝ)⁻¹

/-- Negative phase makes a forward cyclic shift have positive eigenphase. -/
def fourierCoefficient (j i : ZMod r) : ℂ := fourierScale r * stdAddChar (-(i*j))

theorem sum_stdAddChar_mul (t : ZMod r) :
    (∑ i : ZMod r, stdAddChar (t*i)) = if t = 0 then (r : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar r h)

theorem fourierScale_sq (r : Nat) [NeZero r] :
    fourierScale r * fourierScale r * (r : ℂ) = 1 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hs := Real.sq_sqrt hr.le
  unfold fourierScale
  norm_cast
  field_simp
  exact hs.symm

@[simp] theorem conj_fourierScale (r : Nat) : conj (fourierScale r) = fourierScale r := by
  simp [fourierScale]

/-- Exact orthogonality with the ordinary counting inner product. -/
theorem fourierCoefficient_inner (j k : ZMod r) :
    (∑ i : ZMod r, conj (fourierCoefficient j i) * fourierCoefficient k i) =
      if j = k then 1 else 0 := by
  have hp (i : ZMod r) :
      conj (fourierCoefficient j i) * fourierCoefficient k i =
        (fourierScale r * fourierScale r) * stdAddChar ((j-k)*i) := by
    simp only [fourierCoefficient, map_mul, conj_fourierScale,
      ← AddChar.map_neg_eq_conj, neg_neg]
    rw [show (j-k)*i = i*j + -(i*k) by ring, AddChar.map_add_eq_mul]
    ring
  simp_rw [hp]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases h : j = k
  · simp only [h, sub_self, ite_true]
    exact fourierScale_sq r
  · simp [sub_ne_zero.mpr h, h]

/-- A basis vector at cyclic zero is the uniform sum of normalized Fourier columns. -/
theorem fourierCoefficient_sum (i : ZMod r) :
    fourierScale r * (∑ j : ZMod r, fourierCoefficient j i) = if i = 0 then 1 else 0 := by
  simp only [fourierCoefficient, ← Finset.mul_sum]
  rw [show (∑ j : ZMod r, stdAddChar (-(i*j))) =
    ∑ j : ZMod r, stdAddChar ((-i)*j) by simp only [neg_mul], sum_stdAddChar_mul]
  by_cases h : i = 0
  · simp only [h, neg_zero, ite_true]
    simpa only [← mul_assoc] using fourierScale_sq r
  · simp [h]

/-- Forward cyclic translation multiplies the Fourier column by the positive character. -/
theorem fourierCoefficient_sub_one (j i : ZMod r) :
    fourierCoefficient j (i-1) = stdAddChar j * fourierCoefficient j i := by
  rw [fourierCoefficient, fourierCoefficient,
    show -((i-1)*j) = j + -(i*j) by ring, AddChar.map_add_eq_mul]
  ring

end ZMod
