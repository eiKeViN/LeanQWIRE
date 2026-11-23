/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.Basic
public import SQIR.Shor.Registers
public import SQIR.Shor.QPEGeneral.Grid
public import ForMathlib.Analysis.SpecialFunctions.Trigonometric.FiniteSum

/-! # Nearest-grid probability for the actual phase-estimation circuit

An arbitrary real eigenphase within half a grid spacing of a register label has
probability at least `1/4` at that label. This elementary, deliberately weaker
constant is proved from the actual inverse-QFT entries and the normalized target
vector; it does not assume the source's sharper `4 / π²` estimate.
-/

@[expose] public section
namespace SQIR.Examples.QFT
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

@[simp] theorem star_root : star root = root := by simp [root]

/-- Two Hadamard normalization factors give the reciprocal dimension. -/
theorem root_mul_root : root * root = (1/2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs' : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by simpa only [pow_two] using hs
  simp only [root]
  rw [div_mul_div_comm, hs']
  norm_num

@[simp] theorem star_turn (t : ℝ) : star (turn t) = turn (-t) := by
  change (starRingEnd ℂ) (turn t) = _
  rw [turn, ← Complex.exp_conj, turn]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Matrix entries of the actual structural adjoint of the physical QFT. -/
theorem inverse_entry (k : Nat) (x z : Register k) :
    (inverse k).matrix.val z x =
      root^k * turn (-((value z : ℝ) * value x / 2^k)) := by
  simp only [inverse, UnitaryProgram.matrix_dagger, Matrix.UnitaryGroup.inv_val,
    Matrix.star_apply, fourier_entry, star_mul, star_pow, star_root, star_turn]
  ring

end SQIR.Examples.QFT

namespace SQIR.Shor
open scoped BigOperators
open Examples
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The actual inverse-QFT amplitude is the normalized finite Fourier sum.
The finite integer indexing is the proved big-endian register equivalence. -/
theorem inverse_phase_amplitude (k : Nat) (θ : ℝ) (z : Register k) :
    (QFT.inverse k).matrix.val.mulVec (QPE.phaseState k θ) z =
      (1 / (2^k : ℂ)) * ∑ j : Fin (2^k),
        Complex.exp (((2*Real.pi*(θ - (QFT.value z : ℝ)/2^k) * (j.val : ℝ) : ℝ) : ℂ) * Complex.I) := by
  classical
  have hr : QFT.root^k * QFT.root^k = (1/(2^k : ℂ)) := by
    rw [← mul_pow, QFT.root_mul_root, div_pow]
    simp
  calc
    _ = ∑ x : Register k, (QFT.root^k * QFT.root^k) *
        QFT.turn ((θ - (QFT.value z : ℝ)/2^k) * QFT.value x) := by
      simp only [Matrix.mulVec, dotProduct, QFT.inverse_entry, QPE.phaseState]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = (QFT.root^k * QFT.root^k) *
            (QFT.turn (-((QFT.value z : ℝ)*QFT.value x/2^k)) *
             QFT.turn (θ * QFT.value x)) := by ring
        _ = _ := by rw [← QFT.turn_add]; congr 2; ring
    _ = (1/(2^k : ℂ)) * ∑ x : Register k,
        QFT.turn ((θ - (QFT.value z : ℝ)/2^k) * QFT.value x) := by
      rw [hr, Finset.mul_sum]
    _ = _ := by
      congr 1
      have h := (Register.toFinBE k).sum_comp (fun j : Fin (2^k) =>
        QFT.turn ((θ - (QFT.value z : ℝ)/2^k) * (j.val : ℝ)))
      simp only [Register.toFinBE_val] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      unfold QFT.turn
      congr 1
      push_cast
      ring

/-- Every real phase within half a grid interval has squared amplitude at least `1/4`.
Both endpoints are included, and width zero is covered. -/
theorem inverse_phase_normSq_lowerBound (k : Nat) (θ : ℝ) (z : Register k)
    (hnear : |θ - (QFT.value z : ℝ)/2^k| ≤ 1/(2*(2^k : ℝ))) :
    (1/4 : ℝ) ≤ Complex.normSq
      ((QFT.inverse k).matrix.val.mulVec (QPE.phaseState k θ) z) := by
  let δ : ℝ := θ - (QFT.value z : ℝ)/2^k
  have hQ : (0 : ℝ) < (2^k : Nat) := by positivity
  have hδ : |δ| * (2*(2^k : ℝ)) ≤ 1 := by
    exact (le_div_iff₀ (by positivity)).mp hnear
  have hstep : (2*Real.pi*δ)^2 * ((2^k : Nat) : ℝ)^2 ≤ Real.pi^2 := by
    have hb : (2*δ*(2^k : ℝ))^2 ≤ 1 := by
      have habs : |2*δ*(2^k : ℝ)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < 2^k)]
        nlinarith
      have hlo := (abs_le.mp habs).1
      have hhi := (abs_le.mp habs).2
      nlinarith
    have hp := mul_nonneg (sq_nonneg Real.pi) (show 0 ≤ 1-(2*δ*(2^k : ℝ))^2 by linarith)
    norm_cast at hQ ⊢
    push_cast
    nlinarith
  have hs := Complex.normSq_sum_exp_mul_I_lowerBound
    (n := 2^k) (by positivity) (2*Real.pi*δ) hstep
  rw [inverse_phase_amplitude, Complex.normSq_mul]
  have hnorm : Complex.normSq (1/(2^k : ℂ)) = 1/(2^k : ℝ)^2 := by
    rw [map_div₀, map_one, map_pow, Complex.normSq_ofNat]
    rw [mul_pow, ← pow_two]
  rw [hnorm, one_div_mul_eq_div]
  have he : (∑ j : Fin (2^k),
      Complex.exp (((2*Real.pi*δ*(j.val : ℝ) : ℝ) : ℂ)*Complex.I)) =
      (∑ j : Fin (2^k),
      Complex.exp (((2*Real.pi*(θ - (QFT.value z : ℝ)/2^k)*(j.val : ℝ) : ℝ) : ℂ)*Complex.I)) := rfl
  rw [he] at hs
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hs
  have hden : (0 : ℝ) < (2^k : ℝ)^2 := by positivity
  apply (le_div_iff₀ hden).mpr
  nlinarith

/-- The executable rounded Shor sample automatically supplies the half-grid hypothesis. -/
theorem inverse_phase_nearest_lowerBound (k : Nat) {r : Nat}
    (hr : 0 < r) (hrQ : r ≤ 2^k) (j : Fin r) :
    (1/4 : ℝ) ≤ Complex.normSq ((QFT.inverse k).matrix.val.mulVec
      (QPE.phaseState k ((j.val : ℝ)/r))
      (Register.ofNatBE k (SamplingGrid.nearest (2^k) r j.val))) := by
  apply inverse_phase_normSq_lowerBound
  rw [Register.value_ofNatBE_of_lt (SamplingGrid.nearest_lt hr hrQ j.isLt), abs_sub_comm]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (SamplingGrid.approximation (Q := 2^k) (j := j.val) (by positivity) hr)

/-- Measuring the estimator of the actual variable-power circuit gives this exact marginal. -/
theorem variable_outcomeProbability {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ) (z : Register k)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ)
    (hψ : ∑ y, Complex.normSq (ψ y) = 1) :
    QPE.outcomeProbability ((QPE.variableCircuit W).matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) ψ)) z =
      Complex.normSq ((QFT.inverse k).matrix.val.mulVec (QPE.phaseState k θ) z) := by
  rw [QPE.variable_semantics W ψ θ hW]
  simp only [QPE.outcomeProbability, QPE.joint, Equiv.apply_symm_apply, Complex.normSq_mul]
  rw [← Finset.mul_sum, hψ, mul_one]

/-- A half-grid approximation gives a proved positive outcome probability on the actual circuit. -/
theorem variable_nearest_probability {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ) (z : Register k)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ)
    (hψ : ∑ y, Complex.normSq (ψ y) = 1)
    (hnear : |θ - (QFT.value z : ℝ)/2^k| ≤ 1/(2*(2^k : ℝ))) :
    (1/4 : ℝ) ≤ QPE.outcomeProbability ((QPE.variableCircuit W).matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) ψ)) z := by
  rw [variable_outcomeProbability W ψ θ z hW hψ]
  exact inverse_phase_normSq_lowerBound k θ z hnear

/-- Genuine powers of a single program satisfy the same nearest-grid estimate. -/
theorem nearest_probability {n : Nat} (k : Nat) (U : UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ) (z : Register k)
    (hU : U.matrix.val.mulVec ψ = QFT.turn θ • ψ)
    (hψ : ∑ y, Complex.normSq (ψ y) = 1)
    (hnear : |θ - (QFT.value z : ℝ)/2^k| ≤ 1/(2*(2^k : ℝ))) :
    (1/4 : ℝ) ≤ QPE.outcomeProbability ((QPE.circuit k U).matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) ψ)) z :=
  variable_nearest_probability (QPE.powers k U) ψ θ z
    (QPE.powers_eigenvector k U ψ θ hU) hψ hnear

/-- An eigenphase indexed by an exact order uses the executable nearest sample directly. -/
theorem nearestGrid_probability {n : Nat} (k : Nat) (U : UnitaryProgram n)
    (ψ : Register n → ℂ) {r : Nat} (hr : 0 < r) (hrQ : r ≤ 2^k) (j : Fin r)
    (hU : U.matrix.val.mulVec ψ = QFT.turn ((j.val : ℝ)/r) • ψ)
    (hψ : ∑ y, Complex.normSq (ψ y) = 1) :
    (1/4 : ℝ) ≤ QPE.outcomeProbability ((QPE.circuit k U).matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) ψ))
      (Register.ofNatBE k (SamplingGrid.nearest (2^k) r j.val)) := by
  rw [QPE.circuit, variable_outcomeProbability _ ψ _ _
    (QPE.powers_eigenvector k U ψ _ hU) hψ]
  exact inverse_phase_nearest_lowerBound k hr hrQ j

/-- The same estimate holds for the emitted native U3/CNOT instruction list. -/
theorem native_nearest_probability {n : Nat} (k : Nat) (U : UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ) (z : Register k)
    (hU : U.matrix.val.mulVec ψ = QFT.turn θ • ψ)
    (hψ : ∑ y, Complex.normSq (ψ y) = 1)
    (hnear : |θ - (QFT.value z : ℝ)/2^k| ≤ 1/(2*(2^k : ℝ))) :
    (1/4 : ℝ) ≤ QPE.outcomeProbability ((QPE.circuit k U).lower.matrix.val.mulVec
      (QPE.joint (Pi.single (fun _ => false) 1) ψ)) z := by
  rw [UnitaryProgram.lower_correct]
  exact nearest_probability k U ψ θ z hU hψ hnear

end SQIR.Shor
