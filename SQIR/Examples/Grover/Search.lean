/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Grover.Basic
public import SQIR.Examples.Grover.Angle
public import SQIR.Examples.Grover.Rotation

/-! # Normalized Grover subspaces and actual-circuit iteration -/
@[expose] public section
namespace SQIR.Examples.Grover
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Number of marked assignments. -/
def goodCount {n : Nat} (f : Register n → Bool) : ℝ :=
  ((Finset.univ.filter (fun x => f x)).card : ℝ)

noncomputable def goodState {n : Nat} (f : Register n → Bool) : Register n → ℂ :=
  fun x => if f x then ((Real.sqrt (goodCount f))⁻¹ : ℝ) else 0

noncomputable def badState {n : Nat} (f : Register n → Bool) : Register n → ℂ :=
  goodState (fun x => !(f x))

/-- Oracle promise is imposed on every basis vector, retaining its full complex phase. -/
def PhaseOracle {n : Nat} (U : UnitaryProgram n) (f : Register n → Bool) : Prop :=
  ∀ x, U.matrix.val.mulVec (Pi.single x 1) = (if f x then (-1 : ℂ) else 1) • Pi.single x 1

private theorem oracle_entry {n : Nat} {U : UnitaryProgram n} {f : Register n → Bool}
    (hU : PhaseOracle U f) (x y : Register n) :
    U.matrix.val x y = if x = y then (if f x then (-1 : ℂ) else 1) else 0 := by
  have h := congrFun (hU y) x
  by_cases he : x = y
  · subst y
    simpa [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h
  · simpa [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, Pi.single_apply,
      he, Ne.symm he] using h

theorem oracle_action {n : Nat} {U : UnitaryProgram n} {f : Register n → Bool}
    (hU : PhaseOracle U f) (v : Register n → ℂ) (x : Register n) :
    U.matrix.val.mulVec v x = (if f x then (-1 : ℂ) else 1) * v x := by
  simp only [Matrix.mulVec, dotProduct, oracle_entry hU, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem count_complement {n : Nat} (f : Register n → Bool) :
    goodCount (fun x => !(f x)) = (2 : ℝ)^n - goodCount f := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Register n)))
    (p := fun x => f x = true)
  have hc : Fintype.card (Register n) = 2^n := by simp [Register]
  unfold goodCount
  have h' := congrArg (fun k : Nat => (k : ℝ)) h
  simp only [Nat.cast_add, Finset.card_univ, hc, Nat.cast_pow, Nat.cast_ofNat] at h'
  have he : (Finset.univ.filter (fun x => !(f x))).card =
      (Finset.univ.filter (fun x => ¬ f x = true)).card := by
    congr 1
  rw [he]
  linarith

private theorem count_nonneg {n : Nat} (f : Register n → Bool) : 0 ≤ goodCount f := by
  exact Nat.cast_nonneg _

private theorem sqrt_sum {n : Nat} (f : Register n → Bool) :
    (∑ x, goodState f x) = (Real.sqrt (goodCount f) : ℂ) := by
  have hs : (Real.sqrt (goodCount f) : ℂ)^2 = (goodCount f : ℂ) := by
    exact_mod_cast Real.sq_sqrt (count_nonneg f)
  unfold goodState
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, Complex.ofReal_inv]
  change (goodCount f : ℂ) * (Real.sqrt (goodCount f) : ℂ)⁻¹ = _
  rw [← hs, pow_two]
  by_cases h : (Real.sqrt (goodCount f) : ℂ) = 0
  · simp [h]
  · field_simp

/-- Marked-state amplitudes are normalized exactly. -/
theorem good_normalized {n : Nat} (f : Register n → Bool) (hK : 0 < goodCount f) :
    (∑ x, if f x then Complex.normSq (goodState f x) else 0) = 1 := by
  have hl (x : Register n) :
      (if f x then Complex.normSq (goodState f x) else 0) =
        if f x then ((Real.sqrt (goodCount f))⁻¹)^2 else 0 := by
    cases hf : f x <;> simp [goodState, hf, Complex.normSq_ofReal, pow_two]
  simp_rw [hl]

  have hs : (Real.sqrt (goodCount f))^2 = goodCount f := Real.sq_sqrt (count_nonneg f)
  have hk : goodCount f ≠ 0 := ne_of_gt hK
  simp only [inv_pow, hs, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_zero, add_zero]
  change goodCount f * (goodCount f)⁻¹ = 1
  exact mul_inv_cancel₀ hk

/-- Initial uniform preparation is the normalized good/bad rotation state. -/
theorem uniform_decomposition {n : Nat} (f : Register n → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^n) :
    uniform n = rotationState (angle ((2 : ℝ)^n) (goodCount f)) (goodState f) (badState f) := by
  funext x
  rw [uniform_const]
  simp only [rotationState, Pi.add_apply, Pi.smul_apply, smul_eq_mul, goodState,
    badState, count_complement]
  cases hf : f x
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    exact_mod_cast (cos_angle_normalized ((2 : ℝ)^n) (goodCount f) hK hKN).symm
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    exact_mod_cast (sin_angle_normalized ((2 : ℝ)^n) (goodCount f) hK hKN).symm

/-- Exact linear phase oracle used for the independent data-space specification. -/
noncomputable def phaseLinear {n : Nat} (f : Register n → Bool) :
    (Register n → ℂ) →ₗ[ℂ] (Register n → ℂ) :=
  (Matrix.diagonal (fun x => if f x then (-1 : ℂ) else 1)).mulVecLin

/-- One oracle/reflection step on the data subspace. Physical padded realization is separate. -/
noncomputable def stepLinear (n : Nat) (f : Register (n+1) → Bool) :
    (Register (n+1) → ℂ) →ₗ[ℂ] (Register (n+1) → ℂ) :=
  (diffusion n).matrix.val.mulVecLin.comp (phaseLinear f)

theorem phase_good {n : Nat} (f : Register n → Bool) : phaseLinear f (goodState f) = -goodState f := by
  funext x
  simp only [phaseLinear, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  cases hf : f x <;> simp [goodState, hf]

theorem phase_bad {n : Nat} (f : Register n → Bool) : phaseLinear f (badState f) = badState f := by
  funext x
  simp only [phaseLinear, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  cases hf : f x <;> simp [badState, goodState, hf]

private theorem diffusion_indicator (n : Nat) (f : Register (n+1) → Bool) :
    (diffusion n).matrix.val.mulVec (goodState f) = goodState f -
      (((2 * Real.sqrt (goodCount f) / Real.sqrt ((2 : ℝ)^(n+1))) : ℝ) : ℂ) • uniform (n+1) := by
  funext x
  rw [diffusion_action, sqrt_sum]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uniform_const]
  congr 1
  have hs : Real.sqrt ((2 : ℝ)^(n+1)) ^ 2 = (2 : ℝ)^(n+1) :=
    Real.sq_sqrt (by positivity)
  have hN : Real.sqrt ((2 : ℝ)^(n+1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hc : (2 / ((2 : ℝ)^(n+1))) * Real.sqrt (goodCount f) =
      (2 * Real.sqrt (goodCount f) / Real.sqrt ((2 : ℝ)^(n+1))) *
        (Real.sqrt ((2 : ℝ)^(n+1)))⁻¹ := by
    field_simp
    rw [hs]
    ring
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using congrArg Complex.ofReal hc

/-- The reflection's actions on the normalized good and bad states. -/
theorem diffusion_good (n : Nat) (f : Register (n+1) → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) :
    (diffusion n).matrix.val.mulVec (goodState f) = goodState f -
      (2 * Real.sin (angle ((2 : ℝ)^(n+1)) (goodCount f)) : ℂ) • uniform (n+1) := by
  rw [diffusion_indicator, sin_angle _ _ hK hKN, Real.sqrt_div (count_nonneg f)]
  congr 2
  push_cast
  ring

theorem diffusion_bad (n : Nat) (f : Register (n+1) → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) :
    (diffusion n).matrix.val.mulVec (badState f) = badState f -
      (2 * Real.cos (angle ((2 : ℝ)^(n+1)) (goodCount f)) : ℂ) • uniform (n+1) := by
  rw [badState, diffusion_indicator, count_complement, cos_angle _ _ hK hKN,
    Real.sqrt_div (sub_nonneg.mpr hKN.le)]
  congr 2
  push_cast
  ring

/-- Actual one-step dynamics on the marked-state basis vector. -/
theorem step_good (n : Nat) (f : Register (n+1) → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) :
    stepLinear n f (goodState f) =
      (-(Real.cos (2 * angle ((2 : ℝ)^(n+1)) (goodCount f))) : ℂ) • goodState f +
      (Real.sin (2 * angle ((2 : ℝ)^(n+1)) (goodCount f)) : ℂ) • badState f := by
  simp only [stepLinear, LinearMap.comp_apply, phase_good, Matrix.mulVecLin_apply,
    Matrix.mulVec_neg]
  rw [diffusion_good n f hK hKN, uniform_decomposition f hK hKN]
  simp only [rotationState, Real.cos_two_mul_eq_one_sub, Real.sin_two_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  module

/-- Actual one-step dynamics on the unmarked-state basis vector. -/
theorem step_bad (n : Nat) (f : Register (n+1) → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) :
    stepLinear n f (badState f) =
      (-(Real.sin (2 * angle ((2 : ℝ)^(n+1)) (goodCount f))) : ℂ) • goodState f -
      (Real.cos (2 * angle ((2 : ℝ)^(n+1)) (goodCount f)) : ℂ) • badState f := by
  simp only [stepLinear, LinearMap.comp_apply, phase_bad, Matrix.mulVecLin_apply]
  rw [diffusion_bad n f hK hKN, uniform_decomposition f hK hKN]
  simp only [rotationState, Real.cos_two_mul, Real.sin_two_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  module

/-- Full exact iteration, including the source convention's alternating global scalar. -/
theorem iterate_correct (n : Nat) (f : Register (n+1) → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) (i : Nat) :
    (stepLinear n f)^[i] (uniform (n+1)) = (-1 : ℂ)^i •
      rotationState (((2*i+1 : Nat) : ℝ) * angle ((2 : ℝ)^(n+1)) (goodCount f))
        (goodState f) (badState f) := by
  rw [uniform_decomposition f hK hKN]
  exact rotation_iterate _ _ _ _ (step_good n f hK hKN) (step_bad n f hK hKN) i

/-- The probability of a satisfying outcome after i queries is the source sine-squared law. -/
theorem success_probability (n : Nat) (f : Register (n+1) → Bool)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) (i : Nat) :
    (∑ x, if f x then Complex.normSq (((stepLinear n f)^[i]) (uniform (n+1)) x) else 0) =
      Real.sin ((((2*i+1 : Nat) : ℝ) * angle ((2 : ℝ)^(n+1)) (goodCount f)))^2 := by
  rw [iterate_correct n f hK hKN i]
  apply rotation_probability (fun x => f x = true)
  · intro x hx
    simp [badState, goodState, hx]
  · exact good_normalized f hK

/-- Actual data-register oracle/reflection gate program. -/
noncomputable def body {n : Nat} (U : UnitaryProgram (n+1)) : UnitaryProgram (n+1) :=
  U.seq (diffusion n)

/-- Actual preparation and i iterations, ready for native lowering. -/
noncomputable def circuit {n : Nat} (U : UnitaryProgram (n+1)) (i : Nat) : UnitaryProgram (n+1) :=
  (BernsteinVazirani.hadamards (n+1)).seq ((body U).repeat i)

theorem body_action {n : Nat} {U : UnitaryProgram (n+1)} {f : Register (n+1) → Bool}
    (hU : PhaseOracle U f) (v : Register (n+1) → ℂ) :
    (body U).matrix.val.mulVec v = stepLinear n f v := by
  simp only [body, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    stepLinear, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  congr 1
  funext x
  rw [oracle_action hU]
  simp [phaseLinear, Matrix.mulVec_diagonal]

/-- The exact sine/cosine vector theorem reaches an actual gate program. -/
theorem circuit_correct {n : Nat} {U : UnitaryProgram (n+1)} {f : Register (n+1) → Bool}
    (hU : PhaseOracle U f) (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1))
    (i : Nat) :
    (circuit U i).matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      (-1 : ℂ)^i • rotationState (((2*i+1 : Nat) : ℝ) * angle ((2 : ℝ)^(n+1)) (goodCount f))
        (goodState f) (badState f) := by
  simp only [circuit, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  have hprep : (BernsteinVazirani.hadamards (n+1)).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) = uniform (n+1) := by
    funext x
    simp [Matrix.col, Matrix.transpose_apply, uniform]
  rw [hprep, repeat_action]
  have he : (body U).matrix.val.mulVec = stepLinear n f := funext (body_action hU)
  rw [he]
  exact iterate_correct n f hK hKN i

/-- Correctness also applies to the fully emitted U3/CNOT list. -/
theorem native_correct {n : Nat} {U : UnitaryProgram (n+1)} {f : Register (n+1) → Bool}
    (hU : PhaseOracle U f) (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) (i : Nat) :
    (circuit U i).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      (-1 : ℂ)^i • rotationState (((2*i+1 : Nat) : ℝ) * angle ((2 : ℝ)^(n+1)) (goodCount f))
        (goodState f) (badState f) := by
  rw [UnitaryProgram.lower_correct]
  exact circuit_correct hU hK hKN i

end SQIR.Examples.Grover
