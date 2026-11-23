/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.OrbitStates
public import SQIR.Shor.QPEGeneral.Approximation
public import SQIR.Shor.OrderFinding.PhaseRecoveryProbability
public import ForMathlib.Analysis.InnerProductSpace.OrthonormalAmplitudes
public import ForMathlib.Data.Nat.TotientBounds

/-! # Actual orbit-shift order finding and checked classical recovery

Only the real target program's action on the valid computational orbit is required.
The spectral decomposition, coherent marginal, nearest-sample point mass, and actual
classical postprocessing success are proved from that clean-subspace implementation
contract. No success oracle or eigenstate decomposition is supplied by the caller.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor.OrderFinding
open scoped BigOperators Classical
open Examples
set_option backward.isDefEq.respectTransparency false

variable {r n : Nat} [NeZero r]

/-- Source input: zero estimators and the computational state at orbit exponent zero. -/
def initial (m : Nat) (orbit : ZMod r → Register n) : Register (m+n) → ℂ :=
  QPE.joint (Pi.single (fun _ => false) 1) (Pi.single (orbit 0) 1)

omit [NeZero r] in
theorem initial_normalized (m : Nat) (orbit : ZMod r → Register n) :
    (∑ a, Complex.normSq (initial m orbit a)) = 1 := by
  rw [← (Register.splitAdd m n).symm.sum_comp]
  simp only [initial, QPE.joint, Equiv.apply_symm_apply, Fintype.sum_prod_type,
    Complex.normSq_mul, Pi.single_apply]
  simp only [apply_ite, Complex.normSq_one, Complex.normSq_zero]
  simp

/-- The implementation shifts every valid orbit basis state once; outside behavior is free. -/
def ShiftsOrbit (U : UnitaryProgram n) (orbit : ZMod r → Register n) : Prop :=
  ∀ i, U.matrix.val.mulVec (Pi.single (orbit i) 1) = Pi.single (orbit (i+1)) 1

private theorem actual_eigenvector (U : UnitaryProgram n) (orbit : ZMod r → Register n)
    (hshift : ShiftsOrbit U orbit) (j : ZMod r) :
    U.matrix.val.mulVec (Orbit.state orbit j) =
      QFT.turn ((j.val : ℝ)/r) • Orbit.state orbit j := by
  simpa only [Orbit.eigenphase] using Orbit.eigenvector orbit U.matrix.val hshift j

/-- The actual QPE output retains the coherent orbit Fourier expansion. -/
theorem output_decomposition (m : Nat) (U : UnitaryProgram n)
    (orbit : ZMod r → Register n) (hshift : ShiftsOrbit U orbit) :
    (QPE.circuit m U).matrix.val.mulVec (initial m orbit) =
      ZMod.fourierScale r • ∑ j : ZMod r,
        QPE.joint ((QFT.inverse m).matrix.val.mulVec
          (QPE.phaseState m ((j.val : ℝ)/r))) (Orbit.state orbit j) := by
  have hi : initial m orbit = ZMod.fourierScale r • ∑ j : ZMod r,
      QPE.joint (Pi.single (fun _ => false) 1) (Orbit.state orbit j) := by
    ext a
    have h := congrFun (Orbit.initial_decomposition orbit) ((Register.splitAdd m n a).2)
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h
    simp only [initial, QPE.joint, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← h]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hi, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact QPE.variable_semantics (QPE.powers m U) (Orbit.state orbit j) ((j.val : ℝ)/r)
    (QPE.powers_eigenvector m U (Orbit.state orbit j) _ (actual_eigenvector U orbit hshift j))

omit [NeZero r] in
private theorem scale_normSq : Complex.normSq (ZMod.fourierScale r) = 1/(r : ℝ) := by
  simp only [ZMod.fourierScale, map_inv₀, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt (Nat.cast_nonneg r), one_div]

/-- Tracing the physical target cancels all interference between distinct eigenstates. -/
theorem outcome_probability (m : Nat) (U : UnitaryProgram n)
    (orbit : ZMod r → Register n) (hinj : Function.Injective orbit)
    (hshift : ShiftsOrbit U orbit) (z : Register m) :
    QPE.outcomeProbability ((QPE.circuit m U).matrix.val.mulVec (initial m orbit)) z =
      (1/(r : ℝ)) * ∑ j : ZMod r, Complex.normSq
        ((QFT.inverse m).matrix.val.mulVec (QPE.phaseState m ((j.val : ℝ)/r)) z) := by
  rw [output_decomposition m U orbit hshift]
  simp only [QPE.outcomeProbability, Pi.smul_apply, Finset.sum_apply, QPE.joint,
    Equiv.apply_symm_apply, smul_eq_mul]
  simp only [map_mul, ← Finset.mul_sum]
  rw [Complex.sum_normSq_linearCombination_of_orthonormal
    (Orbit.state orbit) (Orbit.orthonormal orbit hinj), scale_normSq]

/-- Estimator PMF obtained from the actual lowered circuit and physical Born measurement. -/
def estimatorSampler (m : Nat) (U : UnitaryProgram n) (orbit : ZMod r → Register n) :
    PMF (Register m) :=
  (circuitPMF (QPE.circuit m U) (initial m orbit) (initial_normalized m orbit)).map
    (fun a => ((Register.splitAdd m n) a).1)

/-- The sampler uses the proved bit-order equivalence before the executable postprocessor. -/
def gridSampler (m : Nat) (U : UnitaryProgram n) (orbit : ZMod r → Register n) :
    PMF (Fin (2^m)) := (estimatorSampler m U orbit).map (Register.toFinBE m)

omit [NeZero r] in
theorem estimatorSampler_point (m : Nat) (U : UnitaryProgram n)
    (orbit : ZMod r → Register n) (z : Register m) :
    ((estimatorSampler m U orbit) z).toReal =
      QPE.outcomeProbability ((QPE.circuit m U).matrix.val.mulVec (initial m orbit)) z := by
  unfold estimatorSampler circuitPMF
  rw [estimator_probability]
  simp only [UnitaryProgram.lower_correct]

private theorem map_equiv_point {A B : Type*} [Fintype A] [DecidableEq B]
    (p : PMF A) (e : A ≃ B) (b : B) : p.map e b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_fintype]
  have he (a : A) : b = e a ↔ a = e.symm b := by
    constructor
    · intro h; exact (e.symm_apply_eq.mpr h).symm
    · intro h; rw [h, Equiv.apply_symm_apply]
  simp_rw [he]
  simp

/-- Actual nearest-grid point mass, with no caller-supplied probability premise. -/
theorem gridSampler_nearest (m : Nat) (U : UnitaryProgram n)
    (orbit : ZMod r → Register n) (hinj : Function.Injective orbit)
    (hshift : ShiftsOrbit U orbit) (hrQ : r ≤ 2^m) (j : Fin r) :
    (1/(4*(r : ℝ))) ≤
      ((gridSampler m U orbit) (SamplingGrid.sample (Nat.pos_of_ne_zero (NeZero.ne r)) hrQ j)).toReal := by
  let hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hz : (Register.toFinBE m).symm (SamplingGrid.sample hr hrQ j) =
      Register.ofNatBE m (SamplingGrid.nearest (2^m) r j.val) := by
    apply (Register.toFinBE m).injective
    simp only [Equiv.apply_symm_apply, Register.toFinBE_ofNatBE]
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (SamplingGrid.nearest_lt hr hrQ j.isLt)).symm
  rw [gridSampler, map_equiv_point, hz, estimatorSampler_point,
    outcome_probability m U orbit hinj hshift]
  have hbound := inverse_phase_nearest_lowerBound m hr hrQ j
  have hterm : Complex.normSq ((QFT.inverse m).matrix.val.mulVec
      (QPE.phaseState m ((j.val : ℝ)/r))
      (Register.ofNatBE m (SamplingGrid.nearest (2^m) r j.val))) ≤
      ∑ i : ZMod r, Complex.normSq ((QFT.inverse m).matrix.val.mulVec
        (QPE.phaseState m ((i.val : ℝ)/r))
        (Register.ofNatBE m (SamplingGrid.nearest (2^m) r j.val))) := by
    have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (ZMod r))) =>
      Complex.normSq_nonneg ((QFT.inverse m).matrix.val.mulVec
        (QPE.phaseState m ((i.val : ℝ)/r))
        (Register.ofNatBE m (SamplingGrid.nearest (2^m) r j.val)))) (Finset.mem_univ (j.val : ZMod r))
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt] using h
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  calc
    _ = (1/(r : ℝ))*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound.trans hterm) (by positivity)

/-- The actual QPE Born sampler and the checked executable postprocessor jointly
succeed with at least the proved coprime-eigenphase fraction times 1/4. -/
theorem postprocess_success {a N m : Nat} [NeZero N]
    (horder : r = orderOf (a : ZMod N))
    (U : UnitaryProgram n) (orbit : ZMod r → Register n)
    (hinj : Function.Injective orbit) (hshift : ShiftsOrbit U orbit)
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N)
    (hsize : r^2 < 2^m) (heven : Even r)
    (hneg : a^(r/2) % N ≠ N-1) :
    (r.totient : ℝ)/(r : ℝ)*(1/4) ≤
      (((gridSampler m U orbit).map (fun y => postprocess a N m y.val)).toOuterMeasure
        {o | o.isSome}).toReal := by
  subst r
  apply postprocess_success_of_phase_mass hapos hN ha hsize heven hneg _ (1/4)
  intro j _
  have hrQ : orderOf (a : ZMod N) ≤ 2^m := by
    nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]
  convert gridSampler_nearest m U orbit hinj hshift hrQ j using 1; ring

/-- Computed widths and the elementary totient estimate supply a complete
per-good-base guarantee from the implementation's orbit-shift contract alone. -/
theorem postprocess_default_success {a N : Nat} [NeZero N]
    (horder : r = orderOf (a : ZMod N))
    (U : UnitaryProgram n) (orbit : ZMod r → Register n)
    (hinj : Function.Injective orbit) (hshift : ShiftsOrbit U orbit)
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even r) (hneg : a^(r/2) % N ≠ N-1) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      (((gridSampler (estimatorWidth N) U orbit).map
        (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  subst r
  apply postprocess_default_success_lowerBound hapos hN ha heven hneg _ (1/4) (by norm_num)
  intro j _
  have hrQ : orderOf (a : ZMod N) ≤ 2^(estimatorWidth N) := by
    have := order_sq_lt_estimator hN ha
    nlinarith [Nat.le_mul_self (orderOf (a : ZMod N))]
  convert gridSampler_nearest (estimatorWidth N) U orbit hinj hshift hrQ j using 1; ring

/-- The concrete modular-power orbit supplies the initial state and spectrum.
Coprimality constructs the nonzero-order instance internally. -/
def modularGridSampler (m : Nat) {a N : Nat} [NeZero N]
    (ha : a.Coprime N) (U : UnitaryProgram n) : PMF (Fin (2^m)) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  exact gridSampler m U (Orbit.modularOrbit n a N)

/-- Compiler-facing per-base consumer: natural modular multiplication on valid basis
states suffices for actual QPE sampling and actual checked factor extraction. -/
theorem modular_default_success {a N : Nat} [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N) (hwidth : N ≤ 2^n)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1)
    (U : UnitaryProgram n) (hU : Orbit.ImplementsModularMultiply U a N) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      (((modularGridSampler (estimatorWidth N) ha U).map
        (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  exact postprocess_default_success rfl U (Orbit.modularOrbit n a N)
    (Orbit.modularOrbit_injective ha hwidth) (Orbit.implementsModularMultiply_shift ha U hU)
    hapos hN ha heven hneg

/-- Source-style sampler with explicit data-first big-endian encoding and clean trailing workspace. -/
def cleanModularGridSampler (m : Nat) {n w a N : Nat} [NeZero N]
    (ha : a.Coprime N) (U : UnitaryProgram (n+w)) : PMF (Fin (2^m)) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  exact gridSampler m U (Orbit.cleanModularOrbit n w a N)

/-- The real target input is `|1⟩ data ⊗ |0 workspace⟩`, not the integer one
encoded across the combined target register. -/
theorem initial_clean_modular {m n w a N : Nat} (hN : 1 < N)
    [NeZero (orderOf (a : ZMod N))] :
    initial m (Orbit.cleanModularOrbit n w a N) =
      QPE.joint (Pi.single (fun _ => false) 1) (Pi.single (Orbit.cleanEncoding n w 1) 1) := by
  rw [initial, Orbit.cleanModularOrbit_zero hN]

/-- The source clean-workspace contract alone discharges the full quantum sampling
premise of the checked classical factor extractor. -/
theorem clean_modular_default_success {n w a N : Nat} [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N) (hwidth : N ≤ 2^n)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1)
    (U : UnitaryProgram (n+w))
    (hU : Orbit.ImplementsCleanModularMultiply (n := n) (w := w) U a N) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      (((cleanModularGridSampler (n := n) (w := w) (estimatorWidth N) ha U).map
        (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  exact postprocess_default_success rfl U (Orbit.cleanModularOrbit n w a N)
    (Orbit.cleanModularOrbit_injective ha hwidth)
    (Orbit.implementsCleanModularMultiply_shift ha U hU) hapos hN ha heven hneg

end SQIR.Shor.OrderFinding
