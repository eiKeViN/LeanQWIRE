/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.Channels.MatrixMap
public import QuantumInfo.Channels.Bundled

/-! # Physical properties of basis preparation and measurement

Preparation, discarding and nonselective measurement are completely positive and trace preserving.
Classical control sums unnormalized measurement branches and therefore preserves total trace.
-/

@[expose] public section

namespace MatrixMap

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq B] in
/-- Preparation has a single rectangular Kraus operator. -/
theorem prepareBasis_eq_conj (b : A) :
    prepareBasis b = conj (Matrix.single b () 1 : Matrix A Unit ℂ) := by
  ext ρ i j
  simp [conj, Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, eq_comm]
  by_cases hi : b = i <;> by_cases hj : b = j <;> simp [hi, hj]

omit [Fintype B] [DecidableEq B] in
/-- Preparing a computational basis state is completely positive. -/
theorem prepareBasis_isCompletelyPositive (b : A) :
    (prepareBasis b).IsCompletelyPositive := by
  rw [prepareBasis_eq_conj]
  exact congruence_CP _

omit [Fintype B] [DecidableEq B] in
/-- Basis preparation preserves the input weight. -/
theorem prepareBasis_isTracePreserving (b : A) :
    (prepareBasis b).IsTracePreserving := by
  intro ρ
  simp [Matrix.trace]

omit [Fintype B] [DecidableEq B] in
/-- Discarding is the sum of its completely positive basis effects. -/
theorem traceToUnit_isCompletelyPositive :
    (traceToUnit : MatrixMap A Unit ℂ).IsCompletelyPositive := by
  rw [traceToUnit_eq_sum_select]
  exact IsCompletelyPositive.finset_sum fun _ => IsCompletelyPositive.submatrix _

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Discarding preserves trace. -/
theorem traceToUnit_isTracePreserving :
    (traceToUnit : MatrixMap A Unit ℂ).IsTracePreserving := by
  intro ρ
  simp [Matrix.trace]

omit [Fintype B] [DecidableEq B] in
/-- Keeping the classical outcome of a basis measurement is completely positive. -/
theorem measureBasis_isCompletelyPositive :
    (measureBasis : MatrixMap A A ℂ).IsCompletelyPositive := by
  unfold measureBasis
  exact IsCompletelyPositive.finset_sum fun b =>
    (IsCompletelyPositive.submatrix _).comp (prepareBasis_isCompletelyPositive b)

omit [Fintype B] [DecidableEq B] in
/-- A nonselective basis measurement preserves total weight. -/
theorem measureBasis_isTracePreserving :
    (measureBasis : MatrixMap A A ℂ).IsTracePreserving := by
  intro ρ
  simp only [measureBasis, LinearMap.sum_apply, Matrix.trace_sum, LinearMap.comp_apply]
  simp_rw [(prepareBasis_isTracePreserving _).apply_trace]
  simp [submatrix, Matrix.trace]

omit [DecidableEq A] [DecidableEq B] in
/-- Two trace-preserving continuations preserve total weight when fed disjoint measurement
branches. No conditional branch is normalized. -/
theorem controlled_isTracePreserving (zero one : MatrixMap A B ℂ)
    (hzero : zero.IsTracePreserving) (hone : one.IsTracePreserving) :
    IsTracePreserving ((zero.comp (submatrix ℂ (fun x => (false, x)))) +
      (one.comp (submatrix ℂ (fun x => (true, x))))) := by
  intro ρ
  rw [LinearMap.add_apply, Matrix.trace_add, LinearMap.comp_apply, LinearMap.comp_apply,
    hzero, hone]
  simp [submatrix, Matrix.trace, Fintype.sum_prod_type, add_comm]

omit [DecidableEq A] [DecidableEq B] in
/-- A positive map whose output has zero trace on every input is the zero map. -/
theorem IsPositive.eq_zero_of_trace_zero {M : MatrixMap A B ℂ} (hM : M.IsPositive)
    (htrace : ∀ ρ, (M ρ).trace = 0) : M = 0 := by
  let P : HPMap A B ℂ := ⟨M, hM.IsHermitianPreserving⟩
  let Z : HPMap A B ℂ := ⟨0, by intro _ _; simp [Matrix.IsHermitian]⟩
  have h : P = Z := by
    apply HPMap.funext_pos
    intro ρ hρ
    change M ρ = 0
    exact (hM (HermitianMat.zero_le_iff.mp hρ)).trace_zero (htrace _)
  exact congrArg HPMap.map h

omit [DecidableEq B] in
/-- A completely positive map with zero output trace is the zero map. -/
theorem IsCompletelyPositive.eq_zero_of_trace_zero {M : MatrixMap A B ℂ}
    (hM : M.IsCompletelyPositive) (htrace : ∀ ρ, (M ρ).trace = 0) : M = 0 :=
  hM.IsPositive.eq_zero_of_trace_zero htrace

end MatrixMap
