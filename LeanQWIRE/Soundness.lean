/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Ancilla
public import ForPhyslib.QuantumInfo.Channels.Soundness
public import QuantumInfo.Channels.Bundled
public import Mathlib.Logic.Equiv.Bool

/-! # Physical soundness of typed circuits

Both interpretations are completely positive. The safe interpretation preserves trace on every
input matrix, and consequently defines a quantum channel on arbitrary mixed input states.
-/

@[expose] public section

namespace LeanQWIRE

open scoped ComplexOrder

/-- Every primitive gate is completely positive in both assertion interpretations. -/
theorem Gate.denote_isCompletelyPositive {a b : Wire} (g : Gate a b) (mode : Mode) :
    (g.denote mode).IsCompletelyPositive := by
  cases g with
  | unitary _ U => exact MatrixMap.congruence_CP U.val
  | permute _ e => exact MatrixMap.IsCompletelyPositive.submatrix _
  | bitControl _ U => exact MatrixMap.congruence_CP (Qubit.booleanControllize U).val
  | controlledUnitary u => exact MatrixMap.congruence_CP u.matrix.val
  | init value => exact MatrixMap.prepareBasis_isCompletelyPositive value
  | new value => exact MatrixMap.prepareBasis_isCompletelyPositive value
  | notBit => exact MatrixMap.IsCompletelyPositive.submatrix _
  | measure => exact MatrixMap.measureBasis_isCompletelyPositive
  | discard => exact MatrixMap.traceToUnit_isCompletelyPositive
  | assert value =>
    cases mode with
    | safe => exact MatrixMap.traceToUnit_isCompletelyPositive
    | asserted => exact MatrixMap.IsCompletelyPositive.submatrix _

/-- Safe primitive gates preserve the trace of arbitrary input matrices. -/
theorem Gate.denote_safe_isTracePreserving {a b : Wire} (g : Gate a b) :
    (g.denote .safe).IsTracePreserving := by
  cases g with
  | unitary _ U =>
    intro ρ
    change Matrix.trace (U.val * ρ * U.val.conjTranspose) = ρ.trace
    rw [Matrix.trace_mul_cycle]
    have hU : U.val.conjTranspose * U.val = 1 := U.2.1
    rw [hU, Matrix.one_mul]
  | permute _ e => exact MatrixMap.IsTracePreserving.submatrix e.symm
  | bitControl _ U =>
    intro ρ
    change Matrix.trace ((Qubit.booleanControllize U).val * ρ *
      (Qubit.booleanControllize U).val.conjTranspose) = ρ.trace
    rw [Matrix.trace_mul_cycle]
    have hU : (Qubit.booleanControllize U).val.conjTranspose *
        (Qubit.booleanControllize U).val = 1 := (Qubit.booleanControllize U).2.1
    rw [hU, Matrix.one_mul]
  | controlledUnitary u =>
    intro ρ
    change Matrix.trace (u.matrix.val * ρ * u.matrix.val.conjTranspose) = ρ.trace
    rw [Matrix.trace_mul_cycle]
    have hU : u.matrix.val.conjTranspose * u.matrix.val = 1 := u.matrix.2.1
    rw [hU, Matrix.one_mul]
  | init value => exact MatrixMap.prepareBasis_isTracePreserving value
  | new value => exact MatrixMap.prepareBasis_isTracePreserving value
  | notBit => exact MatrixMap.IsTracePreserving.submatrix Equiv.boolNot
  | measure => exact MatrixMap.measureBasis_isTracePreserving
  | discard => exact MatrixMap.traceToUnit_isTracePreserving
  | assert value => exact MatrixMap.traceToUnit_isTracePreserving

/-- Sequential, parallel and dynamically controlled circuits are completely positive. -/
theorem Circuit.denote_isCompletelyPositive {a b : Wire} (c : Circuit a b) (mode : Mode) :
    (c.denote mode).IsCompletelyPositive := by
  induction c with
  | id w => exact MatrixMap.IsCompletelyPositive.id
  | relabel e => exact MatrixMap.IsCompletelyPositive.submatrix _
  | gate g => exact g.denote_isCompletelyPositive mode
  | seq c d ihc ihd => exact ihc.comp ihd
  | par c d ihc ihd => exact ihc.kron ihd
  | lift c d ihc ihd =>
    exact ((MatrixMap.IsCompletelyPositive.submatrix _).comp ihc).add
      ((MatrixMap.IsCompletelyPositive.submatrix _).comp ihd)

/-- The safe circuit semantics preserves total probability, including across dynamic branches. -/
theorem Circuit.denote_safe_isTracePreserving {a b : Wire} (c : Circuit a b) :
    (c.denote .safe).IsTracePreserving := by
  induction c with
  | id w => exact MatrixMap.IsTracePreserving.id
  | relabel e => exact MatrixMap.IsTracePreserving.submatrix e.basis.symm
  | gate g => exact g.denote_safe_isTracePreserving
  | seq c d ihc ihd => exact ihc.comp ihd
  | par c d ihc ihd => exact ihc.kron ihd
  | lift c d ihc ihd => exact MatrixMap.controlled_isTracePreserving _ _ ihc ihd

/-- Safe denotation bundled as a Physlib quantum channel. -/
noncomputable def Circuit.safeChannel {a b : Wire} (c : Circuit a b) :
    CPTPMap a.Basis b.Basis where
  toLinearMap := c.denote .safe
  cp := c.denote_isCompletelyPositive .safe
  TP := c.denote_safe_isTracePreserving

/-- Bundling the safe semantics does not change its action on a mixed-state matrix. -/
@[simp]
theorem Circuit.safeChannel_apply_matrix {a b : Wire} (c : Circuit a b)
    (ρ : MState a.Basis) : (c.safeChannel ρ).m = c.denote .safe ρ.m := rfl

/-- A valid ancilla assertion restores trace preservation to the asserted interpretation. -/
theorem Circuit.ValidAncilla.isTracePreserving {a b : Wire} {c : Circuit a b}
    (h : c.ValidAncilla) : (c.denote .asserted).IsTracePreserving := by
  rw [← h]
  exact c.denote_safe_isTracePreserving

/-- Discarding an asserted ancilla includes the unsuccessful outcome as a positive branch. -/
theorem Gate.denote_residual_isCompletelyPositive {a b : Wire} (g : Gate a b) :
    (g.denote .safe - g.denote .asserted).IsCompletelyPositive := by
  cases g with
  | assert value =>
    have h : MatrixMap.traceToUnit -
        MatrixMap.submatrix ℂ (fun _ : Unit => value) =
        MatrixMap.submatrix ℂ (fun _ : Unit => !value) := by
      ext ρ i j
      change ρ.trace - ρ value value = ρ (!value) (!value)
      cases value <;> simp [Matrix.trace]
    simp only [Gate.denote]
    rw [h]
    exact MatrixMap.IsCompletelyPositive.submatrix _
  | _ => simpa only [Gate.denote, sub_self] using
      (MatrixMap.IsCompletelyPositive.zero _ _ :
        (0 : MatrixMap _ _ ℂ).IsCompletelyPositive)

/-- The safe output is the asserted output plus a completely positive failure map.
This holds even when a failed assertion occurs before later operations or dynamic lifting. -/
theorem Circuit.denote_residual_isCompletelyPositive {a b : Wire} (c : Circuit a b) :
    (c.denote .safe - c.denote .asserted).IsCompletelyPositive := by
  induction c with
  | id w => simpa only [denote, sub_self] using
      (MatrixMap.IsCompletelyPositive.zero _ _ :
        (0 : MatrixMap w.Basis w.Basis ℂ).IsCompletelyPositive)
  | relabel e => simpa only [denote, sub_self] using
      (MatrixMap.IsCompletelyPositive.zero _ _ :
        (0 : MatrixMap _ _ ℂ).IsCompletelyPositive)
  | gate g => exact g.denote_residual_isCompletelyPositive
  | seq c d ihc ihd =>
    have h : (c.seq d).denote .safe - (c.seq d).denote .asserted =
        (d.denote .safe - d.denote .asserted).comp (c.denote .safe) +
        (d.denote .asserted).comp (c.denote .safe - c.denote .asserted) := by
      simp only [denote, LinearMap.sub_comp, LinearMap.comp_sub]
      abel
    rw [h]
    exact ((c.denote_isCompletelyPositive .safe).comp ihd).add
      (ihc.comp (d.denote_isCompletelyPositive .asserted))
  | par c d ihc ihd =>
    have h : (c.par d).denote .safe - (c.par d).denote .asserted =
        (c.denote .safe - c.denote .asserted).kron (d.denote .safe) +
        (c.denote .asserted).kron (d.denote .safe - d.denote .asserted) := by
      apply sub_eq_iff_eq_add.mpr
      simp only [denote]
      rw [add_assoc, ← MatrixMap.kron_add, sub_add_cancel,
        ← MatrixMap.add_kron, sub_add_cancel]
    rw [h]
    exact (ihc.kron (d.denote_isCompletelyPositive .safe)).add
      ((c.denote_isCompletelyPositive .asserted).kron ihd)
  | lift c d ihc ihd =>
    have h : (c.lift d).denote .safe - (c.lift d).denote .asserted =
        (c.denote .safe - c.denote .asserted).comp
          (MatrixMap.submatrix ℂ (fun x => (false, x))) +
        (d.denote .safe - d.denote .asserted).comp
          (MatrixMap.submatrix ℂ (fun x => (true, x))) := by
      simp only [denote, LinearMap.sub_comp]
      abel
    rw [h]
    exact ((MatrixMap.IsCompletelyPositive.submatrix _).comp ihc).add
      ((MatrixMap.IsCompletelyPositive.submatrix _).comp ihd)

/-- A circuit's ancilla assertions are valid exactly when postselection loses no trace.
The converse uses positivity of the discarded failure map, rather than assuming that equal
traces alone imply equal arbitrary linear maps. -/
theorem Circuit.validAncilla_iff_isTracePreserving {a b : Wire} (c : Circuit a b) :
    c.ValidAncilla ↔ (c.denote .asserted).IsTracePreserving := by
  constructor
  · exact ValidAncilla.isTracePreserving
  · intro h
    have hz : c.denote .safe - c.denote .asserted = 0 :=
      c.denote_residual_isCompletelyPositive.eq_zero_of_trace_zero fun ρ => by
        rw [LinearMap.sub_apply, Matrix.trace_sub, c.denote_safe_isTracePreserving ρ,
          h ρ, sub_self]
    exact sub_eq_zero.mp hz

/-- Postselection never increases the weight of a positive input matrix. -/
theorem Circuit.denote_asserted_trace_le {a b : Wire} (c : Circuit a b)
    {ρ : Matrix a.Basis a.Basis ℂ} (hρ : ρ.PosSemidef) :
    (c.denote .asserted ρ).trace ≤ ρ.trace := by
  have h := (c.denote_residual_isCompletelyPositive.IsPositive hρ).trace_nonneg
  rw [LinearMap.sub_apply, Matrix.trace_sub, c.denote_safe_isTracePreserving ρ] at h
  exact sub_nonneg.mp h

/-- The probability that all ancilla assertions succeed on a normalized mixed state. -/
noncomputable def Circuit.successProbability {a b : Wire} (c : Circuit a b)
    (ρ : MState a.Basis) : ℝ := (c.denote .asserted ρ.m).trace.re

/-- The unnormalized asserted semantics has a success probability between zero and one. -/
theorem Circuit.successProbability_bounds {a b : Wire} (c : Circuit a b)
    (ρ : MState a.Basis) : 0 ≤ c.successProbability ρ ∧ c.successProbability ρ ≤ 1 := by
  constructor
  · exact (Complex.nonneg_iff.mp
      ((c.denote_isCompletelyPositive .asserted).IsPositive ρ.psd).trace_nonneg).1
  · have h := (Complex.le_def.mp (c.denote_asserted_trace_le ρ.psd)).1
    simpa only [successProbability, ρ.tr', Complex.one_re] using h

/-- The full linear-map ancilla contract is equivalent to certain success on every mixed state. -/
theorem Circuit.validAncilla_iff_successProbability_one {a b : Wire} (c : Circuit a b) :
    c.ValidAncilla ↔ ∀ ρ : MState a.Basis, c.successProbability ρ = 1 := by
  constructor
  · intro h ρ
    simp only [successProbability, h.isTracePreserving ρ.m, ρ.tr', Complex.one_re]
  · intro h
    let S : HPMap a.Basis b.Basis ℂ :=
      ⟨c.denote .safe, (c.denote_isCompletelyPositive .safe).IsPositive.IsHermitianPreserving⟩
    let A : HPMap a.Basis b.Basis ℂ :=
      ⟨c.denote .asserted,
        (c.denote_isCompletelyPositive .asserted).IsPositive.IsHermitianPreserving⟩
    change S.map = A.map
    apply congrArg HPMap.map
    apply HPMap.funext_mstate
    intro ρ
    have hres := c.denote_residual_isCompletelyPositive.IsPositive ρ.psd
    have hRe : ((c.denote .safe - c.denote .asserted) ρ.m).trace.re = 0 := by
      rw [LinearMap.sub_apply, Matrix.trace_sub, c.denote_safe_isTracePreserving ρ.m,
        ρ.tr', Complex.sub_re, Complex.one_re]
      exact sub_eq_zero.mpr (h ρ).symm
    have hIm := (Complex.nonneg_iff.mp hres.trace_nonneg).2.symm
    have hz := hres.trace_zero (Complex.ext hRe hIm)
    exact sub_eq_zero.mp hz

end LeanQWIRE
