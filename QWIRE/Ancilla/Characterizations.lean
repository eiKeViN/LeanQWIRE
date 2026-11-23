/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Ancilla.Basic
public import QWIRE.Denotation.Soundness

/-! # Ancilla validity, trace preservation and certain success
-/

@[expose] public section
namespace QWIRE

open scoped ComplexOrder

/-- A valid ancilla assertion restores trace preservation to the asserted interpretation. -/
theorem Circuit.ValidAncilla.isTracePreserving {a b : Wire} {c : Circuit a b}
    (h : c.ValidAncilla) : (c.denote .asserted).IsTracePreserving := by
  rw [← h]
  exact c.denote_safe_isTracePreserving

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

end QWIRE
