/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Proportional

/-! # Commuting transformations of source ZX syntax

These are syntactic equalities, stronger than semantic or proportional equality.
-/

@[expose] public section
namespace VyZX.ZX

theorem transpose_colorSwap {n m} (d : ZX n m) :
    d.colorSwap.transpose = d.transpose.colorSwap := by
  induction d <;> simp_all [colorSwap, transpose]

theorem conjugate_colorSwap {n m} (d : ZX n m) :
    d.colorSwap.conjugate = d.conjugate.colorSwap := by
  induction d <;> simp_all [colorSwap, conjugate]

theorem adjoint_colorSwap {n m} (d : ZX n m) :
    d.colorSwap.adjoint = d.adjoint.colorSwap := by
  simp only [adjoint, conjugate_colorSwap, transpose_colorSwap]

theorem transpose_adjoint {n m} (d : ZX n m) :
    d.adjoint.transpose = d.transpose.adjoint := by
  simp only [adjoint, transpose_conjugate, transpose_transpose]

/-- Applying a boundary Hadamard transformation loses no information. -/
theorem exact_colorSwap_iff {n m} (a b : ZX n m) :
    Exact a.colorSwap b.colorSwap ↔ Exact a b := by
  constructor
  · intro h
    simpa only [colorSwap_colorSwap] using h.colorSwap
  · exact Exact.colorSwap

theorem proportional_colorSwap_iff {n m} (a b : ZX n m) :
    Proportional a.colorSwap b.colorSwap ↔ Proportional a b := by
  constructor
  · intro h
    simpa only [colorSwap_colorSwap] using h.colorSwap
  · exact Proportional.colorSwap

theorem proportionalBy_colorSwap_iff {n m} (c : ℂ) (a b : ZX n m) :
    ProportionalBy c a.colorSwap b.colorSwap ↔ ProportionalBy c a b := by
  constructor
  · intro h
    simpa only [colorSwap_colorSwap] using h.colorSwap
  · exact ProportionalBy.colorSwap

end VyZX.ZX
