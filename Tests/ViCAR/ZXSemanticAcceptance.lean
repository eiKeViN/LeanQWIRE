/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.Interpretation
public import ViCAR.Models.ZX.ProjectiveInterpretation
public import ViCAR.Models.ZX.Symmetric
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Independent semantic acceptance of the ZX matrix interpretations

A non-real coefficient distinguishes transpose from adjoint. An asymmetric
three-wire block exchange distinguishes the forward permutation from its inverse.
These expectations were selected separately from the implementation proofs.
-/

@[expose] public section

namespace Tests.ViCAR.ZXSemanticAcceptance

open _root_.ViCAR _root_.ViCAR.ZXModel CategoryTheory VyZX
open scoped Matrix

/-- Interpreting a phase graph preserves the sign of its imaginary amplitude. -/
theorem imaginary_phase_preserved : matrixMap (ZX.zSpider 1 1 (Real.pi / 2))
    (fun _ => true) (fun _ => true) = Complex.I := by
  simp [matrixMap_apply, ZX.denote_zSpider, zSpiderMatrix, constant, funext_iff, phase]

/-- Moving the leading one-wire block past a two-wire block puts it at the end. -/
theorem unequal_block_swap_forward : matrixMap (ZX.blockSwap 1 2)
    ![true, false, false] ![false, false, true] = 1 := by
  rw [matrixMap_apply, ZX.denote_blockSwap]
  norm_num [wireEquivalenceMatrix, wireRegister, funext_iff, Fin.forall_fin_succ]
  decide

/-- The inverse three-wire rotation is not the same block exchange. -/
theorem unequal_block_swap_rejects_inverse : matrixMap (ZX.blockSwap 1 2)
    ![true, false, false] ![false, true, false] = 0 := by
  rw [matrixMap_apply, ZX.denote_blockSwap]
  norm_num [wireEquivalenceMatrix, wireRegister, funext_iff, Fin.forall_fin_succ]
  decide

/-- Exact interpretation reflects equality without requiring nonzero matrices. -/
example : toMat.Faithful := inferInstance

/-- Projective interpretation likewise imposes no nonzero-denotation premise. -/
example : toProjectiveMat.Faithful := inferInstance

/-- Raw categories need no assumptions on wire widths. -/
example (mode : Mode) : CategoryLaws (data mode) := inferInstance

/-- Monoidal coherence is closed for both scalar policies. -/
example (mode : Mode) : MonoidalLaws (monoidal mode) := inferInstance

/-- Braiding coherence is closed for both scalar policies. -/
example (mode : Mode) : BraidedLaws (braided mode) := inferInstance

/-- Symmetry is closed for both scalar policies. -/
example (mode : Mode) : SymmetricLaws (braided mode) := inferInstance

end Tests.ViCAR.ZXSemanticAcceptance
