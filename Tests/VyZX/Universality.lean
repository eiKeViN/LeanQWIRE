/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.Universality

/-! # Unconditional synthesis of finite complex matrices by both actual graph constructions -/
@[expose] public section
namespace VyZXTests
open VyZX SQIR

theorem every_rectangular_complex_matrix {n m : Nat} (A : Operator n m) :
    ∃ d : ZX n m, d.denote = A := ZX.universality A

theorem both_matrix_constructions_agree {n m : Nat} (A : Operator n m) :
    ZX.Exact (ZX.ofMatrix A) (ZX.ofMatrixDirect A) := ZX.matrix_constructions_exact A

theorem direct_matrix_synthesis_all_entries {n m : Nat} (A : Operator n m)
    (y : Register m) (x : Register n) : (ZX.ofMatrixDirect A).denote y x = A y x :=
  congrArg (fun M : Operator n m => M y x) (ZX.denote_ofMatrixDirect A)

theorem arbitrary_vacuum_complex_amplitude (c : ℂ) (y x : Register 0) :
    (ZX.ofMatrix (fun _ _ : Register 0 => c)).denote y x = c :=
  congrArg (fun M : Operator 0 0 => M y x) (ZX.denote_ofMatrix _)

theorem zero_matrix_has_no_nonzero_premise (n m : Nat) :
    (ZX.ofMatrixDirect (0 : Operator n m)).denote = 0 := ZX.denote_ofMatrixDirect _

theorem arbitrary_unnormalized_vector {n : Nat} (v : Register n → ℂ)
    (y : Register n) (x : Register 0) : (ZX.stateOfVector v).denote y x = v y :=
  ZX.denote_stateOfVector v y x

theorem synthesis_respects_bilinear_transpose {n m : Nat} (A : Operator n m) :
    ZX.Exact (ZX.ofMatrix A).transpose (ZX.ofMatrix A.transpose) := by
  simp only [ZX.Exact, ZX.denote_transpose, ZX.denote_ofMatrix]

theorem synthesis_respects_conjugate_transpose {n m : Nat} (A : Operator n m) :
    ZX.Exact (ZX.ofMatrix A).adjoint (ZX.ofMatrix A.conjTranspose) := by
  simp only [ZX.Exact, ZX.denote_adjoint, ZX.denote_ofMatrix]

end VyZXTests
