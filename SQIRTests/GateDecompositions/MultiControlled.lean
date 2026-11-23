/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.MultiControlled

/-! # Optimized higher-control permutations and relative-phase regressions -/

@[expose] public section
namespace SQIRTests.MultiControlled
open SQIR SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

def bits (a b c d spectator : Bool) : Register 5 :=
  fun q => if q = 3 then a else if q = 0 then b else if q = 4 then c
    else if q = 2 then d else spectator

private theorem perm_bits (a b c d s : Bool) :
    (c3xPerm (3 : Fin 5) 0 4 2 (by decide)).symm (bits a b c d s) =
      bits a b c (d ^^ (a && b && c)) s := by
  funext q
  fin_cases q <;> simp [c3xPerm,bits]

/-- Source C3X's optimized native word has exactly positive amplitude, with an untouched spectator. -/
theorem C3X_positive_amplitude :
    (C3X (3 : Fin 5) 0 4 2 (by decide)).matrix.val
      (bits true true true true true) (bits true true true false true) = 1 := by
  rw [C3X_matrix,Matrix.unitaryPerm_apply,perm_bits]
  simp

/-- RC3X has the same target flip but its source convention has a negative amplitude here. -/
theorem RC3X_negative_amplitude :
    (RC3X (3 : Fin 5) 0 4 2 (by decide)).matrix.val
      (bits true true true true true) (bits true true true false true) = -1 := by
  rw [RC3X_entry,perm_bits]
  simp [rc3xRowPhase,bits]


/-- The imaginary phase on an unflipped branch is retained by the native implementation. -/
theorem RC3X_imaginary_amplitude :
    (RC3X (3 : Fin 5) 0 4 2 (by decide)).matrix.val
      (bits true true false false true) (bits true true false false true) = Complex.I := by
  rw [RC3X_entry,perm_bits]
  simp [rc3xRowPhase,bits]

theorem RC3X_negative_imaginary_amplitude :
    (RC3X (3 : Fin 5) 0 4 2 (by decide)).matrix.val
      (bits true true false true false) (bits true true false true false) = -Complex.I := by
  rw [RC3X_entry,perm_bits]
  simp [rc3xRowPhase,bits]


/-- A truth-table-only port would miss the distinction between the optimized two families. -/
theorem relative_phase_is_observable :
    (RC3X (3 : Fin 5) 0 4 2 (by decide)).matrix ≠
      (C3X (3 : Fin 5) 0 4 2 (by decide)).matrix := by
  intro h
  have he := congrArg (fun U : Matrix.unitaryGroup (Register 5) ℂ =>
    U.val (bits true true true true true) (bits true true true false true)) h
  rw [RC3X_negative_amplitude,C3X_positive_amplitude] at he
  norm_num at he

/-- Opposite relative phases change an imaginary coherence while both spectator labels survive. -/
theorem correlated_spectator_coherence :
    MatrixMap.conj (RC3X (3 : Fin 5) 0 4 2 (by decide)).matrix.val
      (Matrix.single (bits true true true false true) (bits false true false false false) Complex.I)
      (bits true true true true true) (bits false true false false false) = -Complex.I := by
  rw [RC3X_channel_apply]
  simp only [perm_bits]
  simp [rc3xRowPhase,bits]

end SQIRTests.MultiControlled
