/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.GateDecompositions.FourControlled

/-! # Optimized 105-gate four-control X regression checks -/

@[expose] public section
namespace SQIRTests.FourControlledDecomposition
open SQIR SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

def bits (a b c d target spectator : Bool) : Register 6 :=
  fun q => if q = 5 then a else if q = 0 then b else if q = 3 then c
    else if q = 1 then d else if q = 4 then target else spectator

private theorem perm_bits (a b c d t s : Bool) :
    (c4xPerm (5 : Fin 6) 0 3 1 4 (by decide)).symm (bits a b c d t s) =
      bits a b c d (t ^^ (a && b && c && d)) s := by
  funext q
  fin_cases q <;> simp [c4xPerm,bits]

/-- All four controls activate the source word, with exact positive amplitude and spectator preservation. -/
theorem active_four_controls :
    (C4X (5 : Fin 6) 0 3 1 4 (by decide)).matrix.val
      (bits true true true true true true) (bits true true true true false true) = 1 := by
  rw [C4X_matrix,Matrix.unitaryPerm_apply,perm_bits]
  simp

/-- A false fourth control prevents the flip even when all other controls are true. -/
theorem inactive_fourth_control :
    (C4X (5 : Fin 6) 0 3 1 4 (by decide)).matrix.val
      (bits true true true false false false) (bits true true true false false false) = 1 := by
  rw [C4X_matrix,Matrix.unitaryPerm_apply,perm_bits]
  simp

/-- A coherent matrix entry correlating the spectator with the control branches survives unchanged. -/
theorem correlated_spectator_coherence :
    MatrixMap.conj (C4X (5 : Fin 6) 0 3 1 4 (by decide)).matrix.val
      (Matrix.single (bits true true true true false true)
        (bits true true true false false false) Complex.I)
      (bits true true true true true true) (bits true true true false false false) = Complex.I := by
  rw [C4X_channel_apply]
  simp only [perm_bits]
  simp

end SQIRTests.FourControlledDecomposition
