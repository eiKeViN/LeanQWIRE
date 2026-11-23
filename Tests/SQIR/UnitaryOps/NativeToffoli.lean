/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeToffoli

/-! # Native Toffoli gate-list, spectator and coherence regressions -/

@[expose] public section
namespace SQIRTests.NativeToffoli
open SQIR

def circuit : Circuit 4 := nativeToffoli 3 0 2 (by decide) (by decide) (by decide)

/-- The source sequence is tested as actual native gate syntax. -/
theorem exact_native_gates : circuit.map Gate.erase =
    [.h 2, .cx 0 2, .phase (-(1/4)) 2, .cx 3 2, .phase (1/4) 2,
     .cx 0 2, .phase (-(1/4)) 2, .cx 3 2, .cx 3 0, .phase (-(1/4)) 0,
     .cx 3 0, .phase (1/4) 3, .phase (1/4) 0, .phase (1/4) 2, .h 2] := by rfl

def bits (a b c d : Bool) : Register 4 :=
  fun q => if q = 0 then a else if q = 1 then b else if q = 2 then c else d

private theorem toffoli_bits (a b c d : Bool) :
    Register.toffoli (3 : Fin 4) 0 2 (by decide) (by decide) (by decide) (bits a b c d) =
      bits a b (c ^^ (d && a)) d := by
  funext q
  fin_cases q <;> simp [Register.toffoli, bits]

/-- Nonadjacent, reordered controls flip the target and preserve the spectator. -/
theorem exact_basis_amplitude : circuit.matrix.val
    (bits true true true true) (bits true true false true) = 1 := by
  rw [show circuit = nativeToffoli 3 0 2 (by decide) (by decide) (by decide) by rfl,
    nativeToffoli_matrix]
  have hi : (Register.toffoli (3 : Fin 4) 0 2 (by decide) (by decide) (by decide)).symm
      (bits true true true true) = bits true true false true := by
    apply (Equiv.symm_apply_eq _).2
    simpa using (toffoli_bits true true false true).symm
  simp [Matrix.unitaryPerm_apply, hi]

/-- Coherence between a flipped branch and an unflipped branch survives the native network. -/
theorem preserves_off_diagonal : circuit.channel
    (Matrix.single (bits true true false true) (bits false true false true) Complex.I)
    (bits true true true true) (bits false true false true) = Complex.I := by
  rw [show circuit = nativeToffoli 3 0 2 (by decide) (by decide) (by decide) by rfl,
    nativeToffoli_channel_apply]
  have hx : (Register.toffoli (3 : Fin 4) 0 2 (by decide) (by decide) (by decide)).symm
      (bits true true true true) = bits true true false true := by
    apply (Equiv.symm_apply_eq _).2
    simpa using (toffoli_bits true true false true).symm
  have hy : (Register.toffoli (3 : Fin 4) 0 2 (by decide) (by decide) (by decide)).symm
      (bits false true false true) = bits false true false true := by
    apply (Equiv.symm_apply_eq _).2
    simpa using (toffoli_bits false true false true).symm
  simp [hx, hy]

end SQIRTests.NativeToffoli
