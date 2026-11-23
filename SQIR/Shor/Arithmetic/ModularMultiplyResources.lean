/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularMultiply
public import SQIR.Shor.Arithmetic.ModularSumResources

/-! # Polynomial bounds for the constructed native modular multiplier -/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular

/-- Two controlled-add summers and a linear physical word swap. -/
def multiplierBound (n : Nat) : Nat :=
  2*(2*width n+n*(138212*width n+975))+3*n

theorem nativeBound_modularMultiply_le (n N C : Nat) :
    (modularMultiply n N C).nativeBound ≤ multiplierBound n := by
  rw [nativeBound_modularMultiply]
  have h₁ := nativeBound_modularSummer_le n N C
  have h₂ := nativeBound_modularSummer_le n N (inverseMod C N)
  dsimp only [multiplierBound]
  omega

/-- The actual generated exact-angle instruction list has a quadratic bit-width bound. -/
theorem symbolicProgram_length_bound (n N C : Nat) :
    (symbolicProgram n N C).length ≤ multiplierBound n :=
  (symbolicProgram_length_le n N C).trans (nativeBound_modularMultiply_le n N C)

theorem program_length_bound (n N C : Nat) :
    (program n N C).lower.length ≤ multiplierBound n := by
  rw [←symbolicProgram_realize,SymbolicNative.Circuit.length_realize]
  exact symbolicProgram_length_bound n N C

/-- Constants refer to native one-qubit/CNOT instructions, not undecomposed arithmetic gates. -/
theorem multiplierBound_polynomial (n : Nat) :
    multiplierBound n = 276424*n^2+554805*n+8 := by
  dsimp only [multiplierBound,width]
  ring

end SQIR.Shor.Arithmetic.Modular
