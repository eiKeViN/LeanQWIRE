/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularSum
public import SQIR.Shor.Arithmetic.ModularAddResources

/-! # Polynomial resources of the actual controlled modular-sum loop

Constant preparation, unpreparation and all coherent controls are included in
the native compiler bound. The loop has n iterations on words of width n+2.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.WordOps

/-- A classical constant loader emits at most one X for each physical word bit. -/
theorem nativeBound_prepare_le {n : Nat} (qs : List (Fin n)) (k : Nat) :
    (prepare qs k).nativeBound ≤ qs.length := by
  induction qs generalizing k with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have h := ih (k/2)
    cases hk : k.testBit 0 <;>
      simp [prepare, hk, Reversible.Circuit.nativeBound] <;> omega

end SQIR.Shor.Arithmetic.WordOps

namespace SQIR.Shor.Arithmetic.Modular

/-- Includes both comparator cleanup and the coherently controlled subtraction. -/
@[simp] theorem nativeBound_modAdder (n : Nat) :
    (modAdder n).nativeBound = 9214*width n+65 := by
  simp only [modAdder, ModularAdd.nativeBound_circuit, length_addPairs, length_modulusPairs]
  omega

theorem nativeBound_prepareConstant_le (n K : Nat) :
    (prepareConstant n K).nativeBound ≤ width n := by
  simpa only [prepareConstant, constantWires, List.length_ofFn] using
    WordOps.nativeBound_prepare_le (constantWires n) K

theorem nativeBound_prepareModulus_le (n M : Nat) :
    (prepareModulus n M).nativeBound ≤ width n := by
  simpa only [prepareModulus, modulusWires, List.length_ofFn] using
    WordOps.nativeBound_prepare_le (modulusWires n) M

/-- One input bit requires only linear many actual native instructions. -/
theorem nativeBound_weightedStep_le (n M C : Nat) (i : Fin n) :
    (weightedStep n M C i).nativeBound ≤ 138212*width n+975 := by
  have hp := nativeBound_prepareConstant_le n ((C*2^i.val)%M)
  simp only [weightedStep, Reversible.Circuit.nativeBound,
    Reversible.Circuit.nativeBound_inverse, nativeBound_modAdder]
  omega

/-- Prefix length, rather than a truth-table size, controls the number of additions. -/
theorem nativeBound_summerPrefix_le (n M C k : Nat) (hk : k≤n) :
    (summerPrefix n M C k hk).nativeBound ≤ k*(138212*width n+975) := by
  induction k with
  | zero => simp only [summerPrefix, Reversible.Circuit.nativeBound, Nat.zero_mul, le_refl]
  | succ k ih =>
    change (summerPrefix n M C k (by omega)).nativeBound+
      (weightedStep n M C ⟨k,by omega⟩).nativeBound ≤ (k+1)*(138212*width n+975)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (ih (by omega))
      (nativeBound_weightedStep_le n M C ⟨k,by omega⟩)

/-- Quadratic-in-data-width bound for the actual clean multiplication half. -/
theorem nativeBound_modularSummer_le (n M C : Nat) :
    (modularSummer n M C).nativeBound ≤ 2*width n+n*(138212*width n+975) := by
  have hp := nativeBound_prepareModulus_le n M
  have hs := nativeBound_summerPrefix_le n M C n (Nat.le_refl _)
  simp only [modularSummer, Reversible.Circuit.nativeBound,
    Reversible.Circuit.nativeBound_inverse]
  omega

/-- The executable emitted list has the same polynomial bound. -/
theorem modularSummer_symbolic_length (n M C : Nat) :
    ((modularSummer n M C).compileSymbolic (valid_modularSummer n M C)).length ≤
      2*width n+n*(138212*width n+975) :=
  (Reversible.Circuit.compileSymbolic_length_le _ _).trans (nativeBound_modularSummer_le n M C)

theorem modularSummer_native_length (n M C : Nat) :
    ((modularSummer n M C).compile (valid_modularSummer n M C)).length ≤
      2*width n+n*(138212*width n+975) :=
  (Reversible.Circuit.compile_length_le _ _).trans (nativeBound_modularSummer_le n M C)

end SQIR.Shor.Arithmetic.Modular
