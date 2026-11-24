/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.CLArith.ModularAccumulate

/-! # Reduced dirty accumulators, nonunit constants and clean modular prefixes -/

namespace VQOTests.CLArith.ModularAccumulate
open SQIR SQIR.Shor SQIR.Shor.Arithmetic VQO.CLArith
set_option backward.isDefEq.respectTransparency false

-- Execute a small physical loop independently of its general arithmetic theorem.
set_option maxRecDepth 8192 in
example : read (ModularMultiplyLayout.canonical 2).outputWord
    ((modmult_half (ModularMultiplyLayout.canonical 2) 3 2).eval
      (Modular.halfState 2 2 2)) = 0 := by decide

/-- Multiplication by two modulo six needs no inverse when added to an accumulator. -/
example : (modmult_half (ModularMultiplyLayout.canonical 3) 6 2).eval
    (Modular.halfState 3 5 3) = Modular.halfState 3 5 1 := by
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using
    modmult_half_correct (M := 6) (C := 2) (a := 5) (y := 3)
      (ModularMultiplyLayout.canonical 3) (by decide) (by decide) (by decide) (by decide)
      (Modular.halfState 3 5 3) rfl

/-- An unreduced constant is supported, and the preexisting accumulator is included. -/
example : (modmult_half (ModularMultiplyLayout.canonical 3) 6 14).eval
    (Modular.halfState 3 5 3) = Modular.halfState 3 5 1 := by
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using
    modmult_half_correct (M := 6) (C := 14) (a := 5) (y := 3)
      (ModularMultiplyLayout.canonical 3) (by decide) (by decide) (by decide) (by decide)
      (Modular.halfState 3 5 3) rfl

/-- The same actual native list has the complete derived dirty-accumulator action. -/
example : (modmult_halfNative (ModularMultiplyLayout.canonical 3) 6 2).realize.matrix.val.mulVec
    (Pi.single (Modular.halfState 3 5 3) 1) = Pi.single (Modular.halfState 3 5 1) 1 :=
  modmult_halfNative_clean (by decide) (by decide) (by decide) (by decide)

/-- A one-bit prefix uses the low input bit and restores the prepared constant. -/
example : (modsummerPrefix (ModularMultiplyLayout.canonical 3) 6 2 1 (by decide)).eval
    (Modular.workingState 3 false false 5 6 3 0) =
      Modular.workingState 3 false false 5 6 5 0 := by
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id,
    show (2*(5%2^1)+3)%6 = 5 from by decide] using
    modsummerPrefix_correct (M := 6) (C := 2) (a := 5) (y := 3)
      (ModularMultiplyLayout.canonical 3) 1 (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (Modular.workingState 3 false false 5 6 3 0) rfl

/-- The full loaded-modulus view preserves its modulus and cleans all temporary bits. -/
example : (modsummerPrefix (ModularMultiplyLayout.canonical 3) 6 2 3 (by decide)).eval
    (Modular.workingState 3 false false 5 6 3 0) =
      Modular.workingState 3 false false 5 6 1 0 := by
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using
    modmult_half_loaded_correct (M := 6) (C := 2) (a := 5) (y := 3)
      (ModularMultiplyLayout.canonical 3) (by decide) (by decide) (by decide) (by decide)
      (Modular.workingState 3 false false 5 6 3 0) rfl

private def padded : ModularMultiplyLayout (Modular.total 3+1) 3 where
  wire := fun i => i.castAdd 1
  injective := Fin.castAdd_injective _ _

private def dirtyInput : Register (Modular.total 3+1) := fun q =>
  if h : q.val < Modular.total 3 then Modular.halfState 3 5 3 ⟨q.val, h⟩ else true

/-- Ambient dirty state outside the explicit footprint is preserved. -/
example : (modmult_half padded 6 2).eval dirtyInput (Fin.last (Modular.total 3)) = true := by
  rw [modmult_half_frame]
  · simp [dirtyInput]
  · intro h
    obtain ⟨i, hi⟩ := h
    have he := congrArg Fin.val hi
    have hb := i.isLt
    simp only [padded, Fin.val_castAdd, Fin.val_last] at he
    omega

/-- The accumulator's high padding bit is zero after a nonzero initial accumulation. -/
example : (modmult_half (ModularMultiplyLayout.canonical 3) 6 2).eval
    (Modular.halfState 3 5 3) (Modular.accumulatorWire 3 ⟨3, by decide⟩) = false := by
  exact modmult_half_scratch (M := 6) (C := 2) (a := 5) (y := 3)
    (ModularMultiplyLayout.canonical 3) (by decide) (by decide) (by decide) (by decide)
    (Modular.halfState 3 5 3) rfl _ (by decide) (by decide)

end VQOTests.CLArith.ModularAccumulate
