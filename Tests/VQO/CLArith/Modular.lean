/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.CLArith.Modular

/-! # Modular arithmetic through source-oriented physical views -/

namespace VQOTests.CLArith.Modular
open SQIR SQIR.Shor SQIR.Shor.Arithmetic VQO.CLArith
set_option backward.isDefEq.respectTransparency false

/-- Source multiplication transfers the product to the initially zero output. -/
example :
    (modmult (ModularMultiplyLayout.canonical 3) 5 2).eval (Modular.halfState 3 4 0) =
      Modular.halfState 3 0 3 := by
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using
    modmult_correct (ModularMultiplyLayout.canonical 3) (M := 5) (C := 2) (a := 4)
      (by decide) (by decide) (by decide) (by decide) (Modular.halfState 3 4 0) rfl

/-- The explicitly named in-place counterpart retains the original data word. -/
example :
    (modmultInPlace (ModularMultiplyLayout.canonical 3) 5 2).eval (Modular.halfState 3 4 0) =
      Modular.halfState 3 3 0 := by
  simpa only [ModularMultiplyLayout.canonical, Function.comp_id] using
    modmultInPlace_correct (ModularMultiplyLayout.canonical 3) (M := 5) (C := 2) (a := 4)
      (by decide) (by decide) (by decide) (by decide) (Modular.halfState 3 4 0) rfl

/-- Native synthesis has exactly the source transfer action, including all scratch. -/
example :
    (modmultNative (ModularMultiplyLayout.canonical 3) 5 2).realize.matrix.val.mulVec
        (Pi.single (Modular.halfState 3 4 0) 1) =
      Pi.single (Modular.halfState 3 0 3) 1 :=
  modmultNative_clean (by decide) (by decide) (by decide) (by decide)

/-- A larger surrounding register may contain an arbitrary dirty spectator. -/
private def padded (n : Nat) : ModularMultiplyLayout (Modular.total n + 1) n where
  wire := fun i => i.castAdd 1
  injective := Fin.castAdd_injective _ _

private def dirtyInput (n a : Nat) : Register (Modular.total n + 1) := fun q =>
  if h : q.val < Modular.total n then Modular.halfState n a 0 ⟨q.val, h⟩ else true

example :
    (modmult (padded 3) 5 2).eval (dirtyInput 3 4) (Fin.last (Modular.total 3)) = true := by
  rw [modmult_frame]
  · simp [dirtyInput]
  · intro h
    obtain ⟨i, hi⟩ := h
    have he := congrArg Fin.val hi
    have hb := i.isLt
    simp only [padded, Fin.val_castAdd, Fin.val_last] at he
    omega

private def addLayout : ModularAddLayout 15 4 where
  adder := {
    carry := ⟨0, by decide⟩
    addend := fun i => ⟨2+i.val, by have := i.isLt; omega⟩
    target := fun i => ⟨6+i.val, by have := i.isLt; omega⟩ }
  modulus := fun i => ⟨10+i.val, by have := i.isLt; omega⟩
  flag := ⟨1, by decide⟩

private def addInput : Register 15 := fun q =>
  if 2 ≤ q.val ∧ q.val < 6 then (2 : Nat).testBit (q.val-2)
  else if 6 ≤ q.val ∧ q.val < 10 then (4 : Nat).testBit (q.val-6)
  else if 10 ≤ q.val ∧ q.val < 14 then (5 : Nat).testBit (q.val-10)
  else decide (q.val = 14)

private theorem addLayout_valid : addLayout.Valid := by
  unfold ModularAddLayout.Valid
  decide

/-- A nontrivial reduction, `2+4 mod 5=1`, uses the actual clean modular adder. -/
example : read addLayout.adder.target ((modadder21 addLayout).eval addInput) = 1 := by
  have h := (modadder21_correct addLayout addLayout_valid addInput
    (by decide) (by decide) (by decide) (by decide) (by decide)).2
  exact h

/-- The dirty surrounding wire is restored by the modular adder's complete frame. -/
example : (modadder21 addLayout).eval addInput ⟨14, by decide⟩ = true := by
  have h := (modadder21_correct addLayout addLayout_valid addInput
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
      ⟨14, by decide⟩ (by decide)
  exact h

/-- The native bridge applies independently of clean-input arithmetic premises. -/
example (x : Register 15) :
    (modadder21Native addLayout addLayout_valid).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((modadder21 addLayout).eval x) 1 :=
  modadder21Native_basis _ _ _

end VQOTests.CLArith.Modular
