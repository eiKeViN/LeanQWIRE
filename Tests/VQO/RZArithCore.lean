/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.RZArith.ConstantStructural

/-! # Source constant arithmetic, wraparound and complete local phases -/

namespace VQOTests.RZArithCore
open VQO.OQASM VQO.RZArith

abbrev sizes : Fin 2 → Nat := fun _ => 3

def dirty : State 5 sizes := fun p =>
  .nor (p.1 = 1 && p.2.val = 1) ((3 * p.1.val + p.2.val + 1 : Nat) : Phase 5)

def input (a : Nat) : State 5 sizes := putNormalLE dirty 0 (BitVec.ofNat 3 a)

-- Both input order and constant order are little endian; 7+3 wraps to 2.
example : normalWordLE ((rz_adder_form 0 3 (fun i => (3 : Nat).testBit i)).eval
    (input 7)) 0 == 2 := by decide

-- An oversized constant is truncated, including the subtraction borrow case.
example : normalWordLE ((rz_sub_right 0 3 (fun i => (11 : Nat).testBit i)).eval
    (input 1)) 0 == 6 := by decide

-- The symbolic scalar phases survive QFT, arithmetic, inverse QFT and reversal.
example : ((rz_adder_form 0 3 (fun i => (3 : Nat).testBit i)).eval (input 7)
    ⟨0, 0⟩).phase = (1 : Phase 5) := by decide
example : ((rz_adder_form 0 3 (fun i => (3 : Nat).testBit i)).eval (input 7)
    ⟨0, 2⟩).phase = (3 : Phase 5) := by decide

-- A dirty spectator retains its full symbolic value.
example : (rz_sub_right 0 3 (fun i => (11 : Nat).testBit i)).eval (input 1)
    ⟨1, 1⟩ = dirty ⟨1, 1⟩ := by decide

-- Literal inverse order is checked separately from constructing a subtractor.
example : normalWordLE ((rz_adder_form 0 3 (fun i => (5 : Nat).testBit i)).inverse.eval
    (input 2)) 0 == 5 := by decide

-- The Fourier word is big endian, with the same modular arithmetic action.
example : (rz_adder 0 3 (fun i => (11 : Nat).testBit i)).eval
    (putPhi dirty 0 (7 : BitVec 3)) = putPhi dirty 0 2 := by
  rw [rz_adder_nat_sem _ _ _ _ (by decide)]
  rfl

-- The public theorem applies to every word, rather than sampled inputs.
example (w : BitVec 3) (M : Nat → Bool) :
    (rz_sub_right 0 3 M).eval (putNormalLE dirty 0 w) =
      putNormalLE dirty 0 (w - constantWord 3 M) :=
  rz_sub_right_sem dirty 0 w M (by decide)

example {r k : Nat} {widths : Fin r → Nat} (s : State k widths) (x : Fin r)
    (M : Nat → Bool) : (rz_adder x 0 M).eval s = s := rfl

-- Native correctness is instantiated without assuming an arithmetic specification.
example (w : BitVec 3) (M : Nat → Bool) (L : Layout sizes) :
    let env : ModeEnv 2 := fun _ => .nor
    let s := putNormalLE dirty 0 w
    let ht := rz_adder_form_well_typed env 0 3 M rfl (by decide)
    let wf := rz_adder_form_wellFormed (sizes := sizes) 0 3 M (by decide) (by decide)
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putNormalLE s 0 (w + constantWord 3 M)) := by
  apply rz_adder_form_compile_sound (fun _ => .nor) 0 M rfl (by decide) (by decide)
  · intro x b h; cases h
  · constructor
    · intro p
      rcases p with ⟨x, i⟩
      fin_cases x
      · simp [putNormalLE, Val.phase]
      · simp [putNormalLE, dirty, putNormalBE, State.updateRegister]
    · intro x b h; cases h
  · exact normalWordLE_put dirty 0 w

end VQOTests.RZArithCore
