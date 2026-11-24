/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.RZArith.ModularMultiply

/-! # Signed comparison and Fourier modular arithmetic regressions -/

namespace Tests.VQO.RZArithModular
open VQO.OQASM VQO.RZArith

private def sizes : Fin 4 → Nat := fun i => if i.val < 2 then 3 else 1
private def x : Fin 4 := 0
private def y : Fin 4 := 1
private def flag : Pos sizes := ⟨2, ⟨0, by decide⟩⟩
private def spectator : Pos sizes := ⟨3, ⟨0, by decide⟩⟩
private def base : State 5 sizes := fun p =>
  .nor (p.1.val = 3) ((p.1.val + p.2.val + 1 : Nat) : Phase 5)

-- Equality is a signed boundary, and an initially true flag must remain true.
example :
    (rz_compare x flag 3 (by decide)).eval
      (putPhi (Function.update base flag (.nor true 7)) x 3) =
        putPhi (Function.update base flag (.nor true 7)) x 3 := by
  rw [rz_compare_signed _ x 3 flag 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [x, sizes]

-- A negative wrapped difference toggles a dirty flag and restores its Phi word.
example :
    (rz_compare x flag 3 (by decide)).eval
      (putPhi (Function.update base flag (.nor true 7)) x 2) =
        toggle (putPhi (Function.update base flag (.nor true 7)) x 2) flag true := by
  exact rz_compare_signed _ x 2 flag 3 (by decide) (by decide) (by decide) (by decide) (by decide)

-- At a+b=M the result is zero and the clean flag and all phases are restored.
example :
    (mod_adder x flag (fun i => (1 : Nat).testBit i) (fun i => (3 : Nat).testBit i)
      (by decide)).eval (putPhi base x 2) = putPhi base x 0 := by
  exact mod_adder_sem base x flag 1 2 3 (by decide) (by decide) (by decide) 3
    (by decide) (by decide) (by decide) (by decide)

-- The recurrence reads a big endian control word and preserves dirty spectators.
example :
    (rz_modmult_half y x flag 2 3 (by decide) (by decide)).eval
      (putNormalBE (putNormalBE base x 2) y 0) =
        putNormalBE (putNormalBE base x 2) y 1 := by
  have h := rz_modmult_half_sem (putNormalBE base x 2) y x flag 2 3 0
      (by decide) (by decide) (by decide) (by decide) (by decide) 3
      (by decide) (by decide) (by decide)
  rw [normalWordBE_putNormalBE] at h
  exact h

example : (putNormalBE (putNormalBE base x 0) y 1) spectator = base spectator := by
  simp [spectator, x, y]

-- The spare sign bit is essential: outside the signed window, the high bit can
-- disagree with unsigned comparison. This is an explicit excluded input.
example : (BitVec.ofNat 3 7 - BitVec.ofNat 3 1).getMsbD 0 = true ∧ ¬(7 < 1) := by
  decide

end Tests.VQO.RZArithModular
