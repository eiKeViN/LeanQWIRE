/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Arithmetic.ModularMultiplyResources
public meta import SQIR.Shor.Arithmetic.ModularMultiply

/-! # Generated clean modular multipliers, inverse constants and physical word swaps -/

namespace SQIRTests.ShorModularMultiply
open SQIR SQIR.Shor SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

#guard inverseMod 2 15 == 8
#guard inverseMod 2 21 == 11
#guard inverseMod 7 15 == 13
#guard decide ((6*inverseMod 6 15)%15=1) == false
#guard (symbolicProgram 4 15 1).isEmpty
#guard decide ((swapData 4).eval (halfState 4 7 11)=halfState 4 11 7)

/-- The final native program has actual derived semantics at a nondyadic-order modulus. -/
example : (program 5 21 2).lower.matrix.val.mulVec
    (Pi.single (Orbit.cleanEncoding 5 (workspace 5) 17) 1)=
      Pi.single (Orbit.cleanEncoding 5 (workspace 5) 13) 1 := by
  rw [UnitaryProgram.lower_correct]
  have h := program_implements (n := 5) (N := 21) (C := 2)
    (by decide) (by decide) (by decide) (by decide) 17 (by decide)
  exact h

/-- Arbitrary unit constants are supported even when the natural constant is unreduced. -/
example : (program 3 5 7).lower.matrix.val.mulVec
    (Pi.single (Orbit.cleanEncoding 3 (workspace 3) 4) 1)=
      Pi.single (Orbit.cleanEncoding 3 (workspace 3) 3) 1 := by
  rw [UnitaryProgram.lower_correct]
  exact program_implements_coprime (n := 3) (N := 5) (C := 7)
    (by decide) (by decide) (by decide) 4 (by decide)

/-- Repeated prime factors do not invalidate clean multiplication by a unit. -/
example : (program 6 45 2).lower.matrix.val.mulVec
    (Pi.single (Orbit.cleanEncoding 6 (workspace 6) 44) 1)=
      Pi.single (Orbit.cleanEncoding 6 (workspace 6) 43) 1 := by
  rw [UnitaryProgram.lower_correct]
  exact program_implements (n := 6) (N := 45) (C := 2)
    (by decide) (by decide) (by decide) (by decide) 44 (by decide)

/-- The inverse-cleanup coprimality premise is mathematically necessary: two
different clean inputs cannot be sent to the same basis state by a unitary. -/
example (U : UnitaryProgram 3) :
    ¬Orbit.ImplementsCleanModularMultiply (n := 3) (w := 0) U 2 6 := by
  intro h
  have h0 := h 0 (by decide)
  have h3 := h 3 (by decide)
  have he : U.matrix.val.mulVec (Pi.single (Orbit.cleanEncoding 3 0 0) 1)=
      U.matrix.val.mulVec (Pi.single (Orbit.cleanEncoding 3 0 3) 1) := h0.trans h3.symm
  have hh := congrArg U.dagger.matrix.val.mulVec he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at hh
  have hi : U.dagger.matrix.val*U.matrix.val=1 := by
    change (U.seq U.dagger).matrix.val=1
    rw [UnitaryProgram.dagger_left_inverse]
    rfl
  rw [hi,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  have hne : Orbit.cleanEncoding 3 0 0 ≠ Orbit.cleanEncoding 3 0 3 := by
    intro heq
    have hv := congrArg Examples.QFT.value heq
    norm_num [Orbit.value_cleanEncoding] at hv
  have hb := congrFun hh (Orbit.cleanEncoding 3 0 0)
  simp [hne] at hb

#print axioms SQIR.Shor.Arithmetic.Modular.program_implements

end SQIRTests.ShorModularMultiply
