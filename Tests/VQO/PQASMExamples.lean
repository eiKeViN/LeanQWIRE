/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.PQASM.Examples
import VQO.PQASM.TypeCheck
import VQO.PQASM.Domain

/-! Literal source recipes, source typing failures and the independent local
execution boundary. Native matrix regressions are in `PQASMNative`. -/

namespace VQOTests.PQASMExamples
open VQO VQO.PQASM

private def sizes : Fin 2 → Nat := ![3,1]
private def env : ModeEnv 2 := ![.nor, .had 0]
private def elaborate (e : Raw.Expr) : Expr sizes :=
  (e.elaborate sizes).getD (.oqasm .skip)

example : Raw.many_CR 0 0 0 7 = .skip := rfl
example : Raw.many_CR 0 0 1 7 = .skip := rfl
example : Raw.many_CR 0 2 4 1 =
    .seq (.seq .skip (.cu (0,3) (.rz 3 (0,1)))) (.cu (0,4) (.rz 4 (0,1))) := by decide

/-- The source's positive cut skips the first H, rather than creating a prefix. -/
example : Raw.appx_QFT 0 1 2 2 =
    .seq (.seq (.oqasm .skip) (.h (0,1))) (.oqasm .skip) := by decide

/-- The half K-graph starts at the highest index, exactly as the source does. -/
example : Raw.half_k_graph 0 3 2 =
    .seq (.seq (.h (0,1)) (.oqasm (.rz 3 (0,1))))
      (.seq (.seq (.h (0,0)) (.oqasm (.rz 3 (0,0)))) (.oqasm .skip)) := rfl

example : (Raw.appx_QFT 0 0 4 3).elaborate sizes = none := by decide
example : (Raw.Expr.oqasm (Raw.many_CR 0 0 3 1)).elaborate sizes = none := by decide
example : (Raw.Expr.h (2,0)).elaborate sizes = none := by decide

/-- Full QFT first puts the register in Had mode; the literal embedded CU then
fails the old OQASM normal-register requirement, even with an un-H'd control. -/
example : ((elaborate (Raw.appx_QFT 0 0 2 2)).inferMode env).isNone = true := by decide
example : ((elaborate (Raw.appx_QFT 0 1 2 2)).inferMode env).isNone = true := by decide
example : ((elaborate (Raw.half_k_graph 0 3 2)).inferMode env).isNone = true := by decide
example : ((elaborate (Raw.half_k_graph 0 3 1)).inferMode env).isSome = true := by decide
example : ((elaborate (Raw.appx_QFT 0 3 3 3)).inferMode env).isSome = true := by decide

private def p0 : Pos sizes := ⟨0,⟨0,by decide⟩⟩
private def p1 : Pos sizes := ⟨0,⟨1,by decide⟩⟩
private def initial : State 7 sizes := fun p =>
  if p.1 = 1 then .phi 7 37 else .nor (p.2.val = 1) (p.2.val+1 : Nat)
private def hadEnv : ModeEnv 2 := ![.had 0, .had 0]

/-- A Had spectator admits its arbitrary relative phase in the literal source
invariant; it is not incorrectly asserted to be a one-bit Fourier suffix. -/
example : State.Invariant env initial := by
  constructor
  · rintro ⟨x,i⟩
    fin_cases x
    · simp [env, initial, Mode.isNorAt, OQASM.Val.isNor]
    · have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
      simp [env, initial, Mode.isNorAt, OQASM.Val.isNor, hi]
  · intro x b h
    fin_cases x <;> simp [env] at h

example : (hadEnv 0).isNorAt 1 = true := by decide
example : (Expr.oqasm (.cu p1 (.rz 3 p0))).inferMode hadEnv = none := by decide

/-- The Had rotation rules apply to standalone PQASM nodes; embedding a whole
OQASM sequence does not recursively grant those additional source rules. -/
example : ((Expr.seq (.oqasm (.rz 3 p0)) (.oqasm (.rrz 4 p0))).inferMode hadEnv).isSome = true := by decide
example : (Expr.oqasm (.seq (.rz 3 p0) (.rrz 4 p0))).inferMode hadEnv = none := by decide

/-- Source typing rejection does not prevent an independent local certificate. -/
example : Domain.check (elaborate (Raw.appx_QFT 0 0 3 3)) initial = true := by decide
example : Domain.check (elaborate (Raw.appx_QFT 0 1 3 3)) initial = true := by decide
example : Domain.check (elaborate (Raw.half_k_graph 0 3 3)) initial = true := by decide

private def prepared : State 7 sizes :=
  (Expr.seq (.h p0) (.oqasm (.rz 3 p0))).eval initial

/-- H's symbolic operation discards the fractional phase introduced by RZ. -/
example : Domain.check (.h p0) prepared = false := by decide
example : (Expr.h p0).inverse.eval ((Expr.h p0).eval prepared) p0 ≠ prepared p0 := by decide

example : Domain.check (Expr.seq (.h p0) (.h p0)) initial = true := by decide
example : (Expr.seq (.h p0) (.h p0)).eval initial = initial := by decide

/-- Inverting the descending source recipe yields an ascending accepted prefix. -/
example : ((elaborate (Raw.half_k_graph 0 3 3)).inverse.inferMode env).isSome = true := by decide

end VQOTests.PQASMExamples
