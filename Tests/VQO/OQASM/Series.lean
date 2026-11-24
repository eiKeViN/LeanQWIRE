/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQASM.Series

/-! # Rotation series on mixed symbolic values and permuted physical layouts -/

namespace VQOTests.OQASM.Series
open SQIR SQIR.Shor VQO.OQASM
set_option backward.isDefEq.respectTransparency false

/-- The emitted forward and inverse lists cancel on every source state,
including states mixing phase-basis and computational-basis coordinates. -/
example {k r : Nat} {sizes : Fin r → Nat} (L : Layout sizes) (x : Fin r) (q : Nat)
    (h : q+1 ≤ sizes x) (s : State k sizes) (hq : q+1 ≤ k) :
    ((Compiler.series L x q h false ++ Compiler.series L x q h true).realize.matrix).val.mulVec
        (State.denote L s) = State.denote L s := by
  rw [SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    compile_sr_correct L x q h s hq,
    compile_srr_correct L x q h ((Expr.sr q x).eval s) hq, Expr.eval_srr_sr]

private def sizes : Fin 2 → Nat := fun _ => 3
private def reg : Fin 2 := ⟨0, by decide⟩
private def other : Fin 2 := ⟨1, by decide⟩

/-- Reversing the selected physical placement exercises reversed source order. -/
private def placement : Layout sizes := (Layout.canonical sizes).rev reg

private def mixed : State 3 sizes := fun p =>
  if p.1 = reg then
    if p.2.val = 0 then .phi 1 3
    else if p.2.val = 1 then .nor true 5
    else .nor false 2
  else .phi 4 6

/-- At `q+1=k=3`, the first rotation changes only the relative phase of `phi`. -/
example : (Expr.sr 2 reg).eval mixed ⟨reg, ⟨0, by decide⟩⟩ = .phi 1 4 := by decide

/-- A computational one instead retains its bit and changes its scalar phase. -/
example : (Expr.sr 2 reg).eval mixed ⟨reg, ⟨1, by decide⟩⟩ = .nor true 7 := by decide

/-- A computational zero retains its nonzero scalar phase. -/
example : (Expr.sr 2 reg).eval mixed ⟨reg, ⟨2, by decide⟩⟩ = .nor false 2 := by decide

/-- Other source registers retain both their scalar and relative phases. -/
example : (Expr.sr 2 reg).eval mixed ⟨other, ⟨1, by decide⟩⟩ = .phi 4 6 := by decide

example : (Expr.srr 2 reg).eval mixed ⟨reg, ⟨0, by decide⟩⟩ = .phi 1 2 := by decide

example : (Expr.srr 2 reg).eval mixed ⟨reg, ⟨1, by decide⟩⟩ = .nor true 3 := by decide

/-- The source inverse restores the complete mixed symbolic state. -/
example : (Expr.srr 2 reg).eval ((Expr.sr 2 reg).eval mixed) = mixed :=
  Expr.eval_srr_sr _ _ _

/-- The exact physical forward theorem accepts the precision boundary. -/
example :
    ((Compiler.series placement reg 2 (by decide) false).realize.matrix).val.mulVec
        (State.denote placement mixed) =
      State.denote placement ((Expr.sr 2 reg).eval mixed) :=
  compile_sr_correct placement reg 2 (by decide) mixed (by decide)

/-- The exact inverse theorem covers the same mixed state and permuted layout. -/
example :
    ((Compiler.series placement reg 2 (by decide) true).realize.matrix).val.mulVec
        (State.denote placement mixed) =
      State.denote placement ((Expr.srr 2 reg).eval mixed) :=
  compile_srr_correct placement reg 2 (by decide) mixed (by decide)

end VQOTests.OQASM.Series
