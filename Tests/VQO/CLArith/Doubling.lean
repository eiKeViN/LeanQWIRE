/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.CLArith.Doubling
public meta import VQO.CLArith.Doubling

/-! # Source cyclic doubling and retained modular-reduction history -/

namespace VQOTests.CLArith.Doubling
open SQIR SQIR.Shor SQIR.Shor.Arithmetic VQO.CLArith
set_option backward.isDefEq.respectTransparency false

/-- Logical offsets are placed on separated physical wires. -/
private def word : Fin 4 → Fin 10 := fun i => ⟨2*i.val+1, by have := i.isLt; omega⟩

private def rawInput (a : Nat) : Register 10 := fun q =>
  if q.val % 2 = 1 ∧ q.val < 8 then a.testBit (q.val/2) else true

#guard read word ((doubler1 word).eval (rawInput 5)) == 10
#guard read word ((doubler1 word).eval (rawInput 9)) == 3
#guard (doubler1 word).eval (rawInput 5) ⟨8, by decide⟩

/-- The arithmetic contract needs the high-zero bound; wraparound remains cyclic. -/
example : read word ((doubler1 word).eval (rawInput 5)) = 2*read word (rawInput 5) := by
  apply doubler1_value word
  · intro i j h
    apply Fin.ext
    have hh := congrArg (fun q : Fin 10 => q.val) h
    dsimp [word] at hh
    omega
  · decide
  · decide

private def layout : DoublingLayout 11 4 where
  arith := {
    carry := ⟨0, by decide⟩
    addend := fun i => ⟨2+i.val, by have := i.isLt; omega⟩
    target := fun i => ⟨6+i.val, by have := i.isLt; omega⟩ }
  flag := ⟨1, by decide⟩

private def input (M a : Nat) : Register 11 := fun q =>
  if 2 ≤ q.val ∧ q.val < 6 then M.testBit (q.val-2)
  else if 6 ≤ q.val ∧ q.val < 10 then a.testBit (q.val-6)
  else decide (q.val=10)

private theorem layout_valid : layout.Valid := by decide

/-- Materialize each primitive's finite register to avoid recomputing old closures. -/
private def run {m : Nat} : Reversible.Circuit m → Vector Bool m → Vector Bool m
  | .skip, v => v
  | .x q, v => Vector.ofFn ((Reversible.Circuit.x q).eval (fun i => v[i]))
  | .swap a b, v => Vector.ofFn ((Reversible.Circuit.swap a b).eval (fun i => v[i]))
  | .controlled q p, v => if v[q] then run p v else v
  | .seq p q, v => run q (run p v)

private theorem run_correct {m : Nat} (p : Reversible.Circuit m) (v : Vector Bool m) :
    (fun i => (run p v)[i]) = p.eval (fun i => v[i]) := by
  induction p generalizing v with
  | skip => rfl
  | x q => funext i; simp [run]
  | swap a b => funext i; simp [run]
  | controlled q p ih =>
    cases hc : v[q] <;>
      simp only [run, Reversible.Circuit.eval, hc, Bool.false_eq_true, ite_false, ite_true]
    exact ih v
  | seq p q ihp ihq =>
    change (fun i => (run q (run p v))[i]) = q.eval (p.eval (fun i => v[i]))
    rw [ihq, ihp]

private def runBits {m : Nat} (p : Reversible.Circuit m) (x : Register m) : Register m :=
  fun i => (run p (Vector.ofFn x))[i]

private theorem runBits_correct {m : Nat} (p : Reversible.Circuit m) (x : Register m) :
    runBits p x = p.eval x := by
  unfold runBits
  rw [run_correct]
  simp

/- Independent Boolean executions cover nonreduction, reduction and equality. -/
#guard read layout.arith.target (runBits (moddoubler01 layout) (input 5 2)) == 4
#guard !(runBits (moddoubler01 layout) (input 5 2) layout.flag)
#guard read layout.arith.target (runBits (moddoubler01 layout) (input 5 4)) == 3
#guard runBits (moddoubler01 layout) (input 5 4) layout.flag
#guard read layout.arith.target (runBits (moddoubler01 layout) (input 6 3)) == 0
#guard runBits (moddoubler01 layout) (input 6 3) layout.flag

/-- Equality causes subtraction, matching the strict-greater source comparator. -/
example : (moddoubler01 layout).eval (input 6 3) layout.flag = true :=
  moddoubler01_flag layout layout_valid (by decide) (input 6 3)
    (by decide) (by decide) (by decide) (by decide)

example : read layout.arith.target ((moddoubler01 layout).eval (input 6 3)) = 0 :=
  moddoubler01_value layout layout_valid (by decide) (input 6 3)
    (by decide) (by decide) (by decide) (by decide)

/-- Both read-only arithmetic inputs retain their complete values. -/
example : (moddoubler01 layout).eval (input 5 4) layout.arith.carry = false ∧
    read layout.arith.addend ((moddoubler01 layout).eval (input 5 4)) = 5 :=
  moddoubler01_inputs layout layout_valid (input 5 4) (by decide)

/-- An unrelated dirty physical coordinate remains one. -/
example : (moddoubler01 layout).eval (input 5 4) ⟨10, by decide⟩ = true := by
  exact moddoubler01_frame layout layout_valid (input 5 4) (by decide) _
    (by decide) (by decide)

/-- Native synthesis retains the complete source basis action and scalar phase. -/
example (x : Register 11) :
    (moddoubler01Native layout layout_valid).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single ((moddoubler01 layout).eval x) 1 :=
  moddoubler01Native_basis _ _ _

example : (moddoubler01Native layout layout_valid).length ≤ 3*3+8192*4+49 :=
  moddoubler01Native_length_le _ _

end VQOTests.CLArith.Doubling
