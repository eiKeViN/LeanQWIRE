/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.DeutschJozsa.Inductive
import SQIR.Syntax.ProgramGates

/-! # Deutsch–Jozsa regressions: exact signs, nonpromise probabilities, and placements -/

namespace SQIRTests.DeutschJozsa
set_option backward.isDefEq.respectTransparency false
open SQIR SQIR.Examples.DeutschJozsa

/-- A constant-one oracle has amplitude minus one, not plus one. -/
example : (circuit (Circuit.toProgram ([.x 0] : Circuit 4))).lower.matrix.val.mulVec
    (Pi.single (fun _ => false) 1) (Fin.cons true (fun _ => false)) = -1 := by
  rw [native_correct_amplitude (x_oracle 3)]
  norm_num [countTrue, Fintype.card_pi]

/-- A balanced actual oracle gives zero probability of the all-zero data result. -/
example : zeroProbability (UnitaryProgram.cnot (1 : Fin 3) 0 (by decide)) = 0 := by
  apply balanced_correct (cnot_oracle (0 : Fin 2))
  change 0 < 2 ∧ 2 * countTrue (fun x : Register 2 => x 0) = 2 ^ 2
  decide

/-- The two-input AND oracle is neither constant nor balanced; its zero probability is 1/4. -/
noncomputable def andOracle : UnitaryProgram 3 := .CCX 1 2 0 (by decide) (by decide) (by decide)

theorem andOracle_spec : BooleanOracle andOracle (fun x => x 0 && x 1) := by
  apply booleanOracle_of_action
  intro v a
  rw [andOracle, UnitaryProgram.CCX_matrix]
  have hh := Matrix.unitaryPerm_mul_apply
    (Register.toffoli (1 : Fin 3) 2 0 (by decide) (by decide) (by decide))
    (fun a (_ : Register 3) => v a) a a
  change (Matrix.unitaryPerm _).val.mulVec v a = _ at hh
  rw [hh]
  congr 1
  ext q
  fin_cases q <;> simp [Register.toffoli, oracleInput, Fin.tail]; rfl

example : zeroProbability andOracle = 1 / 4 := by
  rw [success_probability andOracle_spec]
  have hc : countTrue (fun x : Register 2 => x 0 && x 1) = 1 := by decide
  rw [hc]
  norm_num

/-- Width zero has one truth-table entry and still returns the exact source amplitude. -/
example : zeroProbability (UnitaryProgram.skip 1) = 1 := by
  apply constant_correct (skip_oracle 0)
  left
  decide

/-- Moving a supplied oracle from trailing to leading and back preserves the source promise. -/
example : TrailingBooleanOracle (UnitaryProgram.cnot (0 : Fin 2) 1 (by decide))
    (fun x => x 0) := by
  intro b
  funext a
  have hh := Matrix.unitaryPerm_mul_apply
    (Register.cnot (0 : Fin 2) 1 (by decide))
    (fun a (_ : Register 2) => (Pi.single b (1:ℂ) : Register 2 → ℂ) a) a a
  change (UnitaryProgram.cnot (0 : Fin 2) 1 (by decide)).matrix.val.mulVec _ a = _ at hh
  rw [hh]
  simp only [Pi.single_apply]
  congr 1
  apply propext
  simp [Register.cnot, funext_iff, Fin.forall_fin_two, Fin.snoc, Fin.init]
  cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> decide

/-- Structural leaf counts agree with finite truth-table counts. -/
example : (OracleTree.branch (OracleTree.leaf false) (OracleTree.leaf true)).count = 1 := rfl

example : countTrue (OracleTree.branch (OracleTree.leaf false) (OracleTree.leaf true)).eval = 1 := by
  rw [OracleTree.count_eq]
  rfl

/-- Both source leaf constructors certify actual programs. -/
example : InductiveOracle (UnitaryProgram.skip 1) (.leaf false) := .zero _ rfl

example : InductiveOracle (Circuit.toProgram ([.x 0] : Circuit 1)) (.leaf true) := by
  apply InductiveOracle.one
  simp

/-- The inductive block constructor certifies an actual controlled-X oracle. -/
theorem cnot_tree : InductiveOracle (UnitaryProgram.cnot (1 : Fin 2) 0 (by decide))
    (.branch (.leaf false) (.leaf true)) := by
  apply InductiveOracle.branch _ (.skip 1) (Circuit.toProgram [.x 0]) _ _
    (.zero _ rfl) (.one _ (by simp))
  intro a b
  have hc := congrFun (cnot_oracle (0 : Fin 1) b) a
  have hx (c d : Register 1) := congrFun (x_oracle 0 d) c
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at hc hx
  simp only [show (0 : Fin 1).succ = (1 : Fin 2) by decide] at hc
  rw [hc]
  cases hb : b 1 <;> cases ha : a 1
  all_goals simp only [show Fin.last (0+1) = (1 : Fin 2) by decide, hb, ha,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  all_goals try rw [hx]
  all_goals simp [UnitaryProgram.matrix, oracleInput, funext_iff, Fin.forall_fin_two,
    Fin.forall_fin_one, Fin.init, Fin.tail, Matrix.one_apply, hb, ha]

example : zeroProbability (UnitaryProgram.cnot (1 : Fin 2) 0 (by decide)) = 0 :=
  cnot_tree.balanced_correct (by decide) rfl

end SQIRTests.DeutschJozsa
