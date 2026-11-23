/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.NineQubitCode.Block

/-! # Arbitrarily long phase-error words on a Shor block -/

@[expose] public section
namespace SQIR.Examples.NineQubitCode
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The phase parity counts occurrences, including repeated equal offsets. -/
def phaseParity : List (Fin 3) → Bool
  | [] => false
  | _ :: zs => !(phaseParity zs)

private theorem uniform_apply (b : Bool) (q : Fin 3) : blockUniform b q = b := by
  fin_cases q <;> rfl

private theorem z_uniform (q : Fin 3) (b : Bool) :
    (Gate.z q).matrix.val.mulVec (blockKet (blockUniform b)) =
      (if b then (-1 : ℂ) else 1) • blockKet (blockUniform b) := by
  ext x
  have hh (M : Matrix Block Block ℂ) (a c : Block) :
      ((Gate.z q).matrix.val * M) a c = (if a q then -1 else 1) * M a c := by
    rw [Gate.matrix, Matrix.unitaryAt_mul_apply]
    have hu := Function.update_eq_self q a
    cases h : a q <;> simp only [h] at hu
    all_goals simp [qubitUnitary, Qubit.Z, finTwoEquiv, h, hu]
  have he := hh (1 : Matrix Block Block ℂ) x (blockUniform b)
  simp only [Matrix.mul_one, Matrix.one_apply] at he
  simp only [blockKet, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  rw [he]
  by_cases hx : x = blockUniform b
  · subst x; simp [uniform_apply]
  · simp [hx]

/-- On a uniform codeword, every physical Z contributes the same sign. -/
theorem phaseWord_uniform (zs : List (Fin 3)) (b : Bool) :
    (blockPhase zs).matrix.val.mulVec (blockKet (blockUniform b)) =
      (if b && phaseParity zs then (-1 : ℂ) else 1) • blockKet (blockUniform b) := by
  induction zs with
  | nil => simp [blockPhase, phaseParity]
  | cons q zs ih =>
    simp only [blockPhase] at ih
    simp only [blockPhase, List.map_cons, Circuit.matrix_cons, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec, z_uniform, Matrix.mulVec_smul, ih]
    cases b <;> cases hp : phaseParity zs <;>
      simp [phaseParity, hp, smul_smul]

/-- Arbitrary phase words swap the GHZ-plus/minus label precisely when their length is odd. -/
theorem phaseWord_encode (zs : List (Fin 3)) (b : Bool) :
    (blockEncode ++ blockPhase zs).matrix.val.mulVec (blockKet (blockInput b)) =
      blockEncode.matrix.val.mulVec (blockKet (blockInput (b ^^ phaseParity zs))) := by
  rw [Circuit.matrix_append, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    blockEncode_correct]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, phaseWord_uniform]
  rw [blockEncode_correct]
  cases b <;> cases hp : phaseParity zs <;> simp [hp, smul_smul]

/-- One X per block and arbitrarily many same-block Zs retain exact syndrome and phase. -/
theorem block_correct (zs : List (Fin 3)) (off : Option (Fin 3)) (b : Bool) :
    (blockEncode ++ blockPhase zs ++ blockFlip off ++ blockDecode).matrix.val.mulVec
      (blockKet (blockInput b)) = blockKet (blockOutput (b ^^ phaseParity zs) off) := by
  have h := block_single_correct off false (b ^^ phaseParity zs)
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, Bool.xor_false] at h
  rw [Circuit.matrix_append, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    Circuit.matrix_append, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    phaseWord_encode]
  simpa only [Circuit.matrix_append, Matrix.UnitaryGroup.mul_val, Matrix.mulVec_mulVec] using h

end SQIR.Examples.NineQubitCode
