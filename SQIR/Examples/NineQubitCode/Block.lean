/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.UnitaryOps.Projectors
public import SQIR.UnitaryOps.NativeLowering

/-! # The physical three-wire blocks in Shor's nine-qubit code -/

@[expose] public section
namespace SQIR.Examples.NineQubitCode
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

abbrev Block := Register 3

def blockInput (b : Bool) : Block := ![b, false, false]
def blockUniform (b : Bool) : Block := ![b,b,b]

def blockKet (x : Block) : Block → ℂ := Pi.single x 1

def blockEncode : Circuit 3 := [.h 0, .cx 0 1 (by decide), .cx 0 2 (by decide)]
def blockDecode : Circuit 3 :=
  [.cx 0 1 (by decide), .cx 0 2 (by decide)] ++
  nativeToffoli 1 2 0 (by decide) (by decide) (by decide) ++ [.h 0]

def blockFlip (off : Option (Fin 3)) : Circuit 3 :=
  match off with | none => [] | some q => [.x q]

def blockPhase (zs : List (Fin 3)) : Circuit 3 := zs.map Gate.z

def blockSyndrome : Option (Fin 3) → Bool × Bool
  | none => (false,false)
  | some q => if q = 0 then (true,true) else if q = 1 then (true,false) else (false,true)

def blockOutput (b : Bool) (off : Option (Fin 3)) : Block :=
  ![b, (blockSyndrome off).1, (blockSyndrome off).2]

private theorem h_row (M : Matrix Block Block ℂ) (x y : Block) :
    ((Gate.h (0 : Fin 3)).matrix.val * M) x y =
      (Real.sqrt (1/2) : ℂ) * (M (Function.update x 0 false) y +
        (if x 0 then -1 else 1) * M (Function.update x 0 true) y) :=
  hadamard_mul_apply 0 M x y

private theorem block_repetition :
    (Circuit.matrix ([.cx 0 1 (by decide), .cx 0 2 (by decide)] : Circuit 3)) =
      Matrix.unitaryPerm (Register.cnot 0 2 (by decide) * Register.cnot 0 1 (by decide)) := by
  simp [Gate.matrix, ← Matrix.unitaryPerm_mul]

private theorem x_matrix (q : Fin 3) :
    (Gate.x q).matrix = Matrix.unitaryPerm (Measurement.flipPerm q) :=
  Measurement.flip_matrix q

private theorem z_row (q : Fin 3) (M : Matrix Block Block ℂ) (x y : Block) :
    ((Gate.z q).matrix.val * M) x y = (if x q then -1 else 1) * M x y := by
  rw [Gate.matrix, Matrix.unitaryAt_mul_apply]
  have hu := Function.update_eq_self q x
  cases h : x q <;> simp only [h] at hu
  all_goals simp [qubitUnitary, Qubit.Z, finTwoEquiv, h, hu]

private theorem h_entry (x y : Block) :
    (Gate.h (0 : Fin 3)).matrix.val x y =
      (Real.sqrt (1/2) : ℂ) * ((1 : Matrix Block Block ℂ) (Function.update x 0 false) y +
        (if x 0 then -1 else 1) * (1 : Matrix Block Block ℂ) (Function.update x 0 true) y) := by
  simpa using h_row (1 : Matrix Block Block ℂ) x y

private theorem block_eq (x y : Block) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h0,h1,h2⟩; ext i; fin_cases i <;> assumption

private theorem sqrt_double : (Real.sqrt 2 : ℂ)⁻¹ *
    ((Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹) = 1 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  field_simp
  norm_num [hs]

/-- A local encoder prepares its independent GHZ-plus/minus specification. -/
theorem blockEncode_correct (b : Bool) :
    blockEncode.matrix.val.mulVec (blockKet (blockInput b)) =
      (Real.sqrt (1/2) : ℂ) •
        (blockKet (blockUniform false) + (if b then (-1 : ℂ) else 1) • blockKet (blockUniform true)) := by
  ext x
  simp only [blockKet, Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [blockEncode, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, cnot_mul_apply, h_row, h_entry,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases b <;>
    simp [Function.update, blockInput, blockUniform, Matrix.one_apply, block_eq, h0,h1,h2]

/-- Exact local block behavior with one X and zero or one representative Z. -/
theorem block_single_correct (off : Option (Fin 3)) (phase b : Bool) :
    (blockEncode ++ (if phase then [Gate.z 0] else []) ++ blockFlip off ++ blockDecode).matrix.val.mulVec
      (blockKet (blockInput b)) = blockKet (blockOutput (b ^^ phase) off) := by
  ext x
  simp only [blockKet, Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [Circuit.matrix_append, blockDecode, blockEncode, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, nativeToffoli_matrix, Matrix.UnitaryGroup.mul_val,
    Matrix.mul_assoc]
  cases off with
  | none =>
    simp only [blockFlip, Circuit.matrix_nil, Matrix.UnitaryGroup.one_val, Matrix.one_mul]
    cases phase
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Circuit.matrix_nil,
      Matrix.UnitaryGroup.one_val, Matrix.one_mul, Circuit.matrix_cons, one_mul,
      Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, h_row, Matrix.unitaryPerm_mul_apply,
      cnot_mul_apply, z_row, h_entry]
    all_goals have hx : x = ![x 0,x 1,x 2] := by ext i; fin_cases i <;> rfl
    all_goals rw [hx]
    all_goals cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases b
    all_goals simp [Register.toffoli, Function.update, blockInput, blockOutput,
      blockSyndrome, Matrix.one_apply, Pi.single_apply, block_eq, h0,h1,h2, sqrt_double]
  | some q =>
    simp only [blockFlip, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, x_matrix]
    cases phase
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Circuit.matrix_nil,
      Matrix.UnitaryGroup.one_val, Matrix.one_mul, Circuit.matrix_cons, one_mul,
      Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc, h_row, Matrix.unitaryPerm_mul_apply,
      cnot_mul_apply, z_row, h_entry]
    all_goals have hx : x = ![x 0,x 1,x 2] := by ext i; fin_cases i <;> rfl
    all_goals rw [hx]
    all_goals fin_cases q
    all_goals cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases b
    all_goals simp [Register.toffoli, Measurement.flipPerm, Function.update, blockInput,
      blockOutput, blockSyndrome, Matrix.one_apply, Pi.single_apply, block_eq, h0,h1,h2, sqrt_double]

end SQIR.Examples.NineQubitCode
