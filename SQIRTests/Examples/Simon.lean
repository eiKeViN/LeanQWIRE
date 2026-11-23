/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.Simon

/-! # Simon sampling with a concrete CNOT oracle -/
namespace SQIRTests.Simon
open SQIR SQIR.Examples.Simon

/-- f(x0,x1)=(x0 xor x1,0), with hidden period 11. -/
def f (x : Register 2) : Register 2 := ![x 0 ^^ x 1, false]
def secret : Register 2 := ![true,true]

/-- Both input bits feed the first target bit; the last target bit is untouched. -/
def oracle : Circuit 4 := [.cx 0 2 (by decide), .cx 1 2 (by decide)]

private theorem cnot_single {n : Nat} (c t : Fin n) (hct : c ≠ t) (x : Register n) :
    (Gate.cx c t hct).matrix.val.mulVec (Pi.single x 1) =
      Pi.single (Register.cnot c t hct x) 1 := by
  ext y
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Gate.matrix,
    Matrix.unitaryPerm_apply, Pi.single_apply]
  congr 1
  exact propext (Equiv.symm_apply_eq _)

private theorem join_two (x z : Register 2) : join x z = ![x 0,x 1,z 0,z 1] := by
  funext q
  fin_cases q <;> rfl

/-- The promise is proved against the actual emitted CNOT circuit. -/
theorem oracle_spec : IntegerOracle oracle.toProgram f := by
  intro x
  simp only [Circuit.toProgram_matrix, oracle, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, cnot_single]
  congr 1
  funext q
  fin_cases q <;> simp [Register.cnot, join_two, f, zero, Bool.xor_comm]

theorem hidden_spec : HiddenPeriod f secret := by
  intro x t
  have hx : x = ![x 0, x 1] := by ext q; fin_cases q <;> rfl
  have ht : t = ![t 0, t 1] := by ext q; fin_cases q <;> rfl
  rw [hx,ht]
  cases x 0 <;> cases x 1 <;> cases t 0 <;> cases t 1 <;>
    simp [f, secret, SQIR.Examples.Simon.xor, funext_iff, Fin.forall_fin_two]

theorem secret_nonzero : secret ≠ zero 2 := by
  intro h
  have := congrFun h 0
  simp [secret, zero] at this

example : probability oracle.toProgram ![false,false] = 1/2 := by
  rw [hidden_correct oracle_spec hidden_spec secret_nonzero]
  norm_num [scale, character, secret, Fin.prod_univ_succ]

example : probability oracle.toProgram ![true,true] = 1/2 := by
  rw [hidden_correct oracle_spec hidden_spec secret_nonzero]
  norm_num [scale, character, secret, Fin.prod_univ_succ]

example : probability oracle.toProgram ![true,false] = 0 := by
  rw [hidden_correct oracle_spec hidden_spec secret_nonzero]
  norm_num [scale, character, secret, Fin.prod_univ_succ]

example : probability oracle.toProgram ![false,true] = 0 := by
  rw [hidden_correct oracle_spec hidden_spec secret_nonzero]
  norm_num [scale, character, secret, Fin.prod_univ_succ]

example (y z : Register 2) :
    (circuit oracle.toProgram).lower.matrix.val (join y z) (join (zero 2) (zero 2)) =
      (amplitude f y z : ℂ) := native_amplitude oracle_spec y z

/-- A one-bit injective oracle copies its input into its clean target. -/
def injectiveOracle : Circuit 2 := [.cx 0 1 (by decide)]

theorem injective_spec : IntegerOracle injectiveOracle.toProgram (fun x : Register 1 => x) := by
  intro x
  simp only [Circuit.toProgram_matrix, injectiveOracle, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, cnot_single]
  congr 1
  funext q
  fin_cases q
  · rfl
  · change (false ^^ x 0) = x 0
    simp

example (y : Register 1) : probability injectiveOracle.toProgram y = 1/2 := by
  rw [injective_correct injective_spec Function.injective_id]
  norm_num [scale]

/-- The source's parity predicates are connected to the actual sampling probabilities. -/
example : probability oracle.toProgram ![true,true] = (2 ^ (2-1) : ℝ)⁻¹ := by
  apply hidden_orthogonal oracle_spec hidden_spec secret_nonzero (by decide)
  unfold Orthogonal
  decide

example : probability oracle.toProgram ![false,true] = 0 := by
  apply hidden_nonorthogonal oracle_spec hidden_spec secret_nonzero
  decide

end SQIRTests.Simon
