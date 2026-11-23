/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.OrbitStates
public import SQIR.Shor.OrderFinding.Abstract
public import SQIR.UnitaryOps.Projectors

/-! # The actual one-X preparation of the clean Shor input

The estimator is first, followed by big-endian data and trailing clean scratch.
Preparing integer one therefore flips data coordinate `m+n-1`, not the final
coordinate of the complete register. Width-zero data requires no instruction.
-/

@[expose] public section
namespace SQIR.Examples.QPE

/-- Tensoring computational basis vectors agrees with the explicit register split. -/
theorem joint_basis {m n : Nat} (x : Register m) (y : Register n) :
    joint (Pi.single x (1 : ℂ)) (Pi.single y 1) =
      Pi.single ((Register.splitAdd m n).symm (x,y)) 1 := by
  classical
  ext z
  have hz : z = (Register.splitAdd m n).symm (x,y) ↔
      ((Register.splitAdd m n) z).1 = x ∧ ((Register.splitAdd m n) z).2 = y := by
    constructor
    · intro h; subst z; simp
    · intro h
      apply (Register.splitAdd m n).injective
      simpa only [Equiv.apply_symm_apply] using Prod.ext h.1 h.2
  simp only [joint, Pi.single_apply, hz]
  split_ifs <;> simp_all

end SQIR.Examples.QPE

namespace SQIR.Shor.Initialization
open Examples
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The complete all-zero computational input. -/
def zero (d : Nat) : Register d := fun _ => false

theorem zero_normalized (d : Nat) :
    ∑ x : Register d, Complex.normSq ((Pi.single (zero d) (1 : ℂ) : Register d → ℂ) x) = 1 := by
  classical
  simp [Pi.single_apply]

/-- Physical location of the least-significant data bit, before trailing scratch. -/
def dataOneWire (m n w : Nat) (hn : 0 < n) : Fin (m+(n+w)) :=
  ⟨m+n-1, by omega⟩

/-- One actual X instruction, or the empty program when there are no data wires. -/
noncomputable def prepare (m n w : Nat) : UnitaryProgram (m+(n+w)) :=
  if hn : 0 < n then Circuit.toProgram [.x (dataOneWire m n w hn)]
  else .skip (m+(n+w))

/-- Preparation emits exactly one native instruction when a data wire exists. -/
theorem prepare_lower_length (m n w : Nat) :
    (prepare m n w).lower.length = if 0 < n then 1 else 0 := by
  by_cases hn : 0 < n <;>
    simp [prepare, hn, Circuit.toProgram, Circuit.toNative, NativeCircuit.toProgram,
      nativeGateOfGate, NativeGate.toProgram, UnitaryProgram.lower]

theorem prepare_length_le (m n w : Nat) : (prepare m n w).lower.length ≤ 1 := by
  rw [prepare_lower_length]
  split_ifs <;> omega

/-- The prepared computational label, retaining both estimator and clean scratch. -/
def basis (m n w : Nat) : Register (m+(n+w)) :=
  (Register.splitAdd m (n+w)).symm (zero m, Orbit.cleanEncoding n w 1)

theorem value_basis (m n w : Nat) :
    QFT.value (basis m n w) = (1 % 2^n)*2^w := by
  rw [basis, Orbit.value_splitAdd_symm, Orbit.value_cleanEncoding]
  simp [zero, QFT.value_sum]

private theorem flip_zero_basis (m n w : Nat) (hn : 0 < n) :
    Function.update (zero (m+(n+w))) (dataOneWire m n w hn) true = basis m n w := by
  apply (Register.toFinBE (m+(n+w))).injective
  apply Fin.ext
  simp only [Register.toFinBE_val]
  have h := Register.value_update_balance (zero (m+(n+w))) (dataOneWire m n w hn) true
  have hp : 1 < 2^n := Nat.one_lt_two_pow hn.ne'
  have he : m+(n+w)-1-(m+n-1) = w := by omega
  simp only [zero, Bool.false_eq_true, ite_false, ite_true, add_zero,
    Register.weightBE, dataOneWire, he] at h
  rw [value_basis, Nat.mod_eq_of_lt hp]
  simpa only [dataOneWire, zero, QFT.value_sum, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
    zero_add, one_mul] using h

private theorem x_basis {d : Nat} (q : Fin d) (x : Register d) :
    (Circuit.toProgram [.x q]).matrix.val.mulVec (Pi.single x (1 : ℂ)) =
      Pi.single (Function.update x q (!(x q))) 1 := by
  classical
  rw [Circuit.toProgram_matrix]
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  change (Measurement.flip q).val.mulVec _ = _
  rw [Measurement.flip_matrix]
  ext y
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.unitaryPerm_apply,
    Pi.single_apply]
  congr 1
  exact propext (Equiv.symm_apply_eq _)

/-- Starting from all zeroes prepares exactly `|0 estimator>|1 data>|0 scratch>`. -/
theorem prepare_zero (m n w : Nat) :
    (prepare m n w).matrix.val.mulVec (Pi.single (zero (m+(n+w))) 1) =
      QPE.joint (Pi.single (zero m) 1) (Pi.single (Orbit.cleanEncoding n w 1) 1) := by
  rw [QPE.joint_basis]
  change (prepare m n w).matrix.val.mulVec _ = Pi.single (basis m n w) 1
  by_cases hn : 0 < n
  · rw [prepare, dite_eq_left hn, x_basis]
    simp only [zero, Bool.not_false]
    rw [flip_zero_basis m n w hn]
  · have hn0 : n = 0 := by omega
    rw [prepare, dite_eq_right hn]
    simp only [UnitaryProgram.matrix, Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
    have hz : zero (m+(n+w)) = basis m n w := by
      apply (Register.toFinBE (m+(n+w))).injective
      apply Fin.ext
      rw [Register.toFinBE_val, Register.toFinBE_val]
      rw [value_basis]
      simp [hn0, zero, QFT.value_sum]
    exact congrArg (fun x : Register (m+(n+w)) => Pi.single x (1 : ℂ)) hz

end SQIR.Shor.Initialization
