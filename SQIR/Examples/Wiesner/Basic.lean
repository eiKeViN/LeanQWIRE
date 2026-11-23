/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeLowering
public import SQIR.ExtractionGateSet.ParallelTensor
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Wiesner encoding and basis mismatch

Counterpart of SQIR `examples/examples/Wiesner.v`, revision
`134fb942265091baa3e3972f78f72da41827351f`. Alice emits the optional X and
optional H; Bob emits his optional H. Coordinate labels are explicit Boolean
assignments. Theorems cover arbitrary width, including the empty register.
-/

@[expose] public section
namespace SQIR.Examples.Wiesner
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Actual local X/H instructions in execution order. -/
def localCircuit (d a b : Bool) : Circuit 1 :=
  (if d then [.x 0] else []) ++
  (if a then [.h 0] else []) ++ (if b then [.h 0] else [])

/-- The independent intended one-qubit operator. -/
noncomputable def localUnitary (d a b : Bool) : Matrix.unitaryGroup Bool ℂ :=
  qubitUnitary ((if b then Qubit.H else 1) * (if a then Qubit.H else 1) *
    (if d then Qubit.X else 1))

/-- Tensor-parallel execution of the concrete local instructions. -/
noncomputable def circuit : (n : Nat) → Register n → Register n → Register n → UnitaryProgram n
  | 0, _, _, _ => .skip 0
  | n+1, d, a, b => .par
      (circuit n (fun q => d q.castSucc) (fun q => a q.castSucc) (fun q => b q.castSucc))
      ((localCircuit (d (Fin.last n)) (a (Fin.last n)) (b (Fin.last n))).toProgram)

theorem local_matrix (d a b : Bool) :
    (localCircuit d a b).matrix = Matrix.unitaryAt 0 (localUnitary d a b) := by
  cases d <;> cases a <;> cases b <;>
    simp [localCircuit, localUnitary, Gate.matrix, ← Matrix.unitaryAt_mul,
      ← qubitUnitary_mul]

/-- Each full-register matrix entry factors into its independent physical coordinate entries. -/
theorem matrix_entry (n : Nat) (d a b x y : Register n) :
    (circuit n d a b).matrix.val x y =
      ∏ q, (localUnitary (d q) (a q) (b q)).val (x q) (y q) := by
  induction n with
  | zero => simp [circuit, UnitaryProgram.matrix, Subsingleton.elim x y]
  | succ n ih =>
    simp only [circuit, UnitaryProgram.matrix, Matrix.unitaryTransport_apply,
      Matrix.unitaryTensor_apply, Circuit.toProgram_matrix, local_matrix, ih,
      Fin.prod_univ_castSucc]
    congr 1
    simp only [Matrix.unitaryAt_apply]
    have hrest : (fun j : {j : Fin 1 // j ≠ 0} => ((Register.splitAdd n 1) x).2 j.val) =
        (fun j => ((Register.splitAdd n 1) y).2 j.val) := by
      funext j
      exact (j.property (Subsingleton.elim _ _)).elim
    rw [ite_eq_left hrest]
    simp only [Register.splitAdd_right, mul_one]
    rfl

/-- The output state is specified independently as a product of the one-qubit output amplitudes. -/
noncomputable def output {n : Nat} (d a b : Register n) : Register n → ℂ :=
  fun x => ∏ q, (localUnitary (d q) (a q) (b q)).val (x q) false

theorem correct (n : Nat) (d a b : Register n) :
    (circuit n d a b).matrix.val.mulVec (Pi.single (fun _ => false) 1) = output d a b := by
  funext x
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, output] using
    matrix_entry n d a b x (fun _ => false)

private theorem local_same (d a x : Bool) :
    (localUnitary d a a).val x false = if x = d then 1 else 0 := by
  cases d <;> cases a <;> cases x <;>
    simp [localUnitary, Qubit.H_sq, qubitUnitary, Qubit.X, finTwoEquiv]

/-- Matching preparation and reading bases return the complete data string exactly. -/
theorem same_basis (n : Nat) (d a : Register n) :
    (circuit n d a a).matrix.val.mulVec (Pi.single (fun _ => false) 1) = Pi.single d 1 := by
  rw [correct]
  funext x
  simp only [output, local_same]
  by_cases h : x = d
  · subst x; simp
  · obtain ⟨q,hq⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])]
    simp [h]

/-- Number of preparation/reading basis disagreements. -/
def mismatchCount {n : Nat} (a b : Register n) : Nat :=
  ∑ q, if a q = b q then 0 else 1

private theorem local_probability (d a b : Bool) :
    Complex.normSq ((localUnitary d a b).val d false) =
      (1/2 : ℝ) ^ (if a = b then 0 else 1 : Nat) := by
  by_cases h : a = b
  · subst b
    rw [local_same]
    simp
  · cases d <;> cases a <;> cases b <;>
      simp_all [localUnitary, qubitUnitary, Qubit.X, Qubit.H, finTwoEquiv]

/-- The exact probability of recovering the entire original string is 2 to minus its basis distance. -/
theorem correct_probability (n : Nat) (d a b : Register n) :
    Complex.normSq ((circuit n d a b).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) d) = (1/2 : ℝ) ^ mismatchCount a b := by
  rw [correct]
  simp only [output, map_prod, local_probability, mismatchCount,
    Finset.prod_pow_eq_pow_sum]

/-- The correctness theorem reaches the actually emitted native U3/CNOT list. -/
theorem native_correct (n : Nat) (d a b : Register n) :
    (circuit n d a b).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1) = output d a b := by
  rw [UnitaryProgram.lower_correct, correct]

end SQIR.Examples.Wiesner
