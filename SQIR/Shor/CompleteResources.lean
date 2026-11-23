/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ExtrShor.ExecutablePlan
public import SQIR.Shor.Arithmetic.ModularMultiplyResources

/-! # Polynomial bounds for the complete actual exported Shor circuit

The bound includes state preparation, all variable modular multipliers and
their coherent controls, inverse Fourier transform and output reversal. It
counts native U3/CNOT instructions, rather than source extraction-gate names.
-/

@[expose] public section
namespace SQIR.Shor.ResourceBounds
open Arithmetic

/-- Cubic-in-bit-width native gate budget for efficient variable-power QPE. -/
def circuitBudget (m n : Nat) : Nat :=
  1+15*m*Modular.multiplierBound n+3*m^2+4*m

/-- Bound the actual executable list exported to OpenQASM, not an abstract operator. -/
theorem circuit_bound (m n a N : Nat) :
    (Executable.circuit m n a N).length ≤ circuitBudget m n :=
  Executable.circuit_length_le_of_multiplier_bound m n a N (Modular.multiplierBound n)
    (fun q => Modular.symbolicProgram_length_bound n N (powerConstant m a N q))

/-- The exact allocated wire count is linear in estimator and data widths. -/
theorem qubits_eq (m n : Nat) : Constructed.qubits m n = m+4*n+8 := by
  simp only [Constructed.qubits, Modular.workspace_eq]
  omega

/-- The computed precision is at most twice the computed arithmetic bit width. -/
theorem estimatorWidth_le_twice_arithmeticWidth {N : Nat} (hN : 0 < N) :
    estimatorWidth N ≤ 2*arithmeticWidth N := by
  have hsize := (arithmeticWidth_bounds hN).1
  have hpow : 2*N^2 < 2^(2*arithmeticWidth N+1) := by
    calc
      _ < 2*(2^(arithmeticWidth N))^2 := by nlinarith
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm (arithmeticWidth N) 2, Nat.pow_succ]
        omega
  have hlog : Nat.log 2 (2*N^2) < 2*arithmeticWidth N+1 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity : 2*N^2 ≠ 0)).mpr hpow
  change Nat.log2 (2*N^2) ≤ _
  rw [Nat.log2_eq_log_two]
  omega

/-- At the algorithm's computed precision, actual emitted gate count is cubic in data bits. -/
theorem default_circuit_bound {N a : Nat} (hN : 0 < N) :
    (Executable.circuit (estimatorWidth N) (arithmeticWidth N) a N).length ≤
      circuitBudget (2*arithmeticWidth N) (arithmeticWidth N) := by
  apply (circuit_bound _ _ _ _).trans
  have hm := estimatorWidth_le_twice_arithmeticWidth hN
  unfold circuitBudget
  gcongr

/-- The default physical allocation is at most six arithmetic-width blocks plus scratch overhead. -/
theorem default_qubits_bound {N : Nat} (hN : 0 < N) :
    Constructed.qubits (estimatorWidth N) (arithmeticWidth N) ≤ 6*arithmeticWidth N+8 := by
  rw [qubits_eq]
  have := estimatorWidth_le_twice_arithmeticWidth hN
  omega

/-- Sequential exported jobs add their actual gate counts; gcd-skipped jobs may be omitted. -/
theorem exported_jobs_bound (m n N : Nat) (bases : List Nat) :
    (bases.map (fun a => (Executable.circuit m n a N).length)).sum ≤
      bases.length*circuitBudget m n := by
  calc
    _ ≤ (bases.map (fun _ => circuitBudget m n)).sum :=
      List.sum_le_sum (fun a _ => circuit_bound m n a N)
    _ = _ := by simp

/-- A bounded retry schedule has at most k times the per-round native instruction budget. -/
theorem bounded_jobs_bound (m n N k : Nat) (bases : List Nat) (hk : bases.length ≤ k) :
    (bases.map (fun a => (Executable.circuit m n a N).length)).sum ≤ k*circuitBudget m n :=
  (exported_jobs_bound m n N bases).trans (Nat.mul_le_mul_right _ hk)

end SQIR.Shor.ResourceBounds
