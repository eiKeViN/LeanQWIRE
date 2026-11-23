/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.ParallelTensor
public import SQIR.UnitaryOps.NativeLowering
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Bernstein–Vazirani with an explicit phase-oracle contract

Counterpart of `examples/examples/BernsteinVazirani.v` at SQIR revision
`134fb942265091baa3e3972f78f72da41827351f`. Basis labels are Boolean assignments,
so no integer bit order is implicit. The conclusion is exact vector equality for every width.
-/

@[expose] public section
namespace SQIR.Examples.BernsteinVazirani

open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Number of common set bits, whose parity is the binary inner product. -/
def innerExponent {n : Nat} (s x : Register n) : Nat :=
  ∑ q, if s q && x q then 1 else 0

/-- The oracle phase is minus one to the binary inner product. -/
def phaseSign {n : Nat} (s x : Register n) : ℂ := (-1) ^ innerExponent s x

/-- A black-box oracle must act correctly on every basis vector, with exact phase. -/
def PhaseOracle {n : Nat} (U : UnitaryProgram n) (s : Register n) : Prop :=
  ∀ x, U.matrix.val.mulVec (Pi.single x 1) = phaseSign s x • Pi.single x 1

/-- Actual native Hadamards, one at each coordinate in ascending order. -/
noncomputable def hadamards (n : Nat) : UnitaryProgram n :=
  (Extraction.Checked.npar n .h).lower.toProgram

/-- One oracle query between two full Hadamard layers. -/
noncomputable def circuit {n : Nat} (U : UnitaryProgram n) : UnitaryProgram n :=
  .seq (hadamards n) (.seq U (hadamards n))

theorem hadamards_matrix (n : Nat) :
    (hadamards n).matrix = Register.tensorRepeat (qubitUnitary Qubit.H) n := by
  simp only [hadamards, NativeCircuit.toProgram_matrix]
  exact Extraction.Checked.npar_hadamard n

theorem hadamards_entry (n : Nat) (x y : Register n) :
    (hadamards n).matrix.val x y =
      ∏ q, (qubitUnitary Qubit.H).val (x q) (y q) := by
  rw [hadamards_matrix, Register.tensorRepeat_apply]

theorem phaseSign_product {n : Nat} (s x : Register n) :
    phaseSign s x = ∏ q, if s q && x q then (-1 : ℂ) else 1 := by
  unfold phaseSign innerExponent
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro q _
  split_ifs <;> simp

theorem oracle_entry {n : Nat} {U : UnitaryProgram n} {s : Register n}
    (hU : PhaseOracle U s) (y x : Register n) :
    U.matrix.val y x = if y = x then phaseSign s x else 0 := by
  have h := congrFun (hU x) y
  simpa [Matrix.mulVec_single_one, Pi.single_apply, eq_comm] using h

private theorem root_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))

private theorem local_interference (s y : Bool) :
    (∑ b : Bool, (qubitUnitary Qubit.H).val y b *
      (if s && b then (-1 : ℂ) else 1) * (qubitUnitary Qubit.H).val b false) =
      if y = s then (1 : ℂ) else 0 := by
  cases s <;> cases y <;>
    simp [qubitUnitary, Qubit.H, finTwoEquiv, ← pow_two, root_sq] <;>
    ring_nf

/-- A concrete oracle: emit Z precisely on the secret's set-bit coordinates. -/
def oracle {n : Nat} (s : Register n) : Circuit n :=
  (List.finRange n).flatMap (fun q => if s q then [.z q] else [])

private theorem z_diagonal {n : Nat} (q : Fin n) :
    (Gate.z q).matrix.val = Matrix.diagonal (fun x : Register n =>
      if x q then (-1 : ℂ) else 1) := by
  change (Matrix.unitaryAt q (qubitUnitary Qubit.Z)).val = _
  apply Matrix.unitaryAt_diagonal q (qubitUnitary Qubit.Z) (fun (b : Bool) => if b then (-1 : ℂ) else 1)
  ext a b
  cases a <;> cases b <;> simp [qubitUnitary, Qubit.Z, finTwoEquiv]

private theorem oracle_list_diagonal {n : Nat} (s : Register n) (qs : List (Fin n)) :
    (Circuit.matrix (qs.flatMap (fun q => if s q then [.z q] else []))).val =
      Matrix.diagonal (fun x : Register n =>
        (qs.map (fun q => if s q && x q then (-1 : ℂ) else 1)).prod) := by
  induction qs with
  | nil => simp [Matrix.diagonal_one]
  | cons q qs ih =>
    rw [List.flatMap_cons, Circuit.matrix_append, Matrix.UnitaryGroup.mul_val, ih]
    cases hs : s q
    · simp [hs]
    · simp only [hs, ↓reduceIte, Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul, z_diagonal, Matrix.diagonal_mul_diagonal, List.map_cons, List.prod_cons]
      congr 1
      funext x
      simp only [Bool.true_and]
      ring

/-- Concrete emitted Z gates realize the oracle's complete diagonal operator. -/
theorem oracle_matrix {n : Nat} (s : Register n) :
    (oracle s).matrix.val = Matrix.diagonal (phaseSign s) := by
  rw [oracle, oracle_list_diagonal]
  congr 1
  funext x
  rw [phaseSign_product]
  simpa only [← List.ofFn_eq_map] using (List.prod_ofFn (f := fun q => if s q && x q then (-1 : ℂ) else 1))

/-- The concrete oracle discharges the black-box promise for every secret and width. -/
theorem oracle_spec {n : Nat} (s : Register n) : PhaseOracle (oracle s).toProgram s := by
  intro x
  funext y
  simp [Circuit.toProgram_matrix, oracle_matrix, Pi.single_apply]

/-- Exact output amplitudes: all interference cancels except the secret assignment. -/
theorem correct_amplitude {n : Nat} {U : UnitaryProgram n} {s : Register n}
    (hU : PhaseOracle U s) (y : Register n) :
    (circuit U).matrix.val y (fun _ => false) = if y = s then 1 else 0 := by
  simp only [circuit, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, oracle_entry hU]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hadamards_entry, phaseSign_product]
  have hf : ∀ x : Register n,
      (∏ q, (qubitUnitary Qubit.H).val (y q) (x q)) *
        ((∏ q, if s q && x q then (-1 : ℂ) else 1) *
          ∏ q, (qubitUnitary Qubit.H).val (x q) false) =
      ∏ q, (qubitUnitary Qubit.H).val (y q) (x q) *
        (if s q && x q then (-1 : ℂ) else 1) *
          (qubitUnitary Qubit.H).val (x q) false := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [hf]
  rw [← Fintype.prod_sum (fun (q : Fin n) (b : Bool) =>
    (qubitUnitary Qubit.H).val (y q) b *
      (if s q && b then (-1 : ℂ) else 1) *
      (qubitUnitary Qubit.H).val b false)]
  simp_rw [local_interference]
  by_cases h : y = s
  · subst y; simp
  · obtain ⟨q,hq⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])]
    simp [h]

/-- The algorithm recovers the secret exactly; it includes the empty-register case. -/
theorem correct {n : Nat} {U : UnitaryProgram n} {s : Register n}
    (hU : PhaseOracle U s) :
    (circuit U).matrix.val.mulVec (Pi.single (fun _ => false) 1) = Pi.single s 1 := by
  funext y
  simpa [Matrix.mulVec_single_one, Pi.single_apply, eq_comm] using correct_amplitude hU y

/-- Measuring the secret assignment has probability one, as in the source headline theorem. -/
theorem correct_probability {n : Nat} {U : UnitaryProgram n} {s : Register n}
    (hU : PhaseOracle U s) :
    Complex.normSq ((circuit U).matrix.val.mulVec (Pi.single (fun _ => false) 1) s) = 1 := by
  rw [correct hU]
  simp

/-- Correctness reaches the actual emitted U3/CNOT list. -/
theorem native_correct {n : Nat} {U : UnitaryProgram n} {s : Register n}
    (hU : PhaseOracle U s) :
    (circuit U).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1) = Pi.single s 1 := by
  rw [UnitaryProgram.lower_correct]
  exact correct hU

end SQIR.Examples.BernsteinVazirani
