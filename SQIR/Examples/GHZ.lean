/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.NativeLowering
public import SQIR.NondeterministicSemantics

/-! # SQIR GHZ preparation

Counterpart to `examples/ghz/GHZ.v` at inQWIRE/SQIR revision
`134fb942265091baa3e3972f78f72da41827351f`. The exact source adjacent-CNOT
cascade prepares any prefix of a larger register, leaving its zero spectators untouched.
-/

@[expose] public section

set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace SQIR.Examples.GHZ

/-- All-zero computational basis assignment. -/
def zero (dim : Nat) : Register dim := fun _ => false

/-- Ones in the first `k` coordinates, zeros in the spectator register. -/
def onesPrefix (dim k : Nat) : Register dim := fun q => decide (q.val < k)

/-- The source gate order: H at zero followed by adjacent CNOTs. -/
def circuit (dim : Nat) : (k : Nat) → k ≤ dim → Circuit dim
  | 0, _ => []
  | 1, h => [.h ⟨0, by omega⟩]
  | k + 2, h => circuit dim (k + 1) (by omega) ++
      [.cx ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this)]

/-- Exact normalized cat-state vector, with zero spectators. At zero length this is the vacuum. -/
noncomputable def state (dim k : Nat) : Register dim → ℂ :=
  if k = 0 then Pi.single (zero dim) 1 else
    (1 / Real.sqrt 2 : ℂ) • Pi.single (zero dim) 1 +
    (1 / Real.sqrt 2 : ℂ) • Pi.single (onesPrefix dim k) 1

private theorem cnot_single {dim : Nat} (c t : Fin dim) (hct : c ≠ t)
    (x : Register dim) :
    (Gate.cx c t hct).matrix.val.mulVec (Pi.single x 1) =
      Pi.single (Register.cnot c t hct x) 1 := by
  ext y
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Gate.matrix,
    Matrix.unitaryPerm_apply, Pi.single_apply]
  congr 1
  exact propext (Equiv.symm_apply_eq _)

private theorem cnot_zero {dim : Nat} (c t : Fin dim) (hct : c ≠ t) :
    Register.cnot c t hct (zero dim) = zero dim := by
  funext q
  simp [Register.cnot, zero, Function.update_apply]

private theorem cnot_onesPrefix {dim k : Nat} (h : k + 2 ≤ dim) :
    Register.cnot (⟨k, by omega⟩ : Fin dim) ⟨k + 1, by omega⟩
      (by intro e; have := congrArg Fin.val e; simp at this)
      (onesPrefix dim (k + 1)) = onesPrefix dim (k + 2) := by
  funext q
  by_cases hq : q.val = k + 1
  · have he : q = (⟨k + 1, by omega⟩ : Fin dim) := Fin.ext hq
    rw [he]
    simp [Register.cnot, onesPrefix]
  · have he : q ≠ (⟨k + 1, by omega⟩ : Fin dim) := by intro e; exact hq (congrArg Fin.val e)
    simp [Register.cnot, onesPrefix, Function.update_of_ne he]
    omega

private theorem hadamard_zero {dim : Nat} (h : 1 ≤ dim) :
    (Gate.h (⟨0, by omega⟩ : Fin dim)).matrix.val.mulVec (Pi.single (zero dim) 1) =
      state dim 1 := by
  ext x
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Gate.matrix,
    Matrix.unitaryAt_apply, qubitUnitary, Matrix.submatrix_apply]
  let q : Fin dim := ⟨0, by omega⟩
  by_cases hr : (fun j : {j : Fin dim // j ≠ q} => x j) =
      (fun _ => false)
  · have hr' := hr
    dsimp [q] at hr'
    change _ = state dim 1 x
    dsimp only [zero] at ⊢
    rw [ite_eq_left hr', mul_one]
    have hx (r : Fin dim) (hrq : r ≠ q) : x r = false := congrFun hr ⟨r, hrq⟩
    cases hb : x q with
    | false =>
      have he : x = zero dim := by
        funext r
        by_cases hh : r = q
        · subst r; exact hb
        · exact hx r hh
      subst x
      have hn : zero dim ≠ onesPrefix dim 1 := by
        intro e
        have := congrFun e q
        simp [zero, onesPrefix, q] at this
      simp [state, Qubit.H, finTwoEquiv, hn]
    | true =>
      have he : x = onesPrefix dim 1 := by
        funext r
        by_cases hh : r = q
        · subst r; simpa [onesPrefix, q] using hb
        · have hh0 : r.val ≠ 0 := by intro e; apply hh; exact Fin.ext e
          simpa [onesPrefix, show ¬r.val < 1 by omega] using hx r hh
      subst x
      have hn : onesPrefix dim 1 ≠ zero dim := by
        intro e
        have := congrFun e q
        simp [zero, onesPrefix, q] at this
      simp [state, Qubit.H, finTwoEquiv, hn]
  · have hr' := hr
    dsimp [q] at hr'
    change _ = state dim 1 x
    dsimp only [zero] at ⊢
    rw [ite_eq_right hr', mul_zero]
    have hz : x ≠ zero dim := by intro e; subst x; exact hr rfl
    have hp : x ≠ onesPrefix dim 1 := by
      intro e
      apply hr
      subst x
      funext j
      have hj : j.val.val ≠ 0 := by intro e; apply j.property; exact Fin.ext e
      simp [onesPrefix, show ¬j.val.val < 1 by omega]
    simp [state, hz, hp]

/-- Exact vector correctness, including any number of untouched zero spectators. -/
theorem correct (dim k : Nat) (h : k ≤ dim) :
    (circuit dim k h).matrix.val.mulVec (Pi.single (zero dim) 1) = state dim k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change (1 : Matrix (Register dim) _ ℂ).mulVec _ = _
    rw [Matrix.one_mulVec]
    rfl
  | one => simpa [circuit, Circuit.matrix] using hadamard_zero h
  | more k _ ih =>
    rw [circuit, Circuit.matrix_append]
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    change ((Gate.cx (⟨k, by omega⟩ : Fin dim) ⟨k+1, by omega⟩ _).matrix.val *
      (circuit dim (k+1) (by omega)).matrix.val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec, ih (by omega)]
    simp only [state, show k+1 ≠ 0 by omega, ↓reduceIte, Matrix.mulVec_add,
      Matrix.mulVec_smul, cnot_single, cnot_zero, cnot_onesPrefix h]
    simp

/-- The actually emitted U3/CNOT list has the same exact vector contract. -/
theorem native_correct (dim k : Nat) (h : k ≤ dim) :
    (NativeCircuit.matrix (circuit dim k h).toProgram.lower).val.mulVec
      (Pi.single (zero dim) 1) = state dim k := by
  rw [UnitaryProgram.lower_correct, Circuit.toProgram_matrix, correct]

/-- The same prepared state in density semantics, including its off-diagonal coherence. -/
theorem channel_correct (dim k : Nat) (h : k ≤ dim) :
    (circuit dim k h).channel (Program.pureDensity (Pi.single (zero dim) 1)) =
      Program.pureDensity (state dim k) := by
  rw [Circuit.channel, Program.conj_pureDensity, correct]

/-- One H and `k - 1` CNOT instructions at positive length; zero gates at zero length. -/
theorem length (dim k : Nat) (h : k ≤ dim) : (circuit dim k h).length = k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k _ ih => simp only [circuit, List.length_append, List.length_singleton, ih]

/-- Native lowering retains the linear instruction count. -/
theorem native_length (dim k : Nat) (h : k ≤ dim) :
    (circuit dim k h).toProgram.lower.length = k := by
  simp only [Circuit.toProgram, NativeCircuit.lower_toProgram, Circuit.length_toNative, length]

end SQIR.Examples.GHZ
