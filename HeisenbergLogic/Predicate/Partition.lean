/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Logic
public import SQIR.Syntax.RegisterSplit
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.List.FinRange

/-! # Intrinsic wire partitions and separated constraints

A partition records every wire exactly once, grouped into finite local registers. A separated
specification retains the source's padded local operator constraints. Their satisfaction is
not by itself a claim that every satisfying vector is a pure tensor: that characterization
requires additional dimension/independence hypotheses.
-/

@[expose] public section

namespace HeisenbergLogic

/-- An ordered partition of all actual wire coordinates, with arbitrary local block widths. -/
structure WirePartition (n : Nat) where
  blocks : Nat
  width : Fin blocks → Nat
  wires : Fin n ≃ (i : Fin blocks) × Fin (width i)

namespace WirePartition

/-- The partition having the entire register as one block. -/
def single (n : Nat) : WirePartition n where
  blocks := 1
  width := fun _ => n
  wires :=
    { toFun := fun q => ⟨0, q⟩
      invFun := fun q => q.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨i, q⟩; have hi : i = 0 := Fin.eq_zero i; subst i; rfl }

/-- Computational-register regrouping induced solely by the recorded wire partition. -/
def registerEquiv {n : Nat} (p : WirePartition n) :
    SQIR.Register n ≃ ((i : Fin p.blocks) → SQIR.Register (p.width i)) where
  toFun x i q := x (p.wires.symm ⟨i, q⟩)
  invFun x q := x (p.wires q).1 (p.wires q).2
  left_inv x := by funext q; simp
  right_inv x := by
    funext i q
    change (fun s : (j : Fin p.blocks) × Fin (p.width j) => x s.1 s.2)
      (p.wires (p.wires.symm ⟨i, q⟩)) = x i q
    rw [Equiv.apply_symm_apply]

@[simp] theorem registerEquiv_apply {n : Nat} (p : WirePartition n)
    (x : SQIR.Register n) (i : Fin p.blocks) (q : Fin (p.width i)) :
    p.registerEquiv x i q = x (p.wires.symm ⟨i, q⟩) := rfl

/-- Separate one local block from all spectator blocks without changing their order. -/
def splitBlock {n : Nat} (p : WirePartition n) (i : Fin p.blocks) :
    SQIR.Register n ≃ SQIR.Register (p.width i) ×
      ((j : {j : Fin p.blocks // j ≠ i}) → SQIR.Register (p.width j)) :=
  p.registerEquiv.trans (Equiv.piSplitAt i (fun j => SQIR.Register (p.width j)))

/-- Pad a local operator by identities on all other partition blocks. -/
def blockOperator {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (A : Operator (p.width i)) : Operator n :=
  (A.kronecker (1 : Matrix
    ((j : {j : Fin p.blocks // j ≠ i}) → SQIR.Register (p.width j)) _ ℂ)).submatrix
    (p.splitBlock i) (p.splitBlock i)

@[simp] theorem blockOperator_apply {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (A : Operator (p.width i)) (x y : SQIR.Register n) :
    p.blockOperator i A x y = A (p.registerEquiv x i) (p.registerEquiv y i) *
      if (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv x j) =
          (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv y j)
      then 1 else 0 := rfl

@[simp] theorem blockOperator_one {n : Nat} (p : WirePartition n) (i : Fin p.blocks) :
    p.blockOperator i 1 = 1 := by
  simp [blockOperator]

/-- The one-block representation recovers the original operator without spectators. -/
@[simp] theorem blockOperator_single (n : Nat) (A : Operator n) :
    (single n).blockOperator (0 : Fin 1) A = A := by
  ext x y
  dsimp only [single]
  rw [blockOperator_apply]
  have h : (fun (_ : {j : Fin 1 // j ≠ 0}) => x) =
      (fun (_ : {j : Fin 1 // j ≠ 0}) => y) := by
    funext j
    exact (j.property (Fin.eq_zero j)).elim
  change A x y * (if (fun (_ : {j : Fin 1 // j ≠ 0}) => x) =
      (fun (_ : {j : Fin 1 // j ≠ 0}) => y) then 1 else 0) = A x y
  rw [ite_eq_left h, mul_one]

@[simp] theorem blockOperator_zero {n : Nat} (p : WirePartition n) (i : Fin p.blocks) :
    p.blockOperator i 0 = 0 := by
  ext x y
  simp [blockOperator_apply]

theorem blockOperator_add {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (A B : Operator (p.width i)) :
    p.blockOperator i (A + B) = p.blockOperator i A + p.blockOperator i B := by
  ext x y
  by_cases h : (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv x j) =
      (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv y j) <;>
    simp [blockOperator_apply, h]

theorem blockOperator_smul {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (a : ℂ) (A : Operator (p.width i)) :
    p.blockOperator i (a • A) = a • p.blockOperator i A := by
  ext x y
  by_cases h : (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv x j) =
      (fun j : {j : Fin p.blocks // j ≠ i} => p.registerEquiv y j) <;>
    simp [blockOperator_apply, h]

theorem blockOperator_mul {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (A B : Operator (p.width i)) :
    p.blockOperator i (A * B) = p.blockOperator i A * p.blockOperator i B := by
  unfold blockOperator
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  let R := (j : {j : Fin p.blocks // j ≠ i}) → SQIR.Register (p.width j)
  simpa using Matrix.mul_kronecker_mul A B (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)

@[simp] theorem blockOperator_conjTranspose {n : Nat} (p : WirePartition n)
    (i : Fin p.blocks) (A : Operator (p.width i)) :
    (p.blockOperator i A).conjTranspose = p.blockOperator i A.conjTranspose := by
  simp [blockOperator, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- The pure product vector associated with the partition and its local factors. -/
def productVector {n : Nat} (p : WirePartition n)
    (vectors : (i : Fin p.blocks) → SQIR.Register (p.width i) → ℂ) :
    SQIR.Register n → ℂ :=
  fun x => ∏ i, vectors i (p.registerEquiv x i)

/-- A padded block operator acts on each fixed spectator slice by its local matrix. -/
theorem blockOperator_mulVec {n : Nat} (p : WirePartition n) (i : Fin p.blocks)
    (A : Operator (p.width i)) (ψ : SQIR.Register n → ℂ) (x : SQIR.Register n) :
    (p.blockOperator i A).mulVec ψ x =
      A.mulVec (fun y => ψ ((p.splitBlock i).symm (y, (p.splitBlock i x).2)))
        (p.splitBlock i x).1 := by
  unfold blockOperator
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.one_apply, Function.comp_def]

end WirePartition

/-- A separated constraint family, retaining arbitrary complex local operators. -/
structure SepSpec (n : Nat) where
  partition : WirePartition n
  constraints : (i : Fin partition.blocks) → List (Operator (partition.width i))

namespace SepSpec

/-- All padded local constraints on the original register, in block/row order. -/
def operators {n : Nat} (s : SepSpec n) : List (Operator n) :=
  (List.finRange s.partition.blocks).flatMap fun i =>
    (s.constraints i).map (s.partition.blockOperator i)

/-- Separated syntax denotes the conjunction of its actual padded local constraints. -/
theorem satisfiesAll_operators {n : Nat} (s : SepSpec n) (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll s.operators ψ ↔
      ∀ i, ∀ A ∈ s.constraints i, Satisfies (s.partition.blockOperator i A) ψ := by
  constructor
  · intro h i A hA
    apply h
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨A, hA, rfl⟩⟩
  · intro h B hB
    rcases List.mem_flatMap.mp hB with ⟨i, _, hB⟩
    rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
    exact h i A hA

end SepSpec
end HeisenbergLogic
