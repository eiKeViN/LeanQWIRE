/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Pauli.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.List.OfFn

/-! # Multiqubit Pauli strings

A string labels each actual SQIR coordinate by I, X, Y or Z. Its exact interpretation is the
coordinate-ordered product of the existing tensor-local matrices. The order is explicit;
different coordinates commute. Width zero denotes the scalar identity on the vacuum basis.
-/

@[expose] public section

namespace HeisenbergLogic

/-- One Pauli symbol for every coordinate of a fixed-width SQIR register. -/
abbrev PauliString (n : Nat) := Fin n → Pauli

namespace PauliString

/-- A Pauli string interpreted using the existing local tensor embedding. -/
def unitary {n : Nat} (p : PauliString n) : Matrix.unitaryGroup (SQIR.Register n) ℂ :=
  (List.ofFn (fun q => Pauli.at q (p q))).prod

/-- The exact amplitude matrix of a Pauli string. -/
def matrix {n : Nat} (p : PauliString n) : Operator n := (unitary p).val

/-- The string containing only identities. -/
def identity (n : Nat) : PauliString n := fun _ => .i

/-- A single nonidentity-capable coordinate, with identity spectators. -/
def single {n : Nat} (q : Fin n) (p : Pauli) : PauliString n :=
  Function.update (identity n) q p

@[simp] theorem unitary_identity (n : Nat) : unitary (identity n) = 1 := by
  simp [unitary, identity]

@[simp] theorem matrix_identity (n : Nat) : matrix (identity n) = 1 := by
  simp [matrix]

/-- The empty tensor string is the identity, rather than a zero-width typing exception. -/
@[simp] theorem unitary_zero (p : PauliString 0) : unitary p = 1 := rfl

@[simp] theorem matrix_zero (p : PauliString 0) : matrix p = 1 := rfl

private theorem prod_ofFn_single {M : Type*} [Monoid M] (n : Nat) (q : Fin n) (a : M) :
    (List.ofFn (fun r : Fin n => if r = q then a else 1)).prod = a := by
  induction n with
  | zero => exact Fin.elim0 q
  | succ n ih =>
    refine Fin.cases ?_ (fun q => ?_) q
    · simp [List.ofFn_succ]
    · simpa [List.ofFn_succ, (Fin.succ_ne_zero q).symm] using ih q

/-- A singleton string agrees with the actual local tensor matrix, including spectators. -/
@[simp] theorem unitary_single {n : Nat} (q : Fin n) (p : Pauli) :
    unitary (single q p) = Pauli.at q p := by
  have hlocal : (fun r : Fin n => Pauli.at r (single q p r)) =
      (fun r => if r = q then Pauli.at q p else 1) := by
    funext r
    by_cases h : r = q
    · subst r
      simp [single]
    · simp [single, identity, h]
  unfold unitary
  rw [hlocal, prod_ofFn_single]

@[simp] theorem matrix_single {n : Nat} (q : Fin n) (p : Pauli) :
    matrix (single q p) = (Pauli.at q p).val := by
  simp [matrix]

/-- Every interpreted Pauli string is unitary on the entire register. -/
theorem matrix_mem_unitary {n : Nat} (p : PauliString n) :
    matrix p ∈ Matrix.unitaryGroup (SQIR.Register n) ℂ := (unitary p).property

/-- Distinct tensor factors commute, so a Pauli string is its own inverse. -/
@[simp] theorem unitary_inv {n : Nat} (p : PauliString n) :
    (unitary p)⁻¹ = unitary p := by
  have hc : (List.ofFn (fun q => Pauli.at q (p q))).Pairwise Commute := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact Pauli.at_commute (ne_of_lt hij) _ _
  unfold unitary
  rw [List.prod_inv_reverse]
  simp only [List.map_ofFn, Function.comp_def, Pauli.at_inv]
  exact ((List.reverse_perm _).symm.prod_eq' hc).symm

/-- Every full-register Pauli string squares exactly to the identity. -/
@[simp] theorem unitary_sq {n : Nat} (p : PauliString n) :
    unitary p * unitary p = 1 := by
  calc
    unitary p * unitary p = (unitary p)⁻¹ * unitary p := by rw [unitary_inv]
    _ = 1 := inv_mul_cancel _

@[simp] theorem matrix_sq {n : Nat} (p : PauliString n) : matrix p * matrix p = 1 := by
  change (unitary p * unitary p).val = 1
  rw [unitary_sq]
  rfl

/-- A Pauli string is a Hermitian observable, with no quotient by scalar phase. -/
@[simp] theorem matrix_conjTranspose {n : Nat} (p : PauliString n) :
    (matrix p).conjTranspose = matrix p := by
  change ((unitary p)⁻¹).val = (unitary p).val
  rw [unitary_inv]

end PauliString
end HeisenbergLogic
