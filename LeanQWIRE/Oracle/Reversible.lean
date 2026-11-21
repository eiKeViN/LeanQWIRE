/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Primitives

/-! # Typed elementary reversible circuits

This syntax retains local NOT, CNOT and Toffoli gates and structural wire routing.
Only those fixed-arity local gates become permutation primitives in `Circuit`.
-/

@[expose] public section

namespace LeanQWIRE.Oracle

/-- Elementary reversible circuits with explicit typed routing and parallel composition. -/
inductive Reversible : Wire → Wire → Type where
  | id (w : Wire) : Reversible w w
  | not : Reversible .qubit .qubit
  | cnot : Reversible (.tensor .qubit .qubit) (.tensor .qubit .qubit)
  | toffoli : Reversible (.tensor (.tensor .qubit .qubit) .qubit)
      (.tensor (.tensor .qubit .qubit) .qubit)
  | relabel {a b : Wire} (route : WireIso a b) : Reversible a b
  | seq {a b c : Wire} (first : Reversible a b) (second : Reversible b c) :
      Reversible a c
  | par {a b c d : Wire} (left : Reversible a b) (right : Reversible c d) :
      Reversible (.tensor a c) (.tensor b d)

/-- The exact computational-basis bijection calculated by a reversible circuit. -/
def Reversible.basis : {a b : Wire} → Reversible a b → (a.Basis ≃ b.Basis)
  | _, _, .id _ => Equiv.refl _
  | _, _, .not => notPerm
  | _, _, .cnot => cnotPerm
  | _, _, .toffoli => toffoliPerm
  | _, _, .relabel route => route.basis
  | _, _, .seq c d => c.basis.trans d.basis
  | _, _, .par c d => Equiv.prodCongr c.basis d.basis

/-- Reverse the gate order and every structural route; the local gates are involutions. -/
def Reversible.dagger : {a b : Wire} → Reversible a b → Reversible b a
  | _, _, .id w => .id w
  | _, _, .not => .not
  | _, _, .cnot => .cnot
  | _, _, .toffoli => .toffoli
  | _, _, .relabel route => .relabel route.symm
  | _, _, .seq c d => .seq d.dagger c.dagger
  | _, _, .par c d => .par c.dagger d.dagger

/-- Syntactic reversal implements the inverse basis bijection. -/
@[simp] theorem Reversible.basis_dagger {a b : Wire} (c : Reversible a b) :
    c.dagger.basis = c.basis.symm := by
  induction c with
  | id _ | not | cnot | toffoli | relabel _ => rfl
  | seq c d ih jh =>
    change d.dagger.basis.trans c.dagger.basis = (c.basis.trans d.basis).symm
    rw [ih, jh]
    rfl
  | par c d ih jh =>
    change Equiv.prodCongr c.dagger.basis d.dagger.basis =
      (Equiv.prodCongr c.basis d.basis).symm
    rw [ih, jh]
    rfl

@[simp] theorem Reversible.dagger_basis_apply {a b : Wire} (c : Reversible a b)
    (x : a.Basis) : c.dagger.basis (c.basis x) = x := by
  rw [basis_dagger, Equiv.symm_apply_apply]

/-- Lower each elementary gate at its own arity, retaining all routing in the syntax. -/
def Reversible.toCircuit : {a b : Wire} → Reversible a b → Circuit a b
  | _, _, .id w => .id w
  | _, _, .not => .gate (.permute trivial notPerm)
  | _, _, .cnot => .gate (.permute ⟨trivial, trivial⟩ cnotPerm)
  | _, _, .toffoli => .gate (.permute ⟨⟨trivial, trivial⟩, trivial⟩ toffoliPerm)
  | _, _, .relabel route => .relabel route
  | _, _, .seq c d => .seq c.toCircuit d.toCircuit
  | _, _, .par c d => .par c.toCircuit d.toCircuit

/-- Every lowered reversible circuit is free of ancilla assertions. -/
theorem Reversible.toCircuit_assertionFree {a b : Wire} (c : Reversible a b) :
    c.toCircuit.AssertionFree := by
  induction c with
  | id _ | not | cnot | toffoli | relabel _ => trivial
  | seq c d ih jh | par c d ih jh => exact ⟨ih, jh⟩

/-- Full density-matrix correctness of the local-gate lowering. -/
theorem Reversible.toCircuit_denote {a b : Wire} (c : Reversible a b) (mode : Mode) :
    c.toCircuit.denote mode = MatrixMap.submatrix ℂ c.basis.symm := by
  induction c with
  | id _ => ext ρ i j; rfl
  | not | cnot | toffoli | relabel _ => rfl
  | seq c d ih jh =>
    simp only [toCircuit, Circuit.denote, ih, jh, MatrixMap.submatrix_comp]
    rfl
  | par c d ih jh =>
    simp only [toCircuit, Circuit.denote, ih, jh, MatrixMap.submatrix_kron_submatrix]
    rfl

/-- Count elementary gates, independently of structural routing. -/
def Reversible.gateCount : {a b : Wire} → Reversible a b → ℕ
  | _, _, .id _ | _, _, .relabel _ => 0
  | _, _, .not | _, _, .cnot | _, _, .toffoli => 1
  | _, _, .seq c d | _, _, .par c d => c.gateCount + d.gateCount

@[simp] theorem Reversible.gateCount_dagger {a b : Wire} (c : Reversible a b) :
    c.dagger.gateCount = c.gateCount := by
  induction c with
  | id _ | not | cnot | toffoli | relabel _ => rfl
  | seq c d ih jh => simp [dagger, gateCount, ih, jh, Nat.add_comm]
  | par c d ih jh => simp [dagger, gateCount, ih, jh]

end LeanQWIRE.Oracle
