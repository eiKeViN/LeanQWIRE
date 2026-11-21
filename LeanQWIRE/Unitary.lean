/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Equations

/-! # Unitary circuit fragment and syntactic reversal

Arbitrary verified unitaries and structural wiring compose into a reversible circuit. Reversal
inverts every unitary and structural map and reverses execution order; both cancellation laws
hold on every matrix, without state normalization assumptions.
-/

@[expose] public section

namespace LeanQWIRE

/-- A coherent fragment containing arbitrary quantum unitaries and typed structural wiring. -/
inductive UnitaryCircuit : Wire → Wire → Type where
  | id (w : Wire) : UnitaryCircuit w w
  | gate {w} (quantum : w.IsQuantum) (U : Matrix.unitaryGroup w.Basis ℂ) : UnitaryCircuit w w
  | bitControl {w} (quantum : w.IsQuantum) (U : Matrix.unitaryGroup w.Basis ℂ) :
      UnitaryCircuit (.tensor .bit w) (.tensor .bit w)
  | controlledUnitary {w} (gate : ControlledUnitary w) : UnitaryCircuit w w
  | relabel {a b} (e : WireIso a b) : UnitaryCircuit a b
  | seq {a b c} (first : UnitaryCircuit a b) (second : UnitaryCircuit b c) : UnitaryCircuit a c
  | par {a b c d} (left : UnitaryCircuit a b) (right : UnitaryCircuit c d) :
      UnitaryCircuit (.tensor a c) (.tensor b d)

def UnitaryCircuit.lower : {a b : Wire} → UnitaryCircuit a b → Circuit a b
  | _, _, .id w => .id w
  | _, _, .gate hw U => .gate (.unitary hw U)
  | _, _, .bitControl hw U => .gate (.bitControl hw U)
  | _, _, .controlledUnitary u => .gate (.controlledUnitary u)
  | _, _, .relabel e => .relabel e
  | _, _, .seq c d => .seq c.lower d.lower
  | _, _, .par c d => .par c.lower d.lower

/-- Invert unitary gates and routing, reversing sequential execution. -/
def UnitaryCircuit.dagger : {a b : Wire} → UnitaryCircuit a b → UnitaryCircuit b a
  | _, _, .id w => .id w
  | _, _, .gate hw U => .gate hw U⁻¹
  | _, _, .bitControl hw U => .bitControl hw U⁻¹
  | _, _, .controlledUnitary u => .controlledUnitary u.dagger
  | _, _, .relabel e => .relabel e.symm
  | _, _, .seq c d => .seq d.dagger c.dagger
  | _, _, .par c d => .par c.dagger d.dagger

theorem UnitaryCircuit.lower_assertionFree {a b} (c : UnitaryCircuit a b) :
    c.lower.AssertionFree := by
  induction c with
  | id | gate | bitControl | controlledUnitary | relabel => trivial
  | seq _ _ ih jh | par _ _ ih jh => exact ⟨ih, jh⟩

theorem UnitaryCircuit.lower_valid {a b} (c : UnitaryCircuit a b) : c.lower.ValidAncilla :=
  c.lower.validAncilla_of_assertionFree c.lower_assertionFree

/-- Computing and then uncomputing restores every matrix, including coherent correlations. -/
theorem UnitaryCircuit.dagger_left_inverse {a b} (c : UnitaryCircuit a b) (mode : Mode) :
    (c.dagger.lower.denote mode).comp (c.lower.denote mode) = LinearMap.id := by
  induction c with
  | id => rfl
  | gate hw U => exact unitary_inverse hw U mode
  | bitControl hw U =>
    simp only [dagger, lower, Circuit.denote, Gate.denote, MatrixMap.conj_comp]
    have h : (Qubit.booleanControllize U⁻¹).val * (Qubit.booleanControllize U).val = 1 := by
      change (Qubit.booleanControllize U⁻¹ * Qubit.booleanControllize U).val = _
      rw [← Qubit.booleanControllize_mul, inv_mul_cancel, Qubit.booleanControllize_one]
      rfl
    rw [h]
    exact MatrixMap.congruence_one_eq_id
  | controlledUnitary u =>
    simp only [dagger, lower, Circuit.denote, Gate.denote, MatrixMap.conj_comp,
      ControlledUnitary.matrix_dagger]
    have h : (u.matrix⁻¹).val * u.matrix.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel u.matrix)
    rw [h]
    exact MatrixMap.congruence_one_eq_id
  | relabel e =>
    ext ρ i j
    simp [dagger, lower, Circuit.denote, WireIso.basis, MatrixMap.submatrix]
  | seq c d ih jh =>
    change ((c.dagger.lower.denote mode).comp (d.dagger.lower.denote mode)).comp
      ((d.lower.denote mode).comp (c.lower.denote mode)) = _
    calc
      _ = (c.dagger.lower.denote mode).comp
          (((d.dagger.lower.denote mode).comp (d.lower.denote mode)).comp
            (c.lower.denote mode)) := by ext ρ i j; rfl
      _ = LinearMap.id := by rw [jh]; exact ih
  | par c d ih jh =>
    simp only [dagger, lower, Circuit.denote]
    rw [← MatrixMap.kron_comp_distrib, ih, jh]
    exact MatrixMap.kron_id_id

/-- The same syntactic inverse also cancels in the opposite order. -/
theorem UnitaryCircuit.dagger_right_inverse {a b} (c : UnitaryCircuit a b) (mode : Mode) :
    (c.lower.denote mode).comp (c.dagger.lower.denote mode) = LinearMap.id := by
  induction c with
  | id => rfl
  | gate hw U =>
    simpa only [dagger, lower, Circuit.denote, inv_inv] using unitary_inverse hw U⁻¹ mode
  | bitControl hw U =>
    simp only [dagger, lower, Circuit.denote, Gate.denote, MatrixMap.conj_comp]
    have h : (Qubit.booleanControllize U).val * (Qubit.booleanControllize U⁻¹).val = 1 := by
      change (Qubit.booleanControllize U * Qubit.booleanControllize U⁻¹).val = _
      rw [← Qubit.booleanControllize_mul, mul_inv_cancel, Qubit.booleanControllize_one]
      rfl
    rw [h]
    exact MatrixMap.congruence_one_eq_id
  | controlledUnitary u =>
    simp only [dagger, lower, Circuit.denote, Gate.denote, MatrixMap.conj_comp,
      ControlledUnitary.matrix_dagger]
    have h : u.matrix.val * (u.matrix⁻¹).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel u.matrix)
    rw [h]
    exact MatrixMap.congruence_one_eq_id
  | relabel e =>
    ext ρ i j
    simp [dagger, lower, Circuit.denote, WireIso.basis, MatrixMap.submatrix]
  | seq c d ih jh =>
    change ((d.lower.denote mode).comp (c.lower.denote mode)).comp
      ((c.dagger.lower.denote mode).comp (d.dagger.lower.denote mode)) = _
    calc
      _ = (d.lower.denote mode).comp
          (((c.lower.denote mode).comp (c.dagger.lower.denote mode)).comp
            (d.dagger.lower.denote mode)) := by ext ρ i j; rfl
      _ = LinearMap.id := by rw [ih]; exact jh
  | par c d ih jh =>
    simp only [dagger, lower, Circuit.denote]
    rw [← MatrixMap.kron_comp_distrib, ih, jh]
    exact MatrixMap.kron_id_id

end LeanQWIRE
