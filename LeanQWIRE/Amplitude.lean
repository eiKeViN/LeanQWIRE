/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Ancilla
public import ForPhyslib.QuantumInfo.Channels.Amplitude

/-! # Rectangular amplitude semantics

The pure linear fragment includes preparation and assertions as well as coherent unitaries.
It corresponds to the unitary and “isometry” fragments in QWIRE's `UnitarySemantics.v`.
Assertions are basis effects: their matrices need not preserve norm. The channel bridge uses
asserted semantics and holds on every input matrix, with no normalization assumption.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace LeanQWIRE

/-- Circuits with one amplitude operator: coherent gates, preparation, effects, and wiring. -/
inductive AmplitudeCircuit : Wire → Wire → Type where
  | id (w : Wire) : AmplitudeCircuit w w
  | unitary {w : Wire} (quantum : w.IsQuantum) (U : Matrix.unitaryGroup w.Basis ℂ) :
      AmplitudeCircuit w w
  | controlledUnitary {w : Wire} (gate : ControlledUnitary w) : AmplitudeCircuit w w
  | init (value : Bool) : AmplitudeCircuit .unit .qubit
  | assert (value : Bool) : AmplitudeCircuit .qubit .unit
  | relabel {a b : Wire} (route : WireIso a b) : AmplitudeCircuit a b
  | seq {a b c : Wire} (first : AmplitudeCircuit a b) (second : AmplitudeCircuit b c) :
      AmplitudeCircuit a c
  | par {a b c d : Wire} (left : AmplitudeCircuit a b) (right : AmplitudeCircuit c d) :
      AmplitudeCircuit (.tensor a c) (.tensor b d)

/-- Actual rectangular amplitude matrix, with outputs indexing rows and inputs indexing columns. -/
noncomputable def AmplitudeCircuit.amplitude : {a b : Wire} → AmplitudeCircuit a b →
    Matrix b.Basis a.Basis ℂ
  | _, _, .id _ => 1
  | _, _, .unitary _ U => U.val
  | _, _, .controlledUnitary u => u.matrix.val
  | _, _, .init b => Matrix.single b () 1
  | _, _, .assert b => (Matrix.single b () 1 : Matrix Bool Unit ℂ)ᴴ
  | _, _, .relabel r => MatrixMap.selectionMatrix r.basis.symm
  | _, _, .seq c d => d.amplitude * c.amplitude
  | _, _, .par c d => c.amplitude ⊗ₖ d.amplitude

/-- Lower the amplitude fragment to the complete circuit language. -/
def AmplitudeCircuit.lower : {a b : Wire} → AmplitudeCircuit a b → Circuit a b
  | _, _, .id w => .id w
  | _, _, .unitary h U => .gate (.unitary h U)
  | _, _, .controlledUnitary u => .gate (.controlledUnitary u)
  | _, _, .init b => .gate (.init b)
  | _, _, .assert b => .gate (.assert b)
  | _, _, .relabel r => .relabel r
  | _, _, .seq c d => .seq c.lower d.lower
  | _, _, .par c d => .par c.lower d.lower

/-- The asserted density semantics is conjugation by the circuit's amplitude operator. -/
theorem AmplitudeCircuit.lower_denote {a b : Wire} (c : AmplitudeCircuit a b) :
    c.lower.denote .asserted = MatrixMap.conj c.amplitude := by
  induction c with
  | id w =>
    change LinearMap.id = MatrixMap.conj (1 : Matrix w.Basis w.Basis ℂ)
    exact MatrixMap.congruence_one_eq_id.symm
  | unitary h U => rfl
  | controlledUnitary u => rfl
  | init b => exact MatrixMap.prepareBasis_eq_conj b
  | assert b =>
    change MatrixMap.submatrix ℂ (fun _ : Unit => b) = _
    rw [MatrixMap.submatrix_eq_conj, MatrixMap.selectionMatrix_basis]
    rfl
  | relabel r => exact MatrixMap.submatrix_eq_conj r.basis.symm
  | seq c d ih jh =>
    simp only [lower, Circuit.denote, ih, jh, MatrixMap.conj_comp, amplitude]
  | par c d ih jh =>
    simp only [lower, Circuit.denote, ih, jh, MatrixMap.conj_kron, amplitude]

/-- Pointwise form of the bridge, including unnormalized and off-diagonal inputs. -/
theorem AmplitudeCircuit.lower_denote_apply {a b : Wire} (c : AmplitudeCircuit a b)
    (ρ : Matrix a.Basis a.Basis ℂ) :
    c.lower.denote .asserted ρ = c.amplitude * ρ * c.amplitudeᴴ := by
  rw [c.lower_denote]
  rfl

/-- Without assertions, safe semantics has the same amplitude representation. -/
theorem AmplitudeCircuit.lower_denote_safe {a b : Wire} (c : AmplitudeCircuit a b)
    (h : c.lower.AssertionFree) : c.lower.denote .safe = MatrixMap.conj c.amplitude := by
  exact (Circuit.validAncilla_of_assertionFree c.lower h).trans c.lower_denote

/-- The source adjoint reverses composition and exchanges preparation with its basis effect. -/
def AmplitudeCircuit.dagger : {a b : Wire} → AmplitudeCircuit a b → AmplitudeCircuit b a
  | _, _, .id w => .id w
  | _, _, .unitary h U => .unitary h U⁻¹
  | _, _, .controlledUnitary u => .controlledUnitary u.dagger
  | _, _, .init b => .assert b
  | _, _, .assert b => .init b
  | _, _, .relabel r => .relabel r.symm
  | _, _, .seq c d => .seq d.dagger c.dagger
  | _, _, .par c d => .par c.dagger d.dagger

/-- Source adjoints are matrix adjoints even when input and output dimensions differ. -/
@[simp] theorem AmplitudeCircuit.amplitude_dagger {a b : Wire} (c : AmplitudeCircuit a b) :
    c.dagger.amplitude = c.amplitudeᴴ := by
  induction c with
  | id _ => simp [dagger, amplitude]
  | unitary h U => rfl
  | controlledUnitary u =>
    simp [dagger, amplitude, ControlledUnitary.matrix_dagger,
      Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
  | init b => rfl
  | assert b => simp [dagger, amplitude]
  | relabel r =>
    exact (MatrixMap.selectionMatrix_equiv_conjTranspose r.basis).symm
  | seq c d ih jh => simp only [dagger, amplitude, ih, jh, Matrix.conjTranspose_mul]
  | par c d ih jh => simp only [dagger, amplitude, ih, jh, Matrix.conjTranspose_kronecker]

/-- Applying the adjoint circuit uses the adjoint Kraus operator in asserted semantics. -/
theorem AmplitudeCircuit.dagger_lower_denote {a b : Wire} (c : AmplitudeCircuit a b) :
    c.dagger.lower.denote .asserted = MatrixMap.conj c.amplitudeᴴ := by
  rw [lower_denote, amplitude_dagger]

end LeanQWIRE
