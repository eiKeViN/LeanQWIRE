/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Circuit
public import ForPhyslib.QuantumInfo.Channels.Classical
public import Mathlib.Logic.Equiv.Bool

/-! # Classical wire soundness

A mixed classical/quantum block may have quantum coherences and arbitrary correlations, but
has no coherence between distinct values of any classical wire. Typed circuits preserve this
entrywise invariant in both interpretations of ancilla assertions.
-/

@[expose] public section

namespace LeanQWIRE

/-- Two basis labels match when every classical coordinate agrees; quantum labels are ignored. -/
def Wire.ClassicalMatch : (w : Wire) → w.Basis → w.Basis → Prop
  | .unit, _, _ => True
  | .bit, i, j => i = j
  | .qubit, _, _ => True
  | .tensor a b, i, j => a.ClassicalMatch i.1 j.1 ∧ b.ClassicalMatch i.2 j.2

/-- A block matrix is classical in its classical wires, while quantum coordinates are unrestricted. -/
abbrev Wire.IsClassical (w : Wire) (ρ : Matrix w.Basis w.Basis ℂ) : Prop :=
  Matrix.IsSupportedBy w.ClassicalMatch ρ

theorem Wire.classicalMatch_refl (w : Wire) (i : w.Basis) : w.ClassicalMatch i i := by
  induction w with
  | unit | qubit => trivial
  | bit => rfl
  | tensor a b iha ihb => exact ⟨iha i.1, ihb i.2⟩

theorem Wire.classicalMatch_symm (w : Wire) :
    ∀ ⦃i j : w.Basis⦄, w.ClassicalMatch i j → w.ClassicalMatch j i := by
  induction w with
  | unit | qubit => intro _ _ _; trivial
  | bit => intro i j h; exact h.symm
  | tensor a b iha ihb => exact fun _ _ h => ⟨iha h.1, ihb h.2⟩

theorem Wire.classicalMatch_trans (w : Wire) :
    ∀ ⦃i j k : w.Basis⦄, w.ClassicalMatch i j → w.ClassicalMatch j k →
      w.ClassicalMatch i k := by
  induction w with
  | unit | qubit => intro _ _ _ _ _; trivial
  | bit => intro i j k h h'; exact h.trans h'
  | tensor a b iha ihb => exact fun _ _ _ h k => ⟨iha h.1 k.1, ihb h.2 k.2⟩

/-- Purely quantum blocks impose no classical-coordinate restriction. -/
theorem Wire.classicalMatch_of_isQuantum {w : Wire} (hw : w.IsQuantum)
    (i j : w.Basis) : w.ClassicalMatch i j := by
  induction w with
  | unit => trivial
  | bit => exact hw.elim
  | qubit => trivial
  | tensor a b iha ihb => exact ⟨iha hw.1 i.1 j.1, ihb hw.2 i.2 j.2⟩

/-- Every matrix on a purely quantum shape satisfies classical wire compatibility. -/
theorem Wire.isClassical_of_isQuantum {w : Wire} (hw : w.IsQuantum)
    (ρ : Matrix w.Basis w.Basis ℂ) : w.IsClassical ρ := by
  intro i j hij
  exact (hij (w.classicalMatch_of_isQuantum hw i j)).elim

/-- Structural wiring preserves all classical labels, even through reassociation and unit wires. -/
theorem WireIso.classicalMatch_iff {a b : Wire} (e : WireIso a b) (i j : a.Basis) :
    b.ClassicalMatch (e.basis i) (e.basis j) ↔ a.ClassicalMatch i j := by
  induction e with
  | id w => rfl
  | symm e ih =>
    simpa only [basis, Equiv.apply_symm_apply] using
      (ih (e.basis.symm i) (e.basis.symm j)).symm
  | trans e f ihe ihf =>
    simpa only [basis, Equiv.trans_apply] using
      (ihf (e.basis i) (e.basis j)).trans (ihe i j)
  | tensor e f ihe ihf =>
    simpa only [basis, Equiv.prodCongr_apply, Wire.ClassicalMatch, Prod.map_fst, Prod.map_snd] using
      and_congr (ihe i.1 j.1) (ihf i.2 j.2)
  | swap a b => simp [basis, Wire.ClassicalMatch, and_comm]
  | assoc a b c => simp [basis, Wire.ClassicalMatch, and_assoc]
  | unitLeft a => simp [basis, Wire.ClassicalMatch]
  | unitRight a => simp [basis, Wire.ClassicalMatch]

/-- Recursive coherent controls never change any classical coordinate. -/
theorem ControlledUnitary.matrix_isSupported {w : Wire} (u : ControlledUnitary w) :
    Matrix.IsSupportedBy w.ClassicalMatch u.matrix.val := by
  induction u with
  | qubit U => intro _ _ h; exact (h trivial).elim
  | @ctrl w u ih =>
    rintro ⟨a, i⟩ ⟨b, j⟩ hij
    cases a <;> cases b
    · change (1 : Matrix w.Basis w.Basis ℂ) i j = 0
      exact Matrix.isSupportedBy_one (Wire.classicalMatch_refl w) i j
        (fun h => hij ⟨trivial, h⟩)
    · rfl
    · rfl
    · exact ih i j (fun h => hij ⟨trivial, h⟩)
  | @bitCtrl w u ih =>
    rintro ⟨a, i⟩ ⟨b, j⟩ hij
    cases a <;> cases b
    · change (1 : Matrix w.Basis w.Basis ℂ) i j = 0
      exact Matrix.isSupportedBy_one (Wire.classicalMatch_refl w) i j
        (fun h => hij ⟨rfl, h⟩)
    · rfl
    · rfl
    · exact ih i j (fun h => hij ⟨rfl, h⟩)

/-- Every primitive gate respects the classical/quantum distinction in its result type. -/
theorem Gate.denote_isClassical {a b : Wire} (g : Gate a b) (mode : Mode)
    {ρ : Matrix a.Basis a.Basis ℂ} (hρ : a.IsClassical ρ) :
    b.IsClassical (g.denote mode ρ) := by
  cases g with
  | unitary hw U => exact Wire.isClassical_of_isQuantum hw _
  | permute hw e => exact Wire.isClassical_of_isQuantum hw _
  | @bitControl w hw U =>
    have h01 (x y : w.Basis) : ρ (false, x) (true, y) = 0 :=
      hρ _ _ (fun h => Bool.false_ne_true h.1)
    have h10 (x y : w.Basis) : ρ (true, x) (false, y) = 0 :=
      hρ _ _ (fun h => Bool.false_ne_true h.1.symm)
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    have hne : i ≠ j := by
      intro h
      exact hij ⟨h, Wire.classicalMatch_of_isQuantum hw x y⟩
    change MatrixMap.conj (Qubit.booleanControllize U).val ρ (i, x) (j, y) = 0
    cases i <;> cases j
    · exact (hne rfl).elim
    · simp [MatrixMap.conj, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.conjTranspose_apply, h01]
    · simp [MatrixMap.conj, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.conjTranspose_apply, h10]
    · exact (hne rfl).elim
  | controlledUnitary u =>
    exact (u.matrix_isSupported.mul hρ (Wire.classicalMatch_trans _)).mul
      (u.matrix_isSupported.conjTranspose (Wire.classicalMatch_symm _))
      (Wire.classicalMatch_trans _)
  | init value => exact Wire.isClassical_of_isQuantum (w := .qubit) trivial _
  | new value =>
    intro i j hij
    change i ≠ j at hij
    change MatrixMap.prepareBasis value ρ i j = 0
    rw [MatrixMap.prepareBasis_apply]
    split_ifs with h
    · exact (hij (h.1.trans h.2.symm)).elim
    · rfl
  | notBit =>
    intro i j hij
    change i ≠ j at hij
    change ρ (!i) (!j) = 0
    exact hρ _ _ (Equiv.boolNot.injective.ne hij)
  | measure =>
    intro i j hij
    change i ≠ j at hij
    change MatrixMap.measureBasis ρ i j = 0
    simp only [MatrixMap.measureBasis, LinearMap.sum_apply, Matrix.sum_apply,
      LinearMap.comp_apply]
    apply Finset.sum_eq_zero
    intro value _
    rw [MatrixMap.prepareBasis_apply]
    split_ifs with h
    · exact (hij (h.1.trans h.2.symm)).elim
    · rfl
  | discard => exact Wire.isClassical_of_isQuantum (w := .unit) trivial _
  | assert value => exact Wire.isClassical_of_isQuantum (w := .unit) trivial _

/-- The type system ensures that classical wires never acquire quantum coherences.
This theorem includes correlated mixed inputs, arbitrary quantum gates, structural wiring,
parallel composition, and unnormalized dynamic branches. -/
theorem Circuit.denote_isClassical {a b : Wire} (c : Circuit a b) (mode : Mode)
    {ρ : Matrix a.Basis a.Basis ℂ} (hρ : a.IsClassical ρ) :
    b.IsClassical (c.denote mode ρ) := by
  induction c with
  | id w => exact hρ
  | relabel e =>
    intro i j hij
    apply hρ (e.basis.symm i) (e.basis.symm j)
    intro h
    apply hij
    exact (e.symm.classicalMatch_iff i j).mp h
  | gate g => exact g.denote_isClassical mode hρ
  | seq c d ihc ihd => exact ihd (ihc hρ)
  | par c d ihc ihd =>
    exact MatrixMap.preservesSupport_kron (fun _ => ihc) (fun _ => ihd) ρ hρ
  | @lift a b c d ihc ihd =>
    have hselect (value : Bool) : a.IsClassical
        ((MatrixMap.submatrix ℂ (fun x => (value, x))) ρ) := by
      intro i j hij
      exact hρ (value, i) (value, j) (fun h => hij h.2)
    exact (ihc (hselect false)).add (ihd (hselect true))

end LeanQWIRE
