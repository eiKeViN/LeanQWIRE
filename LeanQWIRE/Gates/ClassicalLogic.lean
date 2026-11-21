/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Gates.Basic
public import ForPhyslib.QuantumInfo.Channels.SourcePreservation

/-! # Destructive classical logic on quantum inputs

These are the actual `CL_AND`, `CL_XOR` and `CL_OR` circuits of QWIRE's `HOASLib.v`.
Their contracts cover correlated inputs and all matrix coherences. XOR discards its control after
CNOT, so coherences of the surviving target can remain. AND and OR use a fresh target and discard
both source qubits, producing a diagonal Boolean result.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace LeanQWIRE.Gates

/-- Measure a qubit and discard its classical outcome. -/
def discardQ : Circuit .qubit .unit :=
  (Circuit.gate .measure).seq (.gate .discard)

theorem discardQ_denote (mode : Mode) :
    discardQ.denote mode = (MatrixMap.traceToUnit : MatrixMap Bool Unit ℂ) :=
  MatrixMap.traceToUnit_comp_measureBasis

/-- Discard both quantum inputs, including the measurement required by QWIRE's primitive syntax. -/
def discardPair : Circuit (.tensor .qubit .qubit) .unit :=
  (discardQ.par discardQ).seq (.relabel (.unitLeft .unit))

theorem discardPair_denote (mode : Mode) :
    discardPair.denote mode = (MatrixMap.traceToUnit : MatrixMap (Bool × Bool) Unit ℂ) := by
  ext ρ i j
  cases i
  cases j
  change ((discardQ.denote mode).kron (discardQ.denote mode)) ρ ((), ()) ((), ()) = _
  rw [discardQ_denote, MatrixMap.kron_def]
  simp [MatrixMap.traceToUnit_apply, Matrix.trace, Matrix.single, Fintype.sum_prod_type]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

/-- Destructive XOR: CNOT followed by measurement/discard of the control. -/
def CL_XOR : Circuit (.tensor .qubit .qubit) .qubit :=
  cnot.seq ((discardQ.par (.id .qubit)).seq (.relabel (.unitLeft .qubit)))

/-- Attach the fresh zero target used by the destructive AND circuit. -/
def andInput : Circuit (.tensor .qubit .qubit)
    (.tensor (.tensor .qubit .qubit) .qubit) :=
  (Circuit.relabel (.symm (.unitRight (.tensor .qubit .qubit)))).seq
    ((Circuit.id (.tensor .qubit .qubit)).par (.gate (.init false)))

/-- Destructive AND: allocate zero, apply Toffoli, and measure/discard both controls. -/
def CL_AND : Circuit (.tensor .qubit .qubit) .qubit :=
  andInput.seq (toffoli.seq
    ((discardPair.par (.id .qubit)).seq (.relabel (.unitLeft .qubit))))

/-- Destructive OR is De Morgan's circuit, using X on both sources and on the AND target. -/
def CL_OR : Circuit (.tensor .qubit .qubit) .qubit :=
  ((circuit X).par (circuit X)).seq (CL_AND.seq (circuit X))

theorem CL_XOR_assertionFree : CL_XOR.AssertionFree := by trivial
theorem CL_AND_assertionFree : CL_AND.AssertionFree := by trivial
theorem CL_OR_assertionFree : CL_OR.AssertionFree := by trivial

/-- The two control-diagonal blocks contribute independently; target coherences are retained. -/
theorem CL_XOR_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool) :
    CL_XOR.denote mode ρ i j =
      ρ (false, i) (false, j) + ρ (true, !i) (true, !j) := by
  change ((discardQ.denote mode).kron (LinearMap.id : MatrixMap Bool Bool ℂ))
    (ρ.submatrix cnotPerm.symm cnotPerm.symm) ((), i) ((), j) = _
  rw [discardQ_denote, MatrixMap.traceToUnit_kron_id_apply]
  cases i <;> cases j <;> simp [cnotPerm] <;> ring

/-- The attached target is zero in both row and column, without disturbing any input coherence. -/
theorem andInput_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : (Bool × Bool) × Bool) :
    andInput.denote mode ρ i j =
      if i.2 = false ∧ j.2 = false then ρ i.1 j.1 else 0 := by
  change (MatrixMap.kron (LinearMap.id : MatrixMap (Bool × Bool) (Bool × Bool) ℂ)
    (MatrixMap.prepareBasis false)
      (ρ.submatrix (fun p : (Bool × Bool) × Unit => p.1)
        (fun p : (Bool × Bool) × Unit => p.1))) i j = _
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  rw [MatrixMap.id_kron_prepareBasis_apply]
  rfl

/-- AND includes every joint input population; no independence or diagonal-input hypothesis is
needed. Discarding both sources erases all output coherences. -/
theorem CL_AND_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool) :
    CL_AND.denote mode ρ i j =
      ∑ a : Bool, ∑ b : Bool,
        if i = (a && b) ∧ j = (a && b) then ρ (a, b) (a, b) else 0 := by
  let E : MatrixMap (Bool × Bool) ((Bool × Bool) × Bool) ℂ := andInput.denote mode
  have hE (σ : Matrix (Bool × Bool) (Bool × Bool) ℂ) (u v : (Bool × Bool) × Bool) :
      E σ u v = if u.2 = false ∧ v.2 = false then σ u.1 v.1 else 0 :=
    andInput_correct mode σ u v
  change ((discardPair.denote mode).kron (LinearMap.id : MatrixMap Bool Bool ℂ))
    ((E ρ).submatrix toffoliPerm.symm toffoliPerm.symm) ((), i) ((), j) = _
  rw [discardPair_denote, MatrixMap.traceToUnit_kron_id_apply]
  simp only [Matrix.submatrix_apply, hE]
  cases i <;> cases j <;> simp [toffoliPerm, Fintype.sum_prod_type]

private theorem X_submatrix (mode : Mode) :
    (circuit X).denote mode = MatrixMap.submatrix ℂ Bool.not := by
  ext ρ i j
  change Matrix Bool Bool ℂ at ρ
  change Bool at i j
  cases i <;> cases j <;>
    simp [circuit, X, fromQubit, Qubit.X, finTwoEquiv, Circuit.denote, Gate.denote,
      MatrixMap.conj, MatrixMap.submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- De Morgan's circuit maps the complete correlated population distribution through Boolean OR. -/
theorem CL_OR_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool) :
    CL_OR.denote mode ρ i j =
      ∑ a : Bool, ∑ b : Bool,
        if i = (a || b) ∧ j = (a || b) then ρ (a, b) (a, b) else 0 := by
  have hXX : ((circuit X).par (circuit X)).denote mode =
      MatrixMap.submatrix ℂ (fun p : Bool × Bool => (!p.1, !p.2)) := by
    change ((circuit X).denote mode).kron ((circuit X).denote mode) = _
    rw [X_submatrix, MatrixMap.submatrix_kron_submatrix]
    rfl
  change (circuit X).denote mode
    (CL_AND.denote mode (((circuit X).par (circuit X)).denote mode ρ)) i j = _
  rw [X_submatrix, hXX]
  change CL_AND.denote mode
    (ρ.submatrix (fun p : Bool × Bool => (!p.1, !p.2))
      (fun p : Bool × Bool => (!p.1, !p.2))) (!i) (!j) = _
  rw [CL_AND_correct]
  cases i <;> cases j <;> simp
  ring

/-- The destructive XOR circuit realizes the complete Boolean XOR truth table. -/
theorem CL_XOR_basis (a b : Bool) (mode : Mode) :
    (CL_XOR.denote mode).comp (MatrixMap.prepareBasis (a, b)) =
      MatrixMap.prepareBasis (a ^^ b) := by
  ext ρ i j
  change CL_XOR.denote mode (MatrixMap.prepareBasis (a, b) ρ) i j = _
  rw [CL_XOR_correct]
  cases a <;> cases b <;> cases i <;> cases j <;> simp

/-- The destructive AND circuit realizes the complete Boolean AND truth table. -/
theorem CL_AND_basis (a b : Bool) (mode : Mode) :
    (CL_AND.denote mode).comp (MatrixMap.prepareBasis (a, b)) =
      MatrixMap.prepareBasis (a && b) := by
  ext ρ i j
  change CL_AND.denote mode (MatrixMap.prepareBasis (a, b) ρ) i j = _
  rw [CL_AND_correct]
  cases a <;> cases b <;> cases i <;> cases j <;> simp

/-- The destructive OR circuit realizes the complete Boolean OR truth table. -/
theorem CL_OR_basis (a b : Bool) (mode : Mode) :
    (CL_OR.denote mode).comp (MatrixMap.prepareBasis (a, b)) =
      MatrixMap.prepareBasis (a || b) := by
  ext ρ i j
  change CL_OR.denote mode (MatrixMap.prepareBasis (a, b) ρ) i j = _
  rw [CL_OR_correct]
  cases a <;> cases b <;> cases i <;> cases j <;> simp

end LeanQWIRE.Gates
