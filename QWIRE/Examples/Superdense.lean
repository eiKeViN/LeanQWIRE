/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Examples.HOASExamples.Basic
public import QWIRE.Contexts.Gates.Control
public import QWIRE.Denotation.Classical

/-! # Superdense coding

Two classical bits control X and Z on one half of a Bell pair. The receiver decodes with CNOT
and Hadamard, then measures both qubits. The resulting channel dephases arbitrary input matrices
and is the identity on matrices compatible with its classical input type.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace QWIRE.Examples

/-- Consume a classical label while retaining the neighboring quantum block. -/
def denseEraseControl : Circuit (.tensor .bit .qubit) .qubit :=
  ((Circuit.gate .discard).par (.id .qubit)).seq (.relabel (.unitLeft .qubit))

/-- A retained classical control followed by ordinary disposal of its label. -/
def denseControlled (U : Matrix.unitaryGroup Bool ℂ) :
    Circuit (.tensor .bit .qubit) .qubit :=
  (Gates.classicalControl (.id .qubit) (Gates.circuit U)).seq denseEraseControl

set_option maxHeartbeats 1000000 in
/-- Disposing the retained control gives exactly the two unnormalized dynamic branches. -/
theorem denseControlled_denote (U : Matrix.unitaryGroup Bool ℂ) (mode : Mode) :
    (denseControlled U).denote mode =
      (Circuit.lift (.id .qubit) (Gates.circuit U)).denote mode := by
  ext ρ i j
  cases i <;> cases j <;>
    simp [denseControlled, denseEraseControl, Gates.classicalControl, Gates.circuit,
      Circuit.denote, Gate.denote, WireIso.basis, MatrixMap.kron_def,
      MatrixMap.conj, MatrixMap.submatrix, Matrix.submatrix_apply, Matrix.single,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace,
      Function.comp_apply, LinearMap.comp_apply, Finset.filter_eq'] <;>
    ring

/-- Apply X under the second message bit, then Z under the first message bit. -/
def denseEncoder : Circuit (.tensor .bit (.tensor .bit .qubit)) .qubit :=
  ((Circuit.id .bit).par (denseControlled Gates.X)).seq (denseControlled Gates.Z)

set_option maxHeartbeats 1000000 in
/-- The encoder sums the four classical branches, preserving each branch's quantum coherences. -/
theorem denseEncoder_correct (mode : Mode)
    (ρ : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ) (i j : Bool) :
    denseEncoder.denote mode ρ i j =
      ρ (false, false, i) (false, false, j) +
      ρ (false, true, !i) (false, true, !j) +
      (if i = j then (1 : ℂ) else -1) *
        (ρ (true, false, i) (true, false, j) +
          ρ (true, true, !i) (true, true, !j)) := by
  cases i <;> cases j <;>
    simp [denseEncoder, Circuit.denote, denseControlled_denote,
      Gates.circuit, Gates.X, Gates.Z, Gates.fromQubit, Qubit.X, Qubit.Z,
      Gate.denote, MatrixMap.kron_def, MatrixMap.conj, MatrixMap.submatrix,
      Matrix.submatrix_apply, Matrix.single, Matrix.mul_apply,
      Matrix.conjTranspose_apply, finTwoEquiv, Fintype.sum_prod_type,
      LinearMap.comp_apply] <;> ring

/-- Attach the shared Bell pair to the two classical input bits. -/
noncomputable def denseWithBell : Circuit (.tensor .bit .bit)
    (.tensor (.tensor .bit .bit) (.tensor .qubit .qubit)) :=
  (Circuit.relabel (.symm (.unitRight (.tensor .bit .bit)))).seq
    ((Circuit.id (.tensor .bit .bit)).par bell)

/-- Encoding acts on the transmitted Bell half; the other half remains with the receiver. -/
noncomputable def denseEncoded : Circuit (.tensor .bit .bit) (.tensor .qubit .qubit) :=
  denseWithBell.seq
    ((Circuit.relabel (.symm (.assoc (.tensor .bit .bit) .qubit .qubit))).seq
      (((Circuit.relabel (.assoc .bit .bit .qubit)).par (.id .qubit)).seq
        (denseEncoder.par (.id .qubit))))

/-- The receiver's coherent decoder. -/
noncomputable def denseDecoder : Circuit (.tensor .qubit .qubit) (.tensor .qubit .qubit) :=
  Gates.cnot.seq ((Gates.circuit Gates.H).par (.id .qubit))

/-- Superdense coding includes Bell preparation, message encoding, decoding and measurement. -/
noncomputable def superdense : Circuit (.tensor .bit .bit) (.tensor .bit .bit) :=
  denseEncoded.seq
    (denseDecoder.seq ((Circuit.gate .measure).par (.gate .measure)))

/-- Attaching a Bell pair retains every input correlation before the classical controls act. -/
theorem denseWithBell_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : (Bool × Bool) × (Bool × Bool)) :
    denseWithBell.denote mode ρ i j =
      if i.2.1 = i.2.2 ∧ j.2.1 = j.2.2 then ρ i.1 j.1 / 2 else 0 := by
  rcases i with ⟨⟨a, b⟩, c, d⟩
  rcases j with ⟨⟨e, f⟩, g, h⟩
  change (MatrixMap.kron (LinearMap.id : MatrixMap (Bool × Bool) (Bool × Bool) ℂ)
    (bell.denote mode)
      (ρ.submatrix (fun p : (Bool × Bool) × Unit => p.1)
        (fun p : (Bool × Bool) × Unit => p.1)))
      ((a, b), c, d) ((e, f), g, h) = _
  have hb : bell.denote mode (Matrix.of fun _ _ : Unit => (1 : ℂ)) (c, d) (g, h) =
      if c = d ∧ g = h then 1 / 2 else 0 := by
    exact bell_correct mode (Matrix.of fun _ _ : Unit => (1 : ℂ)) _ _
  cases a <;> cases b <;> cases e <;> cases f <;>
    rw [MatrixMap.kron_def] <;>
    simp [Matrix.single, Matrix.submatrix_apply, Fintype.sum_prod_type, hb] <;>
    split_ifs <;> ring

set_option maxHeartbeats 2000000 in
/-- The two message values label the four Bell states, including their relative phases. -/
theorem denseEncoded_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool × Bool) :
    denseEncoded.denote mode ρ i j =
      if xor i.1 i.2 = xor j.1 j.2 then
        (ρ (false, xor i.1 i.2) (false, xor i.1 i.2) +
          (if i.1 = j.1 then (1 : ℂ) else -1) *
            ρ (true, xor i.1 i.2) (true, xor i.1 i.2)) / 2 else 0 := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  have hBell : denseWithBell.denote mode ρ = fun i j =>
      if i.2.1 = i.2.2 ∧ j.2.1 = j.2.2 then ρ i.1 j.1 / 2 else 0 := by
    ext i j
    exact denseWithBell_correct mode ρ i j
  simp only [denseEncoded, Circuit.denote, LinearMap.comp_apply]
  rw [MatrixMap.submatrix_kron_id]
  simp only [MatrixMap.submatrix_apply, WireIso.basis]
  rw [hBell]
  let E : MatrixMap (Bool × (Bool × Bool)) Bool ℂ := denseEncoder.denote mode
  have hE (σ : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ) (u v : Bool) :
      E σ u v = σ (false, false, u) (false, false, v) +
        σ (false, true, !u) (false, true, !v) +
        (if u = v then (1 : ℂ) else -1) *
          (σ (true, false, u) (true, false, v) + σ (true, true, !u) (true, true, !v)) :=
    denseEncoder_correct mode σ u v
  change (E.kron (LinearMap.id : MatrixMap Bool Bool ℂ))
    (fun p q => if p.1.2.2 = p.2 ∧ q.1.2.2 = q.2 then
      ρ (p.1.1, p.1.2.1) (q.1.1, q.1.2.1) / 2 else 0) (a, b) (c, d) = _
  cases a <;> cases b <;> cases c <;> cases d <;>
    rw [MatrixMap.kron_def] <;>
    simp only [hE] <;>
    simp [Matrix.single, Fintype.sum_prod_type] <;> ring

set_option maxHeartbeats 2000000 in
/-- Coherent decoding turns the four Bell labels back into the two message bits. -/
theorem denseDecoded_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool × Bool) :
    (denseEncoded.seq denseDecoder).denote mode ρ i j =
      if i = j then ρ i i else 0 := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  have hEncoded : denseEncoded.denote mode ρ = fun i j =>
      if xor i.1 i.2 = xor j.1 j.2 then
        (ρ (false, xor i.1 i.2) (false, xor i.1 i.2) +
          (if i.1 = j.1 then (1 : ℂ) else -1) *
            ρ (true, xor i.1 i.2) (true, xor i.1 i.2)) / 2 else 0 := by
    ext i j
    exact denseEncoded_correct mode ρ i j
  simp only [Circuit.denote, LinearMap.comp_apply]
  rw [hEncoded]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [denseDecoder, Gates.circuit, Gates.H, Gates.fromQubit, Qubit.H,
      Gates.cnot, Gates.cnotPerm, finTwoEquiv, Circuit.denote, Gate.denote,
      MatrixMap.kron_def, MatrixMap.conj, MatrixMap.submatrix, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply,
      LinearMap.comp_apply,
      Complex.ext_iff, ← pow_two] <;>
    ring_nf <;> norm_num [← Complex.ofReal_pow] <;> constructor <;> ring

/-- On arbitrary input matrices the complete protocol returns their computational-basis diagonal. -/
theorem superdense_denote (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Bool × Bool) :
    superdense.denote mode ρ i j = if i = j then ρ i i else 0 := by
  have hDecoded : (denseEncoded.seq denseDecoder).denote mode ρ =
      fun i j => if i = j then ρ i i else 0 := by
    ext i j
    exact denseDecoded_correct mode ρ i j
  have hSeq : superdense.denote mode ρ =
      ((Circuit.gate .measure).par (.gate .measure)).denote mode
        ((denseEncoded.seq denseDecoder).denote mode ρ) := rfl
  rw [hSeq, hDecoded]
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Circuit.denote, Gate.denote, MatrixMap.kron_def, MatrixMap.measureBasis,
      MatrixMap.submatrix, Matrix.submatrix_apply, Matrix.single,
      LinearMap.comp_apply]

/-- The protocol exactly recovers every classical message distribution, including correlations
and unnormalized weights. -/
theorem superdense_correct (mode : Mode) (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hρ : (Wire.tensor .bit .bit).IsClassical ρ) : superdense.denote mode ρ = ρ := by
  ext i j
  rw [superdense_denote]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    exact (hρ i j (fun h => hij (Prod.ext h.1 h.2))).symm

theorem superdense_assertionFree : superdense.AssertionFree := by trivial

/-- Prepare a fixed two-bit classical message. -/
def densePrepareMessage (a b : Bool) : Circuit .unit (.tensor .bit .bit) :=
  (Circuit.relabel (.symm (.unitLeft .unit))).seq
    ((Circuit.gate (.new a)).par (.gate (.new b)))

/-- The distant version takes a fixed message and the unit input instead of input bit wires. -/
noncomputable def superdenseDistant (a b : Bool) : Circuit .unit (.tensor .bit .bit) :=
  (densePrepareMessage a b).seq superdense

theorem densePrepareMessage_correct (a b : Bool) (mode : Mode)
    (ρ : Matrix Unit Unit ℂ) (i j : Bool × Bool) :
    (densePrepareMessage a b).denote mode ρ i j =
      if i = (a, b) ∧ j = (a, b) then ρ () () else 0 := by
  rcases i with ⟨c, d⟩
  rcases j with ⟨e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [densePrepareMessage, Circuit.denote, Gate.denote, WireIso.basis,
      MatrixMap.kron_def, MatrixMap.submatrix, Matrix.submatrix_apply, Matrix.single]

/-- Every fixed classical message is recovered with exactly its input mass and no other outcome. -/
theorem superdenseDistant_correct (a b : Bool) (mode : Mode)
    (ρ : Matrix Unit Unit ℂ) (i j : Bool × Bool) :
    (superdenseDistant a b).denote mode ρ i j =
      if i = (a, b) ∧ j = (a, b) then ρ () () else 0 := by
  have hClassical : (Wire.tensor .bit .bit).IsClassical
      ((densePrepareMessage a b).denote mode ρ) :=
    (densePrepareMessage a b).denote_isClassical mode
      (Wire.isClassical_of_isQuantum (w := .unit) trivial ρ)
  change superdense.denote mode ((densePrepareMessage a b).denote mode ρ) i j = _
  rw [superdense_correct mode _ hClassical]
  exact densePrepareMessage_correct a b mode ρ i j

end QWIRE.Examples
