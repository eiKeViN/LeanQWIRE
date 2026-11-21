/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Physical
public import LeanQWIRE.QASM.Export

/-! # Named export of compiled reversible circuits

Local reversible gate names and structural routing are retained by the compiler, so export
requires no gate recognition or synthesis from an opaque matrix. The exported physical body
includes its scratch wires; its caller supplies the verified clean workspace input.
-/

@[expose] public section

namespace LeanQWIRE

theorem WireIso.isQuantum_iff {a b : Wire} (e : WireIso a b) : a.IsQuantum ↔ b.IsQuantum := by
  induction e with
  | id _ => rfl
  | symm e ih => exact ih.symm
  | trans e f ih jh => exact ih.trans jh
  | tensor e f ih jh => exact and_congr ih jh
  | swap a b => exact and_comm
  | assoc a b c => exact and_assoc
  | unitLeft a => simp [Wire.IsQuantum]
  | unitRight a => simp [Wire.IsQuantum]

namespace Oracle

theorem Reversible.quantum_output {a b : Wire} (c : Reversible a b)
    (h : a.IsQuantum) : b.IsQuantum := by
  induction c with
  | id _ => exact h
  | not => trivial
  | cnot => exact ⟨trivial, trivial⟩
  | toffoli => exact ⟨⟨trivial, trivial⟩, trivial⟩
  | relabel e => exact e.isQuantum_iff.mp h
  | seq c d ih jh => exact jh (ih h)
  | par c d ih jh => exact ⟨ih h.1, jh h.2⟩

/-- Preserve every elementary gate name and structural route in the static export syntax. -/
def Reversible.toStatic : {a b : Wire} → (c : Reversible a b) → a.IsQuantum → QASM.Static a b
  | _, _, .id w, h => .id w h
  | _, _, .not, _ => .single .x
  | _, _, .cnot, _ => .cnot
  | _, _, .toffoli, _ => .toffoli
  | _, _, .relabel e, h => .relabel e h
  | _, _, .seq c d, h => .seq (c.toStatic h) (d.toStatic (c.quantum_output h))
  | _, _, .par c d, h => .par (c.toStatic h.1) (d.toStatic h.2)

theorem not_named_denote (mode : Mode) :
    (QASM.Static.single .x).lower.denote mode = Reversible.not.toCircuit.denote mode := by
  ext ρ i j
  cases i <;> cases j <;>
    simp [QASM.Static.lower, QASM.Single.unitary, Gates.circuit, Circuit.denote, Gate.denote,
      Gates.X, Gates.fromQubit, Qubit.X, finTwoEquiv, Reversible.toCircuit, notPerm,
      MatrixMap.conj, MatrixMap.submatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply]

theorem cnot_named_denote (mode : Mode) :
    QASM.Static.cnot.lower.denote mode = Reversible.cnot.toCircuit.denote mode := by
  have h : Gates.cnotPerm = cnotPerm := by
    apply Equiv.ext
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  simp only [QASM.Static.lower, Gates.cnot, Reversible.toCircuit, Circuit.denote,
    Gate.denote, h]

theorem toffoli_named_denote (mode : Mode) :
    QASM.Static.toffoli.lower.denote mode = Reversible.toffoli.toCircuit.denote mode := rfl

/-- Named elaboration has exactly the physical circuit's complete density-matrix semantics. -/
theorem Reversible.toStatic_correct {a b : Wire} (c : Reversible a b)
    (h : a.IsQuantum) (mode : Mode) :
    (c.toStatic h).lower.denote mode = c.toCircuit.denote mode := by
  induction c with
  | id _ | relabel _ => rfl
  | not => exact not_named_denote mode
  | cnot => exact cnot_named_denote mode
  | toffoli => exact toffoli_named_denote mode
  | seq c d ih jh => simp only [toStatic, QASM.Static.lower, Reversible.toCircuit,
      Circuit.denote, ih, jh]
  | par c d ih jh => simp only [toStatic, QASM.Static.lower, Reversible.toCircuit,
      Circuit.denote, ih, jh]

/-- A checked export certificate for every purely quantum reversible circuit. -/
def Reversible.serializable {a b : Wire} (c : Reversible a b) (h : a.IsQuantum) :
    QASM.Serializable c.toCircuit := ⟨c.toStatic h, c.toStatic_correct h⟩

def Reversible.toOpenQASM {a b : Wire} (c : Reversible a b) (h : a.IsQuantum) :
    QASM.Exported b := QASM.exportCircuit c.toCircuit (c.serializable h)

/-- Structural routing emits no instruction, and each local gate emits exactly one. -/
theorem Reversible.emit_length {a b : Wire} (c : Reversible a b) (h : a.IsQuantum)
    (p : QASM.Ports a) : ((c.toStatic h).emit p).1.length = c.gateCount := by
  induction c with
  | id _ | not | cnot | toffoli | relabel _ => rfl
  | seq c d ih jh =>
    simp only [toStatic, QASM.Static.emit, List.length_append, Reversible.gateCount, ih, jh]
  | par c d ih jh =>
    simp only [toStatic, QASM.Static.emit, List.length_append, Reversible.gateCount, ih, jh]

def BoolExpr.physicalSerializable {n : ℕ} (e : BoolExpr n) :
    QASM.Serializable e.physicalCircuit :=
  e.physical.serializable ⟨⟨register_isQuantum n, trivial⟩, e.work_isQuantum⟩

/-- Emit a Boolean oracle's local gate body, together with its final wire layout. -/
def BoolExpr.toOpenQASM {n : ℕ} (e : BoolExpr n) : QASM.Exported e.compiledWire :=
  QASM.exportCircuit e.physicalCircuit e.physicalSerializable

theorem BoolExpr.export_correspondence {n : ℕ} (e : BoolExpr n) (mode : Mode) :
    e.physicalSerializable.named.lower.denote mode = e.physicalCircuit.denote mode :=
  e.physicalSerializable.correct mode

end Oracle
end LeanQWIRE
