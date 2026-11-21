/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import LeanQWIRE.Types
public meta import LeanQWIRE.QASM.Syntax
public meta import LeanQWIRE.QASM.Export
public meta import LeanQWIRE.QASM.Expression
public import LeanQWIRE.QASM.Export
public import LeanQWIRE.QASM.Expression
public import LeanQWIRE.Gates.Control

/-! # Named recursively controlled unitary compilation

The named source retains single-qubit gate names, exact closed phase expressions and every
quantum/classical control. Its lowering is the core's recursively controlled unitary. The backend
combines quantum controls using fresh clean scratch and CCX gates, applies one controlled base
gate, and reverses the CCX chain. Classical controls become conjunctions of classical bit tests.

Successful checked compilation certifies distinct, bounded quantum arguments and bounded
classical guards. Lowering has exact matrix semantics; this module does not define or verify an
external OpenQASM interpreter. Scratch positions are initialized with reset before their first use.
-/

@[expose] public section

namespace LeanQWIRE.QASM

/-- Named bases of the original recursively controlled unitary grammar. -/
inductive NamedUnitary : Wire → Type where
  | single (gate : Single) : NamedUnitary .qubit
  | phase (angle : Syntax.Expr) (closed : angle.closed = true)
      (defined : angle.Defined (fun _ => 0)) : NamedUnitary .qubit
  | ctrl {w} (gate : NamedUnitary w) : NamedUnitary (.tensor .qubit w)
  | bitCtrl {w} (gate : NamedUnitary w) : NamedUnitary (.tensor .bit w)

/-- Names and exact parameters elaborate directly to the core's recursive control grammar. -/
noncomputable def NamedUnitary.toControlledUnitary : {w : Wire} → NamedUnitary w →
    ControlledUnitary w
  | _, .single g => .qubit g.unitary
  | _, .phase angle _ _ => .qubit (Gates.phase (angle.eval (fun _ => 0)))
  | _, .ctrl u => .ctrl u.toControlledUnitary
  | _, .bitCtrl u => .bitCtrl u.toControlledUnitary

/-- Lower a named recursively controlled gate to its typed QWIRE circuit. -/
noncomputable def NamedUnitary.lower {w : Wire} (u : NamedUnitary w) : Circuit w w :=
  .gate (.controlledUnitary u.toControlledUnitary)

/-- Exact denotation includes every nested control and arbitrary correlated input matrices. -/
theorem NamedUnitary.lower_denote {w : Wire} (u : NamedUnitary w) (mode : Mode) :
    u.lower.denote mode = MatrixMap.conj u.toControlledUnitary.matrix.val := rfl

/-- Exact adjoints of the supported single-qubit names. -/
def Single.inverse : Single → Single
  | .x => .x | .y => .y | .z => .z | .h => .h
  | .s => .sdg | .sdg => .s | .t => .tdg | .tdg => .t

theorem Single.unitary_inverse (gate : Single) : gate.inverse.unitary = gate.unitary⁻¹ := by
  cases gate with
  | x => exact eq_inv_of_mul_eq_one_left Gates.X_sq
  | y => exact eq_inv_of_mul_eq_one_left Gates.Y_sq
  | z => exact eq_inv_of_mul_eq_one_left Gates.Z_sq
  | h => exact eq_inv_of_mul_eq_one_left Gates.H_sq
  | s => rfl
  | sdg => exact (inv_inv Gates.S).symm
  | t => rfl
  | tdg => exact (inv_inv Gates.T).symm

/-- The source adjoint transformation retains nested control kinds and exact phase expressions. -/
def NamedUnitary.inverse : {w : Wire} → NamedUnitary w → NamedUnitary w
  | _, .single g => .single g.inverse
  | _, .phase angle closed defined =>
    .phase (.unary .neg angle) closed (by simpa only [Syntax.Expr.Defined] using defined)
  | _, .ctrl u => .ctrl u.inverse
  | _, .bitCtrl u => .bitCtrl u.inverse

/-- Named adjoint processing is the exact matrix inverse, including the phase of controlled gates. -/
theorem NamedUnitary.inverse_matrix {w : Wire} (u : NamedUnitary w) :
    u.inverse.toControlledUnitary.matrix = u.toControlledUnitary.matrix⁻¹ := by
  induction u with
  | single g => exact Single.unitary_inverse g
  | phase angle closed defined =>
    exact Gates.phase_neg (angle.eval (fun _ => 0))
  | ctrl u ih | bitCtrl u ih =>
    simp only [inverse, toControlledUnitary, ControlledUnitary.matrix, ih,
      Qubit.booleanControllize_inv]

/-- Names and parameters of the unique single-qubit leaf. -/
inductive UnitaryLeaf where
  | single (gate : Single)
  | phase (angle : Syntax.Expr)
  deriving DecidableEq, Repr

/-- Physical control positions, separated by wire kind, and the unchanged leaf target. -/
structure ControlPlan where
  leaf : UnitaryLeaf
  quantumControls : List Nat
  classicalControls : List Nat
  target : Nat
  deriving DecidableEq, Repr

/-- Collect controls without forgetting their quantum/classical kind. -/
def NamedUnitary.plan : {w : Wire} → NamedUnitary w → Ports w → ControlPlan
  | _, .single g, target => ⟨.single g, [], [], target⟩
  | _, .phase angle _ _, target => ⟨.phase angle, [], [], target⟩
  | _, .ctrl u, ports =>
    let inner := u.plan ports.2
    { inner with quantumControls := ports.1 :: inner.quantumControls }
  | _, .bitCtrl u, ports =>
    let inner := u.plan ports.2
    { inner with classicalControls := ports.1 :: inner.classicalControls }

/-- Inspectable named primitives before conversion to the OpenQASM surface syntax. -/
inductive NamedInstruction where
  | gate (name : String) (parameters : List Syntax.Expr) (qubits : List Nat)
  | cx (control target : Nat)
  | reset (target : Nat)
  deriving DecidableEq, Repr

def NamedInstruction.qubits : NamedInstruction → List Nat
  | .gate _ _ qs => qs
  | .cx c t => [c, t]
  | .reset t => [t]

/-- Each instruction's quantum arguments are distinct and within the allocated register. -/
def NamedInstruction.valid (bound : Nat) (op : NamedInstruction) : Bool :=
  decide op.qubits.Nodup && op.qubits.all (fun i => decide (i < bound))

def NamedInstruction.toSyntax : NamedInstruction → Syntax.QuantumOp
  | .gate name params qs =>
    .unitary (.call name params (qs.map (Syntax.Argument.indexed "q")))
  | .cx c t => .unitary (.cx (.indexed "q" c) (.indexed "q" t))
  | .reset t => .reset (.indexed "q" t)

def piFraction (denominator : Nat) : Syntax.Expr :=
  .binary .div .pi (.natural denominator)

/-- Emit an uncontrolled leaf without numerical parameter approximation. -/
def UnitaryLeaf.emit (leaf : UnitaryLeaf) (target : Nat) : NamedInstruction :=
  match leaf with
  | .single g => .gate g.name [] [target]
  | .phase angle => .gate "u1" [angle] [target]

/-- The qelib1 controlled forms retain the base gate's relative phase. -/
def UnitaryLeaf.emitControlled (leaf : UnitaryLeaf) (control target : Nat) : NamedInstruction :=
  match leaf with
  | .single .x => .cx control target
  | .single .y => .gate "cu3" [.pi, piFraction 2, piFraction 2] [control, target]
  | .single .h => .gate "cu3" [piFraction 2, .natural 0, .pi] [control, target]
  | .single .z => .gate "cu1" [.pi] [control, target]
  | .single .s => .gate "cu1" [piFraction 2] [control, target]
  | .single .sdg => .gate "cu1" [.unary .neg (piFraction 2)] [control, target]
  | .single .t => .gate "cu1" [piFraction 4] [control, target]
  | .single .tdg => .gate "cu1" [.unary .neg (piFraction 4)] [control, target]
  | .phase angle => .gate "cu1" [angle] [control, target]

/-- Emission retains allocation and the exact control plan for inspection and checked integration. -/
structure NamedFragment where
  instructions : List NamedInstruction
  guard : List (Nat × Bool)
  quantumControls : List Nat
  target : Nat
  firstScratch : Nat
  scratchCount : Nat
  nextQubit : Nat
  deriving DecidableEq, Repr

/-- Dynamic compilation consumes these pairs as its guarded quantum operations. -/
def NamedFragment.operations (fragment : NamedFragment) :
    List (List (Nat × Bool) × Syntax.QuantumOp) :=
  fragment.instructions.map (fun op => (fragment.guard, op.toSyntax))

/-- Fresh scratch stores an AND chain. Reversing its CCX sequence clears that workspace after
the singly controlled base operation. No classical register positions are allocated here. -/
def ControlPlan.emit (plan : ControlPlan) (outerGuard : List (Nat × Bool))
    (firstScratch : Nat) : NamedFragment :=
  let body : List NamedInstruction × Nat := match plan.quantumControls with
    | [] => ([plan.leaf.emit plan.target], 0)
    | [control] => ([plan.leaf.emitControlled control plan.target], 0)
    | first :: second :: rest =>
      let count := rest.length + 1
      let compute := NamedInstruction.gate "ccx" [] [first, second, firstScratch] ::
        rest.mapIdx (fun i control =>
          NamedInstruction.gate "ccx" [] [firstScratch + i, control, firstScratch + i + 1])
      let resets := (List.range count).map (fun i => NamedInstruction.reset (firstScratch + i))
      (resets ++ compute ++
        [plan.leaf.emitControlled (firstScratch + rest.length) plan.target] ++ compute.reverse,
        count)
  { instructions := body.1
    guard := outerGuard ++ plan.classicalControls.map (fun i => (i, true))
    quantumControls := plan.quantumControls
    target := plan.target
    firstScratch := firstScratch
    scratchCount := body.2
    nextQubit := firstScratch + body.2 }

/-- Total emission for a structurally allocated typed source. A checked wrapper is provided for
callers supplying physical layouts directly. Logical input and output ports are identical. -/
def NamedUnitary.emit {w : Wire} (u : NamedUnitary w) (ports : Ports w)
    (outerGuard : List (Nat × Bool)) (firstScratch : Nat) : NamedFragment :=
  (u.plan ports).emit outerGuard firstScratch

theorem NamedUnitary.emit_nextQubit {w : Wire} (u : NamedUnitary w) (ports : Ports w)
    (guard : List (Nat × Bool)) (fresh : Nat) :
    (u.emit ports guard fresh).nextQubit = fresh + (u.emit ports guard fresh).scratchCount := rfl

/-- Exactly one clean scratch qubit is used for each quantum control beyond the first. -/
theorem NamedUnitary.emit_scratchCount {w : Wire} (u : NamedUnitary w) (ports : Ports w)
    (guard : List (Nat × Bool)) (fresh : Nat) :
    (u.emit ports guard fresh).scratchCount = (u.plan ports).quantumControls.length - 1 := by
  unfold NamedUnitary.emit ControlPlan.emit
  cases (u.plan ports).quantumControls with
  | nil => rfl
  | cons first rest => cases rest <;> simp

inductive NamedCompileError where
  | duplicateQuantumInputs
  | quantumInputOutOfBounds
  | classicalGuardOutOfBounds
  | invalidInstruction
  deriving DecidableEq, Repr

/-- A successful direct compilation carries explicit layout and instruction validity checks. -/
structure CheckedNamedFragment where
  fragment : NamedFragment
  classicalCount : Nat
  quantumInputsDistinct : (fragment.quantumControls ++ [fragment.target]).Nodup
  quantumInputsBounded : (fragment.quantumControls ++ [fragment.target]).all
    (fun i => decide (i < fragment.firstScratch)) = true
  guardsBounded : fragment.guard.all (fun c => decide (c.1 < classicalCount)) = true
  instructionsValid : fragment.instructions.all (NamedInstruction.valid fragment.nextQubit) = true

/-- Check externally supplied physical layouts instead of emitting aliased controls or references
outside either register. The dynamic compiler uses total emission after its own typed allocation. -/
def NamedUnitary.compile {w : Wire} (u : NamedUnitary w) (ports : Ports w)
    (guard : List (Nat × Bool)) (fresh classicalCount : Nat) :
    Except NamedCompileError CheckedNamedFragment := do
  let fragment := u.emit ports guard fresh
  if hDistinct : (fragment.quantumControls ++ [fragment.target]).Nodup then
    if hQuantum : (fragment.quantumControls ++ [fragment.target]).all
        (fun i => decide (i < fragment.firstScratch)) = true then
      if hGuards : fragment.guard.all (fun c => decide (c.1 < classicalCount)) = true then
        if hInstructions : fragment.instructions.all
            (NamedInstruction.valid fragment.nextQubit) = true then
          return ⟨fragment, classicalCount, hDistinct, hQuantum, hGuards, hInstructions⟩
        else throw .invalidInstruction
      else throw .classicalGuardOutOfBounds
    else throw .quantumInputOutOfBounds
  else throw .duplicateQuantumInputs

/-- A three-quantum-control phase with an interleaved classical control. -/
def nestedControlExample :
    NamedUnitary (.tensor .qubit (.tensor .bit (.tensor .qubit (.tensor .qubit .qubit)))) :=
  .ctrl (.bitCtrl (.ctrl (.ctrl (.phase (.binary .div .pi (.natural 3)) rfl
    (Syntax.Expr.defined_pi_div 3 (by decide) (fun _ => 0))))))

#guard decide ((nestedControlExample.emit (0, 0, 1, 2, 3) [] 4).scratchCount = 2)
#guard decide ((nestedControlExample.emit (0, 0, 1, 2, 3) [] 4).nextQubit = 6)
#guard decide ((nestedControlExample.emit (0, 0, 1, 2, 3) [] 4).guard = [(0, true)])
#guard decide ((nestedControlExample.emit (0, 0, 1, 2, 3) [] 4).instructions =
  [.reset 4, .reset 5, .gate "ccx" [] [0, 1, 4], .gate "ccx" [] [4, 2, 5],
    .gate "cu1" [.binary .div .pi (.natural 3)] [5, 3],
    .gate "ccx" [] [4, 2, 5], .gate "ccx" [] [0, 1, 4]])

#guard decide ((nestedControlExample.compile (0, 0, 1, 2, 3) [] 4 1).isOk = true)
#guard decide ((nestedControlExample.compile (0, 0, 0, 2, 3) [] 4 1).isOk = false)
#guard decide ((nestedControlExample.compile (0, 0, 1, 2, 3) [] 3 1).isOk = false)
#guard decide ((nestedControlExample.compile (0, 1, 1, 2, 3) [] 4 1).isOk = false)
#guard decide ((nestedControlExample.inverse.emit (0, 0, 1, 2, 3) [] 4).instructions[4]? =
  some (.gate "cu1" [.unary .neg (.binary .div .pi (.natural 3))] [5, 3]))
#guard decide (((NamedUnitary.ctrl (.single .h)).emit (0, 1) [] 2).instructions =
  [.gate "cu3" [.binary .div .pi (.natural 2), .natural 0, .pi] [0, 1]])

end LeanQWIRE.QASM
