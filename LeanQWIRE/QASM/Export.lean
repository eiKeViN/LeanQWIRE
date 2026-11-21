/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Gates.Basic

/-! # OpenQASM 2 export of named static circuits

`Static` preserves gate names rather than trying to recover a finite gate decomposition from an
arbitrary complex matrix. `lower` gives its QWIRE circuit. Export uses `qelib1.inc`, exact named
gates, structural wire routing, and no numerical approximation. Arbitrary QWIRE circuits are
explicitly rejected by `checkRaw`; this module does not claim a parser or external tool theorem.
-/

@[expose] public section

namespace LeanQWIRE.QASM

/-- Named gates whose exact OpenQASM spellings and unitary meanings are known. -/
inductive Single where
  | x | y | z | h | s | sdg | t | tdg
  deriving DecidableEq, Repr

/-- The shared semantic interpretation of named instructions. -/
noncomputable def Single.unitary : Single → Matrix.unitaryGroup Bool ℂ
  | .x => Gates.X | .y => Gates.Y | .z => Gates.Z | .h => Gates.H
  | .s => Gates.S | .sdg => Gates.S⁻¹ | .t => Gates.T | .tdg => Gates.T⁻¹

def Single.name : Single → String
  | .x => "x" | .y => "y" | .z => "z" | .h => "h"
  | .s => "s" | .sdg => "sdg" | .t => "t" | .tdg => "tdg"

/-- Static, named, purely quantum syntax. Parallel composition gives distinct physical wires. -/
inductive Static : Wire → Wire → Type where
  | id (w : Wire) (quantum : w.IsQuantum) : Static w w
  | single (g : Single) : Static .qubit .qubit
  | cnot : Static (.tensor .qubit .qubit) (.tensor .qubit .qubit)
  | toffoli : Static (.tensor (.tensor .qubit .qubit) .qubit)
      (.tensor (.tensor .qubit .qubit) .qubit)
  | relabel {a b} (e : WireIso a b) (quantum : a.IsQuantum) : Static a b
  | seq {a b c} (first : Static a b) (second : Static b c) : Static a c
  | par {a b c d} (left : Static a b) (right : Static c d) :
      Static (.tensor a c) (.tensor b d)

/-- Exact lowering into the verified QWIRE semantics. -/
noncomputable def Static.lower : {a b : Wire} → Static a b → Circuit a b
  | _, _, .id w _ => .id w
  | _, _, .single g => Gates.circuit g.unitary
  | _, _, .cnot => Gates.cnot
  | _, _, .toffoli => Gates.toffoli
  | _, _, .relabel e _ => .relabel e
  | _, _, .seq c d => c.lower.seq d.lower
  | _, _, .par c d => c.lower.par d.lower

/-- Physical wire identifiers arranged in the same tensor shape as a circuit interface. -/
abbrev Ports : Wire → Type
  | .unit => Unit
  | .bit => Nat
  | .qubit => Nat
  | .tensor a b => Ports a × Ports b

/-- Allocate consecutive wires. Unit wires allocate no OpenQASM register positions. -/
def allocate : (w : Wire) → Nat → Ports w × Nat
  | .unit, n => ((), n)
  | .bit, n => (n, n + 1)
  | .qubit, n => (n, n + 1)
  | .tensor a b, n =>
    let (pa, m) := allocate a n
    let (pb, k) := allocate b m
    ((pa, pb), k)

/-- Structural routing updates identifiers without adding a physical instruction. -/
def route : {a b : Wire} → WireIso a b → Ports a → Ports b
  | _, _, .id _, p => p
  | _, _, .symm e, p => routeInverse e p
  | _, _, .trans e f, p => route f (route e p)
  | _, _, .tensor e f, p => (route e p.1, route f p.2)
  | _, _, .swap _ _, p => (p.2, p.1)
  | _, _, .assoc _ _ _, p => (p.1.1, p.1.2, p.2)
  | _, _, .unitLeft _, p => p.2
  | _, _, .unitRight _, p => p.1
where
  routeInverse : {a b : Wire} → WireIso a b → Ports b → Ports a
  | _, _, .id _, p => p
  | _, _, .symm e, p => route e p
  | _, _, .trans e f, p => routeInverse e (routeInverse f p)
  | _, _, .tensor e f, p => (routeInverse e p.1, routeInverse f p.2)
  | _, _, .swap _ _, p => (p.2, p.1)
  | _, _, .assoc _ _ _, p => ((p.1, p.2.1), p.2.2)
  | _, _, .unitLeft _, p => ((), p)
  | _, _, .unitRight _, p => (p, ())

/-- An instruction is kept separate from rendering, so its numeric indices remain inspectable. -/
inductive Instruction where
  | single (g : Single) (wire : Nat)
  | cnot (control target : Nat)
  | ccx (firstControl secondControl target : Nat)
  deriving DecidableEq, Repr

def Instruction.render : Instruction → String
  | .single g i => g.name ++ " q[" ++ toString i ++ "];\n"
  | .cnot i j => "cx q[" ++ toString i ++ "],q[" ++ toString j ++ "];\n"
  | .ccx i j k => "ccx q[" ++ toString i ++ "],q[" ++ toString j ++ "],q[" ++
      toString k ++ "];\n"

/-- Emit instructions and propagate the final physical layout through the typed syntax. -/
def Static.emit : {a b : Wire} → Static a b → Ports a → List Instruction × Ports b
  | _, _, .id _ _, p => ([], p)
  | _, _, .single g, p => ([.single g p], p)
  | _, _, .cnot, p => ([.cnot p.1 p.2], p)
  | _, _, .toffoli, p => ([.ccx p.1.1 p.1.2 p.2], p)
  | _, _, .relabel e _, p => ([], route e p)
  | _, _, .seq c d, p =>
    let (xs, q) := c.emit p
    let (ys, r) := d.emit q
    (xs ++ ys, r)
  | _, _, .par c d, p =>
    let (xs, q) := c.emit p.1
    let (ys, r) := d.emit p.2
    (xs ++ ys, (q, r))

/-- A program together with its interface. Final ports are essential: a structural permutation
changes the logical output ordering even when it emits no physical instruction. -/
structure Exported (output : Wire) where
  source : String
  qubits : Nat
  outputPorts : Ports output

/-- Export an OpenQASM 2 program and its logical output layout.
OpenQASM initializes the declared register to zero. The arbitrary-input semantic interface belongs
to the emitted gate block; a consumer may insert state preparation after allocation. -/
def toOpenQASM {a b : Wire} (c : Static a b) : Exported b :=
  let (p, n) := allocate a 0
  let (instructions, output) := c.emit p
  let header := "OPENQASM 2.0;\ninclude \"qelib1.inc\";\n"
  let register := if n = 0 then "" else "qreg q[" ++ toString n ++ "];\n"
  ⟨header ++ register ++ String.join (instructions.map Instruction.render), n, output⟩

/-- A supported export must carry an exact semantic correspondence to the actual input circuit.
This also permits verified optimizations: the named elaboration may be semantically equivalent
rather than definitionally identical to the input. -/
structure Serializable {a b : Wire} (c : Circuit a b) where
  named : Static a b
  correct : ∀ mode, named.lower.denote mode = c.denote mode

/-- Every named static circuit carries its lowering correspondence by construction. -/
def Static.serializable {a b : Wire} (s : Static a b) : Serializable s.lower :=
  ⟨s, fun _ => rfl⟩

/-- Export an actual QWIRE circuit with a checked named elaboration. -/
def exportCircuit {a b : Wire} (c : Circuit a b) (supported : Serializable c) : Exported b :=
  toOpenQASM supported.named

/-- The circuit supplied to export and the circuit carried by its named elaboration have exactly
identical density-matrix semantics, for both assertion modes. -/
theorem exportCircuit_correspondence {a b : Wire} (c : Circuit a b)
    (supported : Serializable c) (mode : Mode) :
    supported.named.lower.denote mode = c.denote mode := supported.correct mode

/-- Why an arbitrary semantic circuit cannot be emitted without a named static elaboration. -/
inductive ExportError where
  | opaqueUnitary
  | opaquePermutation
  | preparationOrEffect
  | dynamicLifting
  deriving DecidableEq, Repr

/-- A raw syntax audit, returning the first unsupported primitive instead of a fabricated program. -/
def checkRaw : {a b : Wire} → Circuit a b → Except ExportError Unit
  | _, _, .id _ => .ok ()
  | _, _, .relabel _ => .ok ()
  | _, _, .gate (.unitary _ _) => .error .opaqueUnitary
  | _, _, .gate (.bitControl _ _) => .error .opaqueUnitary
  | _, _, .gate (.controlledUnitary _) => .error .opaqueUnitary
  | _, _, .gate (.permute _ _) => .error .opaquePermutation
  | _, _, .gate _ => .error .preparationOrEffect
  | _, _, .seq c d => do checkRaw c; checkRaw d
  | _, _, .par c d => do checkRaw c; checkRaw d
  | _, _, .lift _ _ => .error .dynamicLifting

/-- A semantic Hadamard matrix is deliberately not guessed to be a named Hadamard. -/
theorem raw_hadamard_rejected :
    checkRaw (Gates.circuit Gates.H) = .error .opaqueUnitary := rfl

/-- Dynamic classical choice is not silently emitted as a static instruction sequence. -/
theorem raw_lift_rejected {a b : Wire} (c d : Circuit a b) :
    checkRaw (c.lift d) = .error .dynamicLifting := rfl

/-- Lowering preserves sequential channel composition. -/
theorem lower_seq {a b c : Wire} (x : Static a b) (y : Static b c) (mode : Mode) :
    (x.seq y).lower.denote mode = (y.lower.denote mode).comp (x.lower.denote mode) := rfl

/-- Lowering preserves parallel channel composition. -/
theorem lower_par {a b c d : Wire} (x : Static a b) (y : Static c d) (mode : Mode) :
    (x.par y).lower.denote mode = (x.lower.denote mode).kron (y.lower.denote mode) := rfl

/-- Executable regression for instruction order and physical tensor order. -/
theorem bell_instructions :
    (((Static.single .h).par (.id .qubit trivial) |>.seq .cnot).emit (0, 1)).1 =
      [.single .h 0, .cnot 0 1] := rfl

/-- A terminal wire permutation is retained in the exported logical output layout. -/
theorem swap_outputPorts :
    (toOpenQASM (Static.relabel (.swap .qubit .qubit) ⟨trivial, trivial⟩)).outputPorts =
      (1, 0) := rfl

end LeanQWIRE.QASM
