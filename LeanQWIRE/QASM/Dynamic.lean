/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import LeanQWIRE.Types
public meta import LeanQWIRE.QASM.Syntax
public meta import LeanQWIRE.QASM.Export
public import LeanQWIRE.QASM.Export
public import LeanQWIRE.QASM.Syntax
public import LeanQWIRE.Gates.Control
public meta import LeanQWIRE.QASM.Unitary
public import LeanQWIRE.QASM.Unitary
public import LeanQWIRE.QASM.Expression
public import LeanQWIRE.Ancilla

/-! # Closed dynamic OpenQASM 2 compilation

The typed source supports preparation, classical creation/negation, measurement, discard,
assertions, dynamic lifting, structural routing, tensor/sequential composition and named static
gates. Each source term lowers exactly to a QWIRE circuit. Phase parameters retain exact symbolic
arithmetic. Arbitrary opaque matrices are rejected by the raw-core classifier.

The backend allocates quantum and classical positions monotonically. Nested classical guards
are conjunctions of measured bit values. OpenQASM 2 has one whole-register comparison per `if`,
so a final pass enumerates whole-register values satisfying each conjunction. Enumeration has an
explicit configurable budget. Branch-dependent logical output layouts remain in export metadata.
Ancilla assertions compile by dropping their logical qubit, corresponding to safe semantics;
no external OpenQASM interpreter equivalence theorem is claimed.
-/

@[expose] public section

namespace LeanQWIRE.QASM


/-- A serializable dynamic circuit, with typed resource interfaces. -/
inductive Dynamic : Wire → Wire → Type where
  | id (w : Wire) : Dynamic w w
  | static {a b} (c : Static a b) : Dynamic a b
  | namedUnitary {w} (gate : NamedUnitary w) : Dynamic w w
  | phase (angle : Syntax.Expr) (closed : angle.closed = true)
      (defined : angle.Defined (fun _ => 0)) : Dynamic .qubit .qubit
  | init (value : Bool) : Dynamic .unit .qubit
  | new (value : Bool) : Dynamic .unit .bit
  | notBit : Dynamic .bit .bit
  | measure : Dynamic .qubit .bit
  | discard : Dynamic .bit .unit
  | assert (value : Bool) : Dynamic .qubit .unit
  | relabel {a b} (e : WireIso a b) : Dynamic a b
  | seq {a b c} (first : Dynamic a b) (second : Dynamic b c) : Dynamic a c
  | par {a b c d} (left : Dynamic a b) (right : Dynamic c d) : Dynamic (.tensor a c) (.tensor b d)
  | lift {a b} (zero one : Dynamic a b) : Dynamic (.tensor .bit a) b

/-- Exact circuit meaning of the serializable dynamic source, in both assertion modes. -/
noncomputable def Dynamic.lower : {a b : Wire} → Dynamic a b → Circuit a b
  | _, _, .id w => .id w
  | _, _, .static c => c.lower
  | _, _, .namedUnitary gate => gate.lower
  | _, _, .phase angle _ _ => Gates.circuit (Gates.phase (angle.eval (fun _ => 0)))
  | _, _, .init b => .gate (.init b)
  | _, _, .new b => .gate (.new b)
  | _, _, .notBit => .gate .notBit
  | _, _, .measure => .gate .measure
  | _, _, .discard => .gate .discard
  | _, _, .assert b => .gate (.assert b)
  | _, _, .relabel e => .relabel e
  | _, _, .seq c d => .seq c.lower d.lower
  | _, _, .par c d => .par c.lower d.lower
  | _, _, .lift c d => .lift c.lower d.lower

/-- Nondestructive computational-basis measurement, reusing the source gate's exact macro. -/
def Dynamic.measQ : Dynamic .qubit .qubit :=
  .seq .measure
    (.seq (.relabel (WireIso.unitRight .bit).symm) (.lift (.init false) (.init true)))

@[simp]
theorem Dynamic.lower_measQ : Dynamic.measQ.lower = Gates.measQ := rfl

/-- Classical control recreates the selected classical label beside the branch result. -/
def Dynamic.classicalControl {a b} (zero one : Dynamic a b) :
    Dynamic (.tensor .bit a) (.tensor .bit b) :=
  .lift
    (.seq (.relabel (WireIso.unitLeft a).symm) (.par (.new false) zero))
    (.seq (.relabel (WireIso.unitLeft a).symm) (.par (.new true) one))

@[simp]
theorem Dynamic.lower_classicalControl {a b} (zero one : Dynamic a b) :
    (Dynamic.classicalControl zero one).lower = Gates.classicalControl zero.lower one.lower := rfl

/-- Explicit unsupported or bounded-backend outcomes. -/
inductive DynamicError where
  | opaqueGate
  | guardOutOfBounds (index classicalCount : Nat)
  | guardBudgetExceeded (classicalCount budget : Nat)
  | syntax (error : Syntax.RenderError)
  deriving DecidableEq, Repr

/-- A raw-core classification certificate retains exact reconstruction. -/
structure Dynamic.Checked {a b} (c : Circuit a b) where
  program : Dynamic a b
  correct : program.lower = c

/-- Recognize primitive dynamic core syntax. Opaque unitary/permutation/classical-controlled
matrices require an explicitly named serializable source rather than guessed gate decomposition. -/
def Dynamic.checkRaw : {a b : Wire} → (c : Circuit a b) → Except DynamicError (Dynamic.Checked c)
  | _, _, .id w => .ok ⟨.id w, rfl⟩
  | _, _, .relabel e => .ok ⟨.relabel e, rfl⟩
  | _, _, .gate (.init b) => .ok ⟨.init b, rfl⟩
  | _, _, .gate (.new b) => .ok ⟨.new b, rfl⟩
  | _, _, .gate .notBit => .ok ⟨.notBit, rfl⟩
  | _, _, .gate .measure => .ok ⟨.measure, rfl⟩
  | _, _, .gate .discard => .ok ⟨.discard, rfl⟩
  | _, _, .gate (.assert b) => .ok ⟨.assert b, rfl⟩
  | _, _, .gate _ => .error .opaqueGate
  | _, _, .seq c d => do
    let first ← checkRaw c
    let second ← checkRaw d
    return ⟨.seq first.program second.program, by simp only [lower, first.correct, second.correct]⟩
  | _, _, .par c d => do
    let left ← checkRaw c
    let right ← checkRaw d
    return ⟨.par left.program right.program, by simp only [lower, left.correct, right.correct]⟩
  | _, _, .lift c d => do
    let zero ← checkRaw c
    let one ← checkRaw d
    return ⟨.lift zero.program one.program, by simp only [lower, zero.correct, one.correct]⟩

/-- Exact raw reconstruction implies preservation of all matrix semantics. -/
theorem Dynamic.Checked.denote {a b} {c : Circuit a b} (checked : Dynamic.Checked c) (mode : Mode) :
    checked.program.lower.denote mode = c.denote mode := by rw [checked.correct]

/-- Conjunction of classical bit tests. Bits retain their own physical register positions. -/
abbrev Guard := List (Nat × Bool)

/-- Whole-register integer valuations satisfying a possibly partial branch history. -/
def Guard.matches (guard : Guard) (value : Nat) : Bool :=
  guard.all fun condition => value.testBit condition.1 == condition.2

/-- Whole-register valuations in the finite OpenQASM equality domain. -/
def Guard.valuations (guard : Guard) (classicalCount : Nat) : List Nat :=
  (List.range (2 ^ classicalCount)).filter guard.matches

/-- Guard enumeration includes exactly the in-range valuations satisfying the entire history. -/
@[simp]
theorem Guard.mem_valuations (guard : Guard) (classicalCount value : Nat) :
    value ∈ guard.valuations classicalCount ↔
      value < 2 ^ classicalCount ∧ guard.matches value = true := by
  simp [Guard.valuations]

/-- Boolean matching represents a conjunction of individual classical bit equalities. -/
theorem Guard.matches_iff (guard : Guard) (value : Nat) :
    guard.matches value = true ↔
      ∀ index bit, (index, bit) ∈ guard → value.testBit index = bit := by
  simp [Guard.matches, List.all_eq_true, Prod.forall]

/-- A quantum instruction with an accumulated conjunction of classical branch conditions. -/
structure GuardedOp where
  guard : Guard
  operation : Syntax.QuantumOp
  deriving DecidableEq, Repr

/-- Next unused positions in separate global quantum and classical registers. -/
structure AllocationState where
  quantum : Nat := 0
  classical : Nat := 0
  deriving DecidableEq, Repr

/-- A path-conditioned logical output layout. Consumed branch bits remain physical history. -/
structure ConditionalLayout (w : Wire) where
  guard : Guard
  ports : Ports w

/-- Compilation carries all branch-specific layouts and one shared fresh-allocation counter. -/
structure DynamicFragment (w : Wire) where
  operations : List GuardedOp
  outputs : List (ConditionalLayout w)
  next : AllocationState

/-- Standard global quantum and classical argument spellings. -/
def quantumArgument (index : Nat) : Syntax.Argument := .indexed "q" index
def classicalArgument (index : Nat) : Syntax.Argument := .indexed "c" index

/-- Lower a named static backend instruction to the full surface AST. -/
def Instruction.toSyntax : Instruction → Syntax.QuantumOp
  | .single g index => .unitary (.app g.name [quantumArgument index])
  | .cnot control target => .unitary (.cx (quantumArgument control) (quantumArgument target))
  | .ccx first second target =>
    .unitary (.app "ccx" [quantumArgument first, quantumArgument second, quantumArgument target])

/-- Compile with explicit input layout and an accumulated branch history. New physical positions
are never reused, including across mutually exclusive branches. -/
def Dynamic.compile : {a b : Wire} → Dynamic a b → Ports a → Guard → AllocationState → DynamicFragment b
  | _, _, .id _, ports, guard, state => ⟨[], [⟨guard, ports⟩], state⟩
  | _, _, .static c, ports, guard, state =>
    let emitted := c.emit ports
    ⟨emitted.1.map (fun op => ⟨guard, op.toSyntax⟩), [⟨guard, emitted.2⟩], state⟩
  | _, _, .namedUnitary gate, ports, guard, state =>
    let emitted := gate.emit ports guard state.quantum
    ⟨emitted.operations.map (fun operation => ⟨operation.1, operation.2⟩),
      [⟨guard, ports⟩], { state with quantum := emitted.nextQubit }⟩
  | _, _, .phase angle _ _, port, guard, state =>
    ⟨[⟨guard, .unitary (.u (.natural 0) (.natural 0) angle (quantumArgument port))⟩],
      [⟨guard, port⟩], state⟩
  | _, _, .init value, _, guard, state =>
    let index := state.quantum
    let ops := [⟨guard, .reset (quantumArgument index)⟩] ++
      if value then [⟨guard, .unitary (.app "x" [quantumArgument index])⟩] else []
    ⟨ops, [⟨guard, index⟩], { state with quantum := index + 1 }⟩
  | _, _, .new value, _, guard, state =>
    let index := state.quantum
    let bit := state.classical
    let ops := [⟨guard, .reset (quantumArgument index)⟩] ++
      (if value then [⟨guard, .unitary (.app "x" [quantumArgument index])⟩] else []) ++
      [⟨guard, .measure (quantumArgument index) (classicalArgument bit)⟩]
    ⟨ops, [⟨guard, bit⟩], ⟨index + 1, bit + 1⟩⟩
  | _, _, .notBit, bit, guard, state =>
    let index := state.quantum
    ⟨[⟨guard, .reset (quantumArgument index)⟩,
      ⟨guard ++ [(bit, false)], .unitary (.app "x" [quantumArgument index])⟩,
      ⟨guard, .measure (quantumArgument index) (classicalArgument bit)⟩],
      [⟨guard, bit⟩], { state with quantum := index + 1 }⟩
  | _, _, .measure, index, guard, state =>
    let bit := state.classical
    ⟨[⟨guard, .measure (quantumArgument index) (classicalArgument bit)⟩],
      [⟨guard, bit⟩], { state with classical := bit + 1 }⟩
  | _, _, .discard, _, guard, state => ⟨[], [⟨guard, ()⟩], state⟩
  | _, _, .assert _, _, guard, state => ⟨[], [⟨guard, ()⟩], state⟩
  | _, _, .relabel e, ports, guard, state => ⟨[], [⟨guard, route e ports⟩], state⟩
  | _, _, .seq first second, ports, guard, state =>
    let initial := first.compile ports guard state
    initial.outputs.foldl (fun accumulated output =>
      let step := second.compile output.ports output.guard accumulated.next
      ⟨accumulated.operations ++ step.operations, accumulated.outputs ++ step.outputs, step.next⟩)
      ⟨initial.operations, [], initial.next⟩
  | _, _, .par left right, ports, guard, state =>
    let initial := left.compile ports.1 guard state
    initial.outputs.foldl (fun accumulated output =>
      let step := right.compile ports.2 output.guard accumulated.next
      let outputs := step.outputs.map fun other => ⟨other.guard, (output.ports, other.ports)⟩
      ⟨accumulated.operations ++ step.operations, accumulated.outputs ++ outputs, step.next⟩)
      ⟨initial.operations, [], initial.next⟩
  | _, _, .lift zero one, ports, guard, state =>
    let low := zero.compile ports.2 (guard ++ [(ports.1, false)]) state
    let high := one.compile ports.2 (guard ++ [(ports.1, true)]) low.next
    ⟨low.operations ++ high.operations, low.outputs ++ high.outputs, high.next⟩

/-- Expand a conjunction into standard one-register OpenQASM 2 equality conditions.
Unconditional instructions need no enumeration. -/
def GuardedOp.expand (classicalCount budget : Nat) (operation : GuardedOp) :
    Except DynamicError (List Syntax.Statement) := do
  if operation.guard.isEmpty then return [.quantum operation.operation]
  match operation.guard.find? (fun condition => !(condition.1 < classicalCount)) with
  | some condition => throw (.guardOutOfBounds condition.1 classicalCount)
  | none => pure ()
  let possibilities := 2 ^ classicalCount
  if possibilities > budget then throw (.guardBudgetExceeded classicalCount budget)
  return (operation.guard.valuations classicalCount).map
    (fun value => .conditional "c" value operation.operation)

/-- Logical output argument order, including mixed quantum/classical interfaces. -/
def outputArguments : (w : Wire) → Ports w → List Syntax.Argument
  | .unit, _ => []
  | .bit, index => [classicalArgument index]
  | .qubit, index => [quantumArgument index]
  | .tensor a b, ports => outputArguments a ports.1 ++ outputArguments b ports.2

/-- OpenQASM source and path-conditioned logical interface. Assertions use safe semantics. -/
structure DynamicExported (output : Wire) where
  source : String
  quantumCount : Nat
  classicalCount : Nat
  outputs : List (ConditionalLayout output)

/-- Compile a closed circuit. The budget bounds whole-creg valuation enumeration, not quantum
execution paths. Consumers must retain output guards when interpreting logical output resources. -/
def Dynamic.toOpenQASM {b : Wire} (program : Dynamic .unit b) (budget : Nat := 65536) :
    Except DynamicError (DynamicExported b) := do
  let compiled := program.compile () [] {}
  let expanded ← compiled.operations.mapM (GuardedOp.expand compiled.next.classical budget)
  let declarations :=
    (if compiled.next.quantum = 0 then [] else
      [Syntax.Statement.declaration (.qreg "q" compiled.next.quantum)]) ++
    (if compiled.next.classical = 0 then [] else
      [Syntax.Statement.declaration (.creg "c" compiled.next.classical)])
  let outputMetadata := compiled.outputs.map fun output =>
    Syntax.Statement.output (outputArguments b output.ports)
  let surface : Syntax.Program := ⟨["qelib1.inc"], declarations ++ expanded.flatten ++ outputMetadata⟩
  match surface.render with
  | .error error => throw (.syntax error)
  | .ok rendered => return ⟨rendered.source, compiled.next.quantum, compiled.next.classical, compiled.outputs⟩

/-- An asserted export additionally records safe/asserted equality of its source circuit.
This is a source-semantic certificate, not a theorem about an external assembly interpreter. -/
structure Dynamic.AssertedExport {b : Wire} (program : Dynamic .unit b) where
  exported : DynamicExported b
  valid : program.lower.ValidAncilla

/-- A valid-ancilla certificate permits the safe backend to be used for an asserted source. -/
def Dynamic.toOpenQASMAsserted {b : Wire} (program : Dynamic .unit b)
    (valid : program.lower.ValidAncilla) (budget : Nat := 65536) :
    Except DynamicError (Dynamic.AssertedExport program) := do
  return ⟨← program.toOpenQASM budget, valid⟩

namespace DynamicExamples

/-- Measurement and Hadamard produce an actual random classical bit. -/
def coin : Dynamic .unit .bit :=
  .seq (.init false) (.seq (.static (.single .h)) .measure)

/-- A measured bit chooses between differently allocated output qubits. -/
def branch : Dynamic .unit .qubit :=
  .seq coin (.seq (.relabel (WireIso.unitRight .bit).symm) (.lift (.init false) (.init true)))

/-- A bit selects its corresponding freshly prepared quantum basis state. -/
def bitToQubit : Dynamic .bit .qubit :=
  .seq (.relabel (WireIso.unitRight .bit).symm) (.lift (.init false) (.init true))

/-- Nested lifting requires a conjunction of two independently measured classical outcomes. -/
def nested : Dynamic .unit .qubit :=
  .seq (.relabel (WireIso.unitLeft .unit).symm)
    (.seq (.par coin coin) (.lift bitToQubit bitToQubit))

/-- Classical negation uses a reset scratch qubit and overwrites precisely its live classical bit. -/
def negate : Dynamic .unit .bit := .seq (.new false) .notBit

#guard decide ((coin.toOpenQASM.toOption.map DynamicExported.source) = some
  "OPENQASM 2.0;\ninclude \"qelib1.inc\";\nqreg q[1];\ncreg c[1];\nreset q[0];\nh q[0];\nmeasure q[0] -> c[0];\n// output: c[0]\n")
#guard (branch.toOpenQASM.toOption.map fun result =>
  result.quantumCount == 3 && result.classicalCount == 1 &&
    result.outputs.map (fun output => output.guard) == [[(0, false)], [(0, true)]] &&
    result.outputs.map (fun output => (output.ports : Nat)) == [1, 2]).getD false
#guard decide ((nested.toOpenQASM.toOption.map fun result =>
  (result.quantumCount, result.classicalCount, result.outputs.map fun output => output.guard)) =
  some (6, 2, [[(0, false), (1, false)], [(0, false), (1, true)],
    [(0, true), (1, false)], [(0, true), (1, true)]]))
#guard decide ((negate.toOpenQASM.toOption.map DynamicExported.source) = some
  "OPENQASM 2.0;\ninclude \"qelib1.inc\";\nqreg q[2];\ncreg c[1];\nreset q[0];\nmeasure q[0] -> c[0];\nreset q[1];\nif(c==0) x q[1];\nmeasure q[1] -> c[0];\n// output: c[0]\n")
#guard decide ((GuardedOp.expand 2 4 ⟨[(0, false), (1, true)], .reset (.indexed "q" 0)⟩) =
  .ok [.conditional "c" 2 (.reset (.indexed "q" 0))])
#guard decide ((GuardedOp.expand 2 3 ⟨[(0, false)], .reset (.indexed "q" 0)⟩) =
  .error (.guardBudgetExceeded 2 3))
#guard decide ((GuardedOp.expand 1 4 ⟨[(1, true)], .reset (.indexed "q" 0)⟩) =
  .error (.guardOutOfBounds 1 1))
#guard decide (((Dynamic.phase (.binary .div .pi (.natural 4)) rfl
  (Syntax.Expr.defined_pi_div 4 (by decide) (fun _ => 0))).compile 0 [] {}).operations.map
  GuardedOp.operation = [.unitary (.u (.natural 0) (.natural 0) (.binary .div .pi (.natural 4)) (.indexed "q" 0))])

/-- Assertions remove logical resources without emitting postselection instructions. -/
def cleanup : Dynamic .unit .unit := .seq (.init false) (.assert false)

#guard decide ((cleanup.toOpenQASM.toOption.map DynamicExported.source) = some
  "OPENQASM 2.0;\ninclude \"qelib1.inc\";\nqreg q[1];\nreset q[0];\n// output: \n")
#guard ((Dynamic.checkRaw (.gate (.init false))).toOption.isSome)

/-- Recursive quantum/classical controls compile together with dynamically allocated resources. -/
def mixedControl : Dynamic .unit (.tensor .qubit (.tensor .bit .qubit)) :=
  .seq (.relabel (WireIso.unitLeft .unit).symm)
    (.seq (.par (.init true)
      (.seq (.relabel (WireIso.unitLeft .unit).symm) (.par (.new true) (.init false))))
      (.namedUnitary (.ctrl (.bitCtrl (.single .h)))))

#guard (mixedControl.toOpenQASM.toOption.map fun result =>
  result.source.contains "if(c==1) cu3((pi/2),0,pi) q[0],q[2];").getD false

end DynamicExamples
end LeanQWIRE.QASM
