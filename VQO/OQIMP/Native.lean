/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Program
public import VQO.RZArith.Checked

/-! # Checked OQIMP to native compilation

The pipeline elaborates every raw operand against an allocated finite schema,
checks OQASM modes, fresh controls and neutral control bodies, then invokes the
actual OQASM compiler. Its theorem relates that emitted native matrix to the
accepted OQASM expression. It does not assert arithmetic or OQIMP semantic
correctness of the literal recipes or the explicitly repaired program wrappers.
-/

@[expose] public section
namespace VQO.OQIMP

namespace ProgramResult

def registerCount (result : ProgramResult) : Nat := allocationRegisterCount result.allocations

def sizes (result : ProgramResult) : Fin result.registerCount → Nat :=
  allocationSizes result.allocations result.size result.stackSize

/-- Full bounds, mode, freshness and neutrality checking before native emission. -/
def check (result : ProgramResult) (env : OQASM.ModeEnv result.registerCount) :
    Option (RZArith.Raw.Checked result.sizes env result.body) := result.body.check result.sizes env

end ProgramResult

/-- An accepted generated program, initially in normal mode. -/
structure NativeProgram where
  source : ProgramResult
  checked : RZArith.Raw.Checked source.sizes (fun _ => .nor) source.body

namespace NativeProgram

/-- Actual native U3/CNOT compilation with a caller-supplied finite placement. -/
def compile (program : NativeProgram) (layout : OQASM.Layout program.source.sizes) :
    OQASM.Compiled program.source.sizes := program.checked.compile layout

/-- Contiguous placement is a finite equivalence, including all spectator wires. -/
def native (program : NativeProgram) : OQASM.Compiled program.source.sizes :=
  program.compile (OQASM.Layout.canonical program.source.sizes)

theorem compile_eq (program : NativeProgram) (layout : OQASM.Layout program.source.sizes) :
    OQASM.Compiler.compile layout program.checked.expr = some (program.compile layout) :=
  program.checked.compile_eq layout

/-- Native semantics from the checked source, with the input invariant explicit.
There is no premise assuming a correct intermediate or native computation. -/
theorem compile_sound {k : Nat} (program : NativeProgram)
    (precise : program.checked.expr.Precise k)
    (s : OQASM.State k program.source.sizes)
    (hs : OQASM.State.Invariant (fun _ => .nor) s)
    (layout : OQASM.Layout program.source.sizes) :
    (program.compile layout).gates.realize.matrix.val.mulVec (OQASM.State.denote layout s) =
      OQASM.State.denote (program.compile layout).layoutOut (program.checked.expr.eval s) := by
  apply program.checked.compile_sound precise _ s hs layout
  intro x b h
  cases h

/-- The all-zero state supplied by the default executable allocation. -/
def initialState (program : NativeProgram) (precision : Nat) : OQASM.State precision program.source.sizes :=
  fun _ => .nor false 0

theorem initialState_invariant (program : NativeProgram) (precision : Nat) :
    OQASM.State.Invariant (fun _ => .nor) (program.initialState precision) := by
  constructor
  · intro p; trivial
  · intro x b h; cases h

theorem native_initial_sound {k : Nat} (program : NativeProgram)
    (precise : program.checked.expr.Precise k) :
    program.native.gates.realize.matrix.val.mulVec
      (OQASM.State.denote (OQASM.Layout.canonical program.source.sizes) (program.initialState k)) =
      OQASM.State.denote program.native.layoutOut
        (program.checked.expr.eval (program.initialState k)) :=
  program.compile_sound precise _ (program.initialState_invariant k) _

end NativeProgram

def ProgramResult.checkNative (result : ProgramResult) : Option NativeProgram := do
  let checked ← result.check (fun _ => .nor)
  pure ⟨result, checked⟩

theorem ProgramResult.checkNative_source {result : ProgramResult} {program : NativeProgram}
    (accepted : result.checkNative = some program) : program.source = result := by
  unfold checkNative at accepted
  cases hc : result.check (fun _ => .nor) with
  | none => simp [hc] at accepted
  | some checked =>
    simp only [hc, pure] at accepted
    cases accepted
    rfl

/-- Literal source program wrappers followed by finite checking and actual compilation. -/
def compileProgram (p : Prog) (flag : Flag) : Option NativeProgram := do
  let result ← transProg p flag
  match result with
  | .error => none
  | .value result => result.checkNative

/-- Explicitly repaired program wrappers followed by the same checked native backend. -/
def compileProgramExecutable (p : Prog) (flag : Flag) : Option NativeProgram := do
  let result ← transProgExecutable p flag
  match result with
  | .error => none
  | .value result => result.checkNative

/-- Acceptance retains precisely the raw circuit returned by the literal wrapper. -/
theorem compileProgram_translation {p : Prog} {flag : Flag} {program : NativeProgram}
    (accepted : compileProgram p flag = some program) :
    transProg p flag = some (.value program.source) := by
  unfold compileProgram at accepted
  cases ht : transProg p flag with
  | none => simp [ht] at accepted
  | some result => cases result with
    | error => simp [ht] at accepted
    | value result =>
      simp only [ht] at accepted
      have hs := ProgramResult.checkNative_source accepted
      simp only [hs]

/-- The explicitly repaired wrapper is connected to its actual checked result. -/
theorem compileProgramExecutable_translation {p : Prog} {flag : Flag} {program : NativeProgram}
    (accepted : compileProgramExecutable p flag = some program) :
    transProgExecutable p flag = some (.value program.source) := by
  unfold compileProgramExecutable at accepted
  cases ht : transProgExecutable p flag with
  | none => simp [ht] at accepted
  | some result => cases result with
    | error => simp [ht] at accepted
    | value result =>
      simp only [ht] at accepted
      have hs := ProgramResult.checkNative_source accepted
      simp only [hs]

end VQO.OQIMP
