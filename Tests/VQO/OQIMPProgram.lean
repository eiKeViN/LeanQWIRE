/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Native
public import VQO.OQIMP.Semantics

/-! # Whole-program allocation and actual native regressions -/

@[expose] public section
namespace Tests.VQO.OQIMPProgram
open _root_.VQO _root_.VQO.OQIMP

def localFactor (x : Nat) : CFac := .nor (.var (.l x))
def constant (base : BType) (value : Nat) : CFac := .nor (.num base (natToBits value))

def setOne : Function :=
  ⟨0, [], [(.nor .q .bl, 0), (.nor .c .bl, 1)],
    .seq (.unary (localFactor 1) .qxor (constant .bl 1))
      (.init (localFactor 0) (localFactor 1)), localFactor 0⟩
def setOneProgram : Prog := ⟨1, [(.nor .q .bl, 0)], [setOne], 0, 0⟩

def classicalOne : Function :=
  ⟨0, [], [(.nor .c .bl, 0)], .unary (localFactor 0) .qxor (constant .bl 1), localFactor 0⟩
def classicalOneProgram : Prog := ⟨1, [(.nor .q .bl, 0)], [classicalOne], 0, 0⟩

def callOne : Function :=
  ⟨1, [], [(.nor .q .bl, 1)], .call (localFactor 1) 0 [], localFactor 1⟩
def callOneProgram : Prog := ⟨1, [(.nor .q .bl, 0)], [setOne, callOne], 1, 0⟩

def literalOneResult : ProgramResult :=
  ⟨[((.l 0, 0), 3), ((.g 0, 0), 3)], 1, 0, .seq .skip (RZArith.Raw.copyto 3 2 1)⟩
def executableOneResult : ProgramResult :=
  ⟨[((.l 0, 0), 4), ((.g 0, 0), 3)], 1, 0,
    .seq (Classical.initV 1 4 (fun _ => true)) (RZArith.Raw.copyto 4 3 1)⟩
def classicalOneResult : ProgramResult :=
  ⟨[((.g 0, 0), 3)], 1, 0, .seq .skip (Classical.initV 1 3 (fun _ => true))⟩
def callOneResult : ProgramResult :=
  ⟨[((.l 1, 0), 5), ((.l 0, 0), 4), ((.g 0, 0), 3)], 1, 0,
    .seq (RZArith.Raw.sequence [Classical.initV 1 4 (fun _ => true),
      RZArith.Raw.copyto 4 5 1, (Classical.initV 1 4 (fun _ => true)).inverse])
      (RZArith.Raw.copyto 5 3 1)⟩

/-- The literal wrapper erases the compiled X and aliases the stack/output register. -/
theorem literalOne_translation : transProg setOneProgram .classic = some (.value literalOneResult) := by
  simp only [setOneProgram, setOne, transProg, transProgWithEnv, transFuns, transQExp]
  rfl

theorem executableOne_translation :
    transProgExecutable setOneProgram .classic = some (.value executableOneResult) := by
  simp only [setOneProgram, setOne, transProgExecutable, transProgExecutableWithEnv,
    transFunsExecutable, transQExp]
  rfl

theorem classicalOne_translation :
    transProgExecutable classicalOneProgram .classic = some (.value classicalOneResult) := by
  simp only [classicalOneProgram, classicalOne, transProgExecutable, transProgExecutableWithEnv,
    transFunsExecutable, transQExp]
  rfl

theorem callOne_translation :
    transProgExecutable callOneProgram .classic = some (.value callOneResult) := by
  simp only [callOneProgram, setOne, callOne, transProgExecutable, transProgExecutableWithEnv,
    transFunsExecutable, transQExp]
  rfl

theorem literalOne_native : compileProgram setOneProgram .classic = literalOneResult.checkNative := by
  unfold compileProgram
  rw [literalOne_translation]
  rfl

theorem executableOne_native :
    compileProgramExecutable setOneProgram .classic = executableOneResult.checkNative := by
  unfold compileProgramExecutable
  rw [executableOne_translation]
  rfl

theorem classicalOne_native :
    compileProgramExecutable classicalOneProgram .classic = classicalOneResult.checkNative := by
  unfold compileProgramExecutable
  rw [classicalOne_translation]
  rfl

theorem callOne_native :
    compileProgramExecutable callOneProgram .classic = callOneResult.checkNative := by
  unfold compileProgramExecutable
  rw [callOne_translation]
  rfl

def outputBit (result : Option NativeProgram) (coordinate : Nat × Nat) : Option Bool := do
  let program ← result
  let position ← RZArith.Raw.Expr.position program.source.sizes coordinate
  pure ((program.checked.expr.eval (program.initialState 0)) position).bit

def gateCount (result : Option NativeProgram) : Option Nat := do
  let program ← result
  pure program.native.gates.length

def sourceOutputBit (p : Prog) : Option Bool := do
  let env ← typeProg p
  let .value result ← evalSourceProg 2 env p | none
  pure (result 0)

example : (genVMapG [(.nor .q .bl, 9)]).1 (.g 9, 0) = stack := by decide
example : genVMapGL [(.nor .q .bl, 9)] = [((.g 9, 0), 3)] := by decide
example : (genVMapGExecutable [(.nor .q .bl, 9)]).1 (.g 9, 0) = 3 := by decide

/-- Literal extraction metadata leaves the second temporary unallocated. -/
example : ((genVarsVMap [] 4 0).1 temp1).width = 0 := by decide
example : allocationSizes [] 4 0 ⟨1, by decide⟩ = 4 := by decide
example : genVMapNL [] (.l 5) 7 3 =
    [((.l 5, 2), 9), ((.l 5, 1), 8), ((.l 5, 0), 7)] := by decide

example : (ProgramResult.checkNative ⟨[], 1, 0, .x (3, 0)⟩).isNone = true := by decide
example : (ProgramResult.checkNative ⟨[((.g 0, 0), 3)], 1, 0,
    .cu (3, 0) (.x (3, 0))⟩).isNone = true := by decide

/-- Actual source execution returns one, whereas the accepted literal circuit returns zero. -/
example : sourceOutputBit setOneProgram = some true := by decide
example : outputBit (compileProgram setOneProgram .classic) (2, 0) = some false := by
  rw [literalOne_native]; decide
example : outputBit (compileProgramExecutable setOneProgram .classic) (3, 0) = some true := by
  rw [executableOne_native]; decide

/-- Native CU(U3-X) uses the actual six-instruction control recipe. -/
example : gateCount (compileProgram setOneProgram .classic) = some 6 := by
  rw [literalOne_native]; decide
example : gateCount (compileProgramExecutable setOneProgram .classic) = some 7 := by
  rw [executableOne_native]; decide
example : outputBit (compileProgramExecutable classicalOneProgram .classic) (3, 0) = some true := by
  rw [classicalOne_native]; decide
example : gateCount (compileProgramExecutable classicalOneProgram .classic) = some 1 := by
  rw [classicalOne_native]; decide

/-- No-argument quantum calls compute/copy/uncompute and clean the function workword. -/
example : outputBit (compileProgramExecutable callOneProgram .classic) (3, 0) = some true := by
  rw [callOne_native]; decide
example : outputBit (compileProgramExecutable callOneProgram .classic) (4, 0) = some false := by
  rw [callOne_native]; decide
example : gateCount (compileProgramExecutable callOneProgram .classic) = some 14 := by
  rw [callOne_native]; decide

example {k : Nat} (program : NativeProgram) (precise : program.checked.expr.Precise k) :
    program.native.gates.realize.matrix.val.mulVec
      (OQASM.State.denote (OQASM.Layout.canonical program.source.sizes) (program.initialState k)) =
      OQASM.State.denote program.native.layoutOut
        (program.checked.expr.eval (program.initialState k)) :=
  program.native_initial_sound precise

end Tests.VQO.OQIMPProgram
