module

import VQO.OQIMP.ClassicalEvaluation

/-! Independent OQIMP evaluator regressions, including literal upstream defects. -/

namespace Tests.VQO.OQIMPSemantics
open VQO.OQIMP

def observe (size : Nat) (x : QVar × Nat) (r : Option (Value Store)) : Option (Option Nat) :=
  match r with
  | none => none
  | some .error => some none
  | some (.value s) => do
    let h ← FMap.find x s
    let v ← h.head?
    pure (some (bitsToNat v size))

def constant (n : Nat) : CFac := .nor (.num .nat (natToBits n))
def variableRef (x : Nat) : CFac := .nor (.var (.l x))
def classicalEnv : BEnv := [(.l 0, .nor .c .nat), (.l 1, .nor .c .nat), (.l 2, .nor .c .nat)]
def initial : Store := [((.l 0, 0), [natToBits 0]), ((.l 1, 0), [natToBits 1]), ((.l 2, 0), [natToBits 2])]

example : semFactor 4 [] (.var (.l 0)) = none := rfl
example : semFactor 4 [((.l 0, 0), [])] (.var (.l 0)) = none := rfl
example : (semFactor 4 [] (.num .fixedP (natToBits 1))).map (fun f => bitsToNat f 4) = some 8 := by decide
example : (semFactor 4 [] (.num .bl (natToBits 3))).map (fun f => bitsToNat f 4) = some 1 := by decide

example : semCFac (fun _ => 2) 3 [] (.index (.l 0) (.num .nat (natToBits 2))) = some .error := rfl
example : semCFac (fun _ => 2) 3 [] (.index (.l 0) (.num .nat (natToBits 1))) = none := rfl
example : parEvalCFac (fun _ => 2) [] 3 [] (.index (.l 0) (.num .nat (natToBits 2))) = none := rfl
example : parEvalCFacCheck (fun _ => 2) [] 3 [] (.index (.l 0) (.num .nat (natToBits 2))) = some .error := rfl
example : parEvalFC [(.l 0, .nor .q .nat)] 3 [((.l 0, 0), natToBits 1)] (.var (.l 0)) = none := rfl

def binary : QExp := .binary (variableRef 0) .nadd (variableRef 1) (variableRef 2)

/-- Literal upstream reads y=1 twice; the independent corrected reference reads z=2. -/
example : observe 3 (.l 0, 0) (evalSourceQExp 1 (fun _ => 1) [] classicalEnv 3 initial binary) = some (some 2) := by decide
example : observe 3 (.l 0, 0) (evalQExp 1 (fun _ => 1) [] classicalEnv 3 initial binary) = some (some 3) := by decide

def literalBinaryOutput : Store :=
  FMap.add (.l 0, 0) [applyBin .nadd 3 .nat (natToBits 0) (natToBits 1) (natToBits 1), natToBits 0] initial

example : SourceSemQExp (fun _ => 1) [] classicalEnv 3 initial binary (.value literalBinaryOutput) := by
  apply evalAtomic_sound
  rfl

/-- A singleton inverse really empties a history; subsequent reads are unavailable. -/
example : observe 3 (.l 0, 0) (evalQExp 2 (fun _ => 1) [] classicalEnv 3 initial (.inv (variableRef 0))) = none := rfl

def restored : QExp := .seq (.unary (variableRef 0) .nadd (constant 3)) (.inv (variableRef 0))
example : observe 3 (.l 0, 0) (evalQExp 4 (fun _ => 1) [] classicalEnv 3 initial restored) = some (some 0) := by decide

/-- The source loop reads i=0,1,2 and restores i's original history afterwards. -/
def loop : QExp := .for 1 (constant 3) (.unary (variableRef 0) .nadd (variableRef 1))
example : observe 3 (.l 0, 0) (evalQExp 12 (fun _ => 1) [] classicalEnv 3 initial loop) = some (some 3) := by decide
example : observe 3 (.l 1, 0) (evalQExp 12 (fun _ => 1) [] classicalEnv 3 initial loop) = some (some 1) := by decide
example : evalQExp 0 (fun _ => 1) [] classicalEnv 3 initial loop = none := rfl

/-- The raw binary sum exposes its carry above the supplied width. -/
example : applyBin .nadd 1 .nat (natToBits 0) (natToBits 1) (natToBits 1) 1 = true := rfl

def incrementInfo : FunctionInfo where
  args := [(.c, .nat, 8)]
  locals := [(.nor .c .nat, 9)]
  body := .unary (variableRef 8) .nadd (constant 1)
  env := [(.l 8, .nor .c .nat), (.l 9, .nor .c .nat)]
  result := variableRef 8

def callIncrement : QExp := .call (variableRef 0) 0 [constant 5]
example : observe 3 (.l 0, 0) (evalQExp 4 (fun _ => 1) [(0, incrementInfo)] classicalEnv 3 initial callIncrement) = some (some 6) := by decide
/-- Function-local mutations are discarded on return, as required by `sem_qexp_call_some`. -/
example : observe 3 (.l 8, 0) (evalQExp 4 (fun _ => 1) [(0, incrementInfo)] classicalEnv 3 initial callIncrement) = none := by decide
example : observe 3 (.l 1, 0) (evalQExp 4 (fun _ => 1) [(0, incrementInfo)] classicalEnv 3 initial callIncrement) = some (some 1) := by decide

def mainInfo : FunctionInfo where
  args := []
  locals := []
  body := .skip
  env := [(.g 0, .nor .c .nat)]
  result := variableRef 0
def simpleProgram : Prog where
  size := 3
  globals := [(.nor .c .nat, 0)]
  functions := []
  main := 0
  result := 0

/-- Literal source initialization of globals uses L tags, despite the G-tagged type environment. -/
example : (evalSourceProg 2 [(0, mainInfo)] simpleProgram).map
    (fun v => match v with | .error => none | .value bits => some (bitsToNat bits 3)) = some (some 0) := by decide
example : (evalSourceProg 2 [(0, {mainInfo with result := .nor (.var (.g 0))})] simpleProgram).map
    (fun v => match v with | .error => none | .value bits => some (bitsToNat bits 3)) = none := by decide

end Tests.VQO.OQIMPSemantics
