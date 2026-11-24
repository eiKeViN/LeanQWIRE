/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Layout
public import VQO.OQIMP.Compiler
public import VQO.OQIMP.Typing

/-! # Function and whole-program compilation

`transFuns`, `transProg` and `progToSQIR` retain the literal source wrappers,
including the discarded function circuit and mismatched global register starts.
`transProgExecutable` is an explicit refinement: it retains compiled bodies,
allocates every quantum local, initializes global classical bindings, uses global
size-map keys, and starts global registers at 3. It also retains main's compiled
body when its result is classical. These repairs are not a source-equivalence
theorem. All expression compilation still uses the literal `transQExp`.
-/

@[expose] public section
namespace VQO.OQIMP
open VQO.RZArith

structure FunctionCompilation where
  allocations : Allocations
  stackSize : Nat
  functions : FMapCompiled

/-- Literal source lookup, whose first binding wins. -/
def lookupFMap (functions : FMapCompiled) (name : Nat) : Option CompiledFunction :=
  FMap.find name functions

def transFuns (fv : FEnv) (size sn temp temp1 stack : Nat) (fl : Flag)
    (r : CStore) (es : EStore) (smap : QVar → Nat) (vmap : WireMap)
    (allocations : Allocations) (next : Nat) (functions : FMapCompiled) :
    List Function → Option (Value FunctionCompilation)
  | [] => some (.value ⟨allocations, sn, functions⟩)
  | f :: rest => do
    let info ← FMap.find f.name fv
    let result ← transQExp size (genSMapL f.locals smap) (genVMapL f.locals vmap next)
      info.env fl (initCStore r f.locals) temp temp1 stack 0 functions
      (initEStore es f.locals) (initEStore es f.locals) f.body
    match result with
    | .error => pure .error
    | .value (none, _, store, es') =>
      let compiled : CompiledFunction := ⟨f.result, .skip, genSMapL f.locals smap,
        genVMapL f.locals vmap next, info.env, store⟩
      transFuns fv size sn temp temp1 stack fl r es' smap vmap allocations next
        ((f.name, compiled) :: functions) rest
    | .value (some _, sn', store, es') =>
      let (allocations', next') := genVMapLL f.locals allocations next
      let compiled : CompiledFunction := ⟨f.result, .skip, genSMapL f.locals smap,
        genVMapL f.locals vmap next, info.env, store⟩
      transFuns fv size (max sn sn') temp temp1 stack fl r es' smap
        (genVMapL f.locals vmap next) allocations' next' ((f.name, compiled) :: functions) rest

/-- The named refinement retains the expression compiler's actual result. -/
def transFunsExecutable (fv : FEnv) (size sn temp temp1 stack : Nat) (fl : Flag)
    (r : CStore) (es : EStore) (smap : QVar → Nat) (vmap : WireMap)
    (allocations : Allocations) (next : Nat) (functions : FMapCompiled) :
    List Function → Option (Value FunctionCompilation)
  | [] => some (.value ⟨allocations, sn, functions⟩)
  | f :: rest => do
    let info ← FMap.find f.name fv
    let localMap := genVMapL f.locals vmap next
    let result ← transQExp size (genSMapL f.locals smap) localMap info.env fl
      (initCStore r f.locals) temp temp1 stack 0 functions
      (initEStore es f.locals) (initEStore es f.locals) f.body
    match result with
    | .error => pure .error
    | .value (circuit, sn', store, es') =>
      let (allocations', next') := genVMapLL f.locals allocations next
      let compiled : CompiledFunction := ⟨f.result, circuit.getD .skip,
        genSMapL f.locals smap, localMap, info.env, store⟩
      transFunsExecutable fv size (max sn sn') temp temp1 stack fl r es' smap localMap
        allocations' next' ((f.name, compiled) :: functions) rest

structure ProgramResult where
  allocations : Allocations
  size : Nat
  stackSize : Nat
  body : Raw.Expr

/-- Literal `trans_prog'`, including its distinct error and missing-lookup paths. -/
def transProgWithEnv (p : Prog) (flag : Flag) (fv : FEnv) :
    Option (Value ProgramResult) := do
  let (vmap, next) := genVMapG p.globals
  let result ← transFuns fv p.size 0 temp temp1 stack flag [] (initEStoreG p.globals)
    (genSMapL p.globals (fun _ => 0)) vmap (genVMapGL p.globals) next [] p.functions
  match result with
  | .error => pure .error
  | .value compiled =>
    let main ← lookupFMap compiled.functions p.main
    let result ← parFindVarCheck main.sizeMap main.env p.size main.store main.result
    match result with
    | .error => pure .error
    | .value coordinate =>
      let ty ← FMap.find coordinate.1 main.env
      if isQ ty then
        pure (.value ⟨compiled.allocations, p.size, compiled.stackSize,
          .seq main.circuit (Raw.copyto (main.wireMap coordinate)
            (vmap (.g p.result, 0)) (getSize p.size (getCT ty)))⟩)
      else
        let value ← FMap.find coordinate main.store
        pure (.value ⟨[((.g p.result, 0), vmap (.g p.result, 0))], p.size,
          compiled.stackSize, Classical.initV (getSize p.size (getCT ty))
            (vmap (.g p.result, 0)) value⟩)

def transProg (p : Prog) (flag : Flag) : Option (Value ProgramResult) := do
  let fv ← typeProg p
  transProgWithEnv p flag fv

def genSMapG : List (Ty × Nat) → (QVar → Nat) → (QVar → Nat)
  | [], smap => smap
  | (t, x) :: rest, smap => qupdate (genSMapG rest smap) (.g x) (getTypeNum t)

def initCStoreG : List (Ty × Nat) → CStore
  | [] => []
  | (t, x) :: rest => initCStoreN (initCStoreG rest) (.g x) (getTypeNum t)

def transProgExecutableWithEnv (p : Prog) (flag : Flag) (fv : FEnv) :
    Option (Value ProgramResult) := do
  let (vmap, next) := genVMapGExecutable p.globals
  let result ← transFunsExecutable fv p.size 0 temp temp1 stack flag (initCStoreG p.globals)
    (initEStoreG p.globals) (genSMapG p.globals (fun _ => 0)) vmap
    (genVMapGL p.globals) next [] p.functions
  match result with
  | .error => pure .error
  | .value compiled =>
    let main ← lookupFMap compiled.functions p.main
    let result ← parFindVarCheck main.sizeMap main.env p.size main.store main.result
    match result with
    | .error => pure .error
    | .value coordinate =>
      let ty ← FMap.find coordinate.1 main.env
      if isQ ty then
        pure (.value ⟨compiled.allocations, p.size, compiled.stackSize,
          .seq main.circuit (Raw.copyto (main.wireMap coordinate)
            (vmap (.g p.result, 0)) (getSize p.size (getCT ty)))⟩)
      else
        let value ← FMap.find coordinate main.store
        pure (.value ⟨compiled.allocations, p.size, compiled.stackSize,
          .seq main.circuit (Classical.initV (getSize p.size (getCT ty))
            (vmap (.g p.result, 0)) value)⟩)

/-- Explicit repairs to the program wrappers; expression recipes remain literal. -/
def transProgExecutable (p : Prog) (flag : Flag) : Option (Value ProgramResult) := do
  let fv ← typeProg p
  transProgExecutableWithEnv p flag fv

/-- Metadata counterpart of source `prog_to_sqir`; native emission is in `Native`. -/
structure SQIRProgram where
  qubits : Nat
  size : Nat
  body : Raw.Expr
  vars : SourceVars
  inverseAddress : Nat → Nat × Nat

def progToSQIR (p : Prog) (flag : Flag) : Option SQIRProgram := do
  let result ← transProg p flag
  match result with
  | .error => none
  | .value result =>
    let (vars, qubits) := genVarsVMap result.allocations result.size result.stackSize
    pure ⟨qubits, result.size, result.body, vars, avsGen result.size result.allocations.length⟩

end VQO.OQIMP
