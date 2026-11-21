/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Defs

/-! # OpenQASM 2 surface syntax and checked printing

This corresponds to the surface AST in QWIRE's `QASM.v` and its `QASMPrinter.v` printer.
Parameters use exact rationals and symbolic expressions, avoiding the source's unimplemented
arbitrary-real printer. Built-in U has exactly three parameters. The printer checks lexical
identifiers, nonempty wire lists, positive register sizes and includes. Compiler errors fail the
entire rendering; logical output metadata is retained separately and printed as comments.

This module is syntax and serialization. It does not establish a parser round trip, name/scope
resolution, or the meaning assigned to an emitted program by an external OpenQASM runtime.
-/

@[expose] public section

namespace LeanQWIRE.QASM.Syntax

/-- Failures that would otherwise produce malformed or misleading assembly. -/
inductive RenderError where
  | invalidIdentifier (name : String)
  | invalidInclude (path : String)
  | emptyArguments (operation : String)
  | zeroRegister (name : String)
  | compilerError (message : String)
  | indexedGateArgument
  deriving DecidableEq, Repr

/-- OpenQASM 2 identifiers start with a lowercase ASCII letter. -/
def identifierValid (name : String) : Bool :=
  let lower := fun c : Char => decide ('a' ≤ c ∧ c ≤ 'z')
  let upper := fun c : Char => decide ('A' ≤ c ∧ c ≤ 'Z')
  let digit := fun c : Char => decide ('0' ≤ c ∧ c ≤ '9')
  let reserved := ["include", "opaque", "qreg", "creg", "gate", "if", "barrier",
    "measure", "reset", "pi", "sin", "cos", "tan", "exp", "ln", "sqrt"]
  match name.toList with
  | [] => false
  | c :: cs => lower c && cs.all (fun x => lower x || upper x || digit x || x == '_') &&
      !(reserved.contains name)

/-- Check a raw identifier before inserting it into an assembly token position. -/
def checkIdentifier (name : String) : Except RenderError String :=
  if identifierValid name then .ok name else .error (.invalidIdentifier name)

/-- Binary arithmetic available in parameter expressions. -/
inductive BinaryOp where
  | add | sub | mul | div | pow
  deriving DecidableEq, Repr

def BinaryOp.render : BinaryOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .pow => "^"

/-- Unary arithmetic available in parameter expressions. -/
inductive UnaryOp where
  | sin | cos | tan | exp | ln | sqrt | neg
  deriving DecidableEq, Repr

/-- Exact or symbolic real-valued expressions; arbitrary Lean real numbers have no computable
exact decimal representation and are deliberately absent. -/
inductive Expr where
  | rational (value : Rat)
  | natural (value : Nat)
  | pi
  | variable (name : String)
  | binary (op : BinaryOp) (left right : Expr)
  | unary (op : UnaryOp) (operand : Expr)
  deriving DecidableEq, Repr

/-- Every rational renders as an exact arithmetic expression. Parentheses around negative
integers preserve their role as a power's base. -/
def renderRational (value : Rat) : String :=
  if value.den = 1 then
    if value.num < 0 then "(" ++ toString value.num ++ ")" else toString value.num
  else "(" ++ toString value.num ++ "/" ++ toString value.den ++ ")"

/-- Parenthesized arithmetic preserves the AST independently of operator precedence. -/
def Expr.render : Expr → Except RenderError String
  | .rational q => .ok (renderRational q)
  | .natural n => .ok (toString n)
  | .pi => .ok "pi"
  | .variable name => checkIdentifier name
  | .binary op left right => do
    return "(" ++ (← left.render) ++ op.render ++ (← right.render) ++ ")"
  | .unary op operand => do
    let value ← operand.render
    return match op with
      | .neg => "(-" ++ value ++ ")"
      | .sin => "sin(" ++ value ++ ")"
      | .cos => "cos(" ++ value ++ ")"
      | .tan => "tan(" ++ value ++ ")"
      | .exp => "exp(" ++ value ++ ")"
      | .ln => "ln(" ++ value ++ ")"
      | .sqrt => "sqrt(" ++ value ++ ")"

/-- Auxiliary Boolean expressions from QWIRE's surface AST. OpenQASM 2 conditionals below use
only the standard register-equals-integer form, rather than this auxiliary language. -/
inductive BoolExpr where
  | truth | falsity
  | variable (name : String)
  | not (value : BoolExpr)
  | and (left right : BoolExpr)
  deriving DecidableEq, Repr

def BoolExpr.render : BoolExpr → Except RenderError String
  | .truth => .ok "true"
  | .falsity => .ok "false"
  | .variable name => checkIdentifier name
  | .not value => do return "(~" ++ (← value.render) ++ ")"
  | .and left right => do return "(" ++ (← left.render) ++ " && " ++ (← right.render) ++ ")"

/-- A whole quantum/classical register, or one indexed element. -/
inductive Argument where
  | register (name : String)
  | indexed (name : String) (index : Nat)
  deriving DecidableEq, Repr

def Argument.render : Argument → Except RenderError String
  | .register name => checkIdentifier name
  | .indexed name index => do return (← checkIdentifier name) ++ "[" ++ toString index ++ "]"

/-- Join a checked list of parameters, identifiers or arguments. -/
def renderList {α : Type} (render : α → Except RenderError String) (values : List α) :
    Except RenderError String := do
  return String.intercalate "," (← values.mapM render)

/-- Argument lists in OpenQASM operations must contain at least one wire. -/
def renderNonempty {α : Type} (operation : String) (render : α → Except RenderError String)
    (values : List α) : Except RenderError String :=
  match values with
  | [] => .error (.emptyArguments operation)
  | _ :: _ => renderList render values

/-- Empty optional parameter lists are normalized to absent parentheses. -/
def parameterSuffix (values : List String) : String :=
  if values.isEmpty then "" else "(" ++ String.intercalate "," values ++ ")"

/-- Primitive U/CX operations and named gate applications. -/
inductive UnitaryOp where
  | u (theta phi lambda : Expr) (target : Argument)
  | cx (control target : Argument)
  | app (name : String) (arguments : List Argument)
  | call (name : String) (parameters : List Expr) (arguments : List Argument)
  deriving DecidableEq, Repr

/-- One unitary operation, without a terminating semicolon. Built-ins use the standard `U`
and `CX` tokens and therefore need no qelib include. -/
def UnitaryOp.render : UnitaryOp → Except RenderError String
  | .u theta phi lambda target => do
    return "U(" ++ (← renderList Expr.render [theta, phi, lambda]) ++ ") " ++ (← target.render)
  | .cx control target => do return "CX " ++ (← control.render) ++ "," ++ (← target.render)
  | .app name arguments => do
    return (← checkIdentifier name) ++ " " ++ (← renderNonempty name Argument.render arguments)
  | .call name parameters arguments => do
    let checkedName ← checkIdentifier name
    let params ← parameters.mapM Expr.render
    return checkedName ++ parameterSuffix params ++ " " ++
      (← renderNonempty name Argument.render arguments)

/-- Gate declaration bodies use formal wire names, never indexed register references. -/
def Argument.isFormal : Argument → Bool
  | .register _ => true
  | .indexed _ _ => false

/-- Syntactic wire restriction for operations within a gate declaration. -/
def UnitaryOp.formalArguments : UnitaryOp → Bool
  | .u _ _ _ target => target.isFormal
  | .cx control target => control.isFormal && target.isFormal
  | .app _ args | .call _ _ args => args.all Argument.isFormal

/-- Quantum operations allowed at top level and inside a classical conditional. -/
inductive QuantumOp where
  | unitary (operation : UnitaryOp)
  | measure (source target : Argument)
  | reset (target : Argument)
  deriving DecidableEq, Repr

/-- One quantum operation, without a terminating semicolon. -/
def QuantumOp.render : QuantumOp → Except RenderError String
  | .unitary op => op.render
  | .measure source target => do
    return "measure " ++ (← source.render) ++ " -> " ++ (← target.render)
  | .reset target => do return "reset " ++ (← target.render)

/-- Only unitary operations and barriers are permitted inside a gate declaration. -/
inductive GateOp where
  | unitary (operation : UnitaryOp)
  | barrier (parameters : List String)
  deriving DecidableEq, Repr

def GateOp.render : GateOp → Except RenderError String
  | .unitary op => do
    if !op.formalArguments then throw .indexedGateArgument
    return "  " ++ (← op.render) ++ ";\n"
  | .barrier parameters => do
    return "  barrier " ++ (← renderNonempty "barrier" checkIdentifier parameters) ++ ";\n"

/-- Quantum and classical register declarations. -/
inductive Declaration where
  | qreg (name : String) (size : Nat)
  | creg (name : String) (size : Nat)
  deriving DecidableEq, Repr

def renderRegister (keyword name : String) (size : Nat) : Except RenderError String := do
  let checkedName ← checkIdentifier name
  if size = 0 then throw (.zeroRegister name)
  return keyword ++ " " ++ checkedName ++ "[" ++ toString size ++ "];\n"

def Declaration.render : Declaration → Except RenderError String
  | .qreg name size => renderRegister "qreg" name size
  | .creg name size => renderRegister "creg" name size

/-- All QWIRE surface statements, including explicit logical-output and compiler-error metadata. -/
inductive Statement where
  | declaration (decl : Declaration)
  | gate (name : String) (parameters : Option (List String)) (arguments : List String)
      (body : List GateOp)
  | opaque (name : String) (parameters : Option (List String)) (arguments : List String)
  | quantum (operation : QuantumOp)
  | conditional (register : String) (value : Nat) (operation : QuantumOp)
  | barrier (arguments : List Argument)
  | output (arguments : List Argument)
  | error (message : String)
  deriving DecidableEq, Repr

/-- Render formal parameter names, preserving the optional-list API of the source syntax. -/
def renderParameters (parameters : Option (List String)) : Except RenderError String := do
  return parameterSuffix (← parameters.getD [] |>.mapM checkIdentifier)

/-- Printing a source error returns a structured failure instead of assembly containing an error
message. Output metadata uses a valid comment, without pretending to be an OpenQASM instruction. -/
def Statement.render : Statement → Except RenderError String
  | .declaration decl => decl.render
  | .gate name parameters arguments body => do
    return "gate " ++ (← checkIdentifier name) ++ (← renderParameters parameters) ++ " " ++
      (← renderNonempty "gate" checkIdentifier arguments) ++ " {\n" ++
      String.join (← body.mapM GateOp.render) ++ "}\n"
  | .opaque name parameters arguments => do
    return "opaque " ++ (← checkIdentifier name) ++ (← renderParameters parameters) ++ " " ++
      (← renderNonempty "opaque" checkIdentifier arguments) ++ ";\n"
  | .quantum op => do return (← op.render) ++ ";\n"
  | .conditional register value op => do
    return "if(" ++ (← checkIdentifier register) ++ "==" ++ toString value ++ ") " ++
      (← op.render) ++ ";\n"
  | .barrier arguments => do
    return "barrier " ++ (← renderNonempty "barrier" Argument.render arguments) ++ ";\n"
  | .output arguments => do return "// output: " ++ (← renderList Argument.render arguments) ++ "\n"
  | .error message => .error (.compilerError message)

/-- A full source program with explicit include files. -/
structure Program where
  includes : List String := ["qelib1.inc"]
  statements : List Statement
  deriving DecidableEq, Repr

/-- Source text plus logical output interfaces retained outside the assembly language. -/
structure Rendered where
  source : String
  outputs : List (List Argument)
  deriving DecidableEq, Repr

/-- Include filenames cannot inject string delimiters, control characters, or new statements. -/
def renderInclude (path : String) : Except RenderError String :=
  if !path.isEmpty && path.toList.all (fun c =>
      decide (32 ≤ c.toNat ∧ c.toNat ≤ 126) && c != '"' && c != '\\') then
    .ok ("include \"" ++ path ++ "\";\n")
  else .error (.invalidInclude path)

/-- Serialize only after all statements and include paths pass their local lexical checks. -/
def Program.render (program : Program) : Except RenderError Rendered := do
  let includes ← program.includes.mapM renderInclude
  let statements ← program.statements.mapM Statement.render
  let outputs := program.statements.filterMap fun statement =>
    match statement with | .output args => some args | _ => none
  return ⟨"OPENQASM 2.0;\n" ++ String.join includes ++ String.join statements, outputs⟩

/-- Convenience wrapper for consumers requiring only source text. -/
def Program.renderString (program : Program) : Except RenderError String := do
  return (← program.render).source

/-- Source compilation errors cannot be printed as successful assembly. -/
@[simp]
theorem Statement.render_error (message : String) :
    (Statement.error message).render = .error (.compilerError message) := rfl

/- Negative rationals and exact pi fractions are executable serializer regressions. -/
#guard decide ((Expr.binary .pow (.rational (-2)) (.natural 2)).render = .ok "((-2)^2)")
#guard decide ((Expr.rational (1 / 3)).render = .ok "(1/3)")
#guard decide ((Expr.binary .div .pi (.natural 2)).render = .ok "(pi/2)")
#guard decide ((Expr.unary .sin (.variable "theta")).render = .ok "sin(theta)")

/-- Complete representative program exercising declaration, parameters, gates, conditional
reset, measurement, barriers, opaque operations, and preserved logical output metadata. -/
def exampleProgram : Program where
  statements := [
    .declaration (.qreg "q" 2), .declaration (.creg "c" 2),
    .gate "phase" (some ["theta"]) ["a"] [
      .unitary (.u (.natural 0) (.natural 0) (.variable "theta") (.register "a")),
      .barrier ["a"]],
    .opaque "blackbox" none ["a"],
    .quantum (.unitary (.call "phase" [.binary .div .pi (.natural 2)] [.indexed "q" 0])),
    .quantum (.unitary (.cx (.indexed "q" 0) (.indexed "q" 1))),
    .quantum (.measure (.indexed "q" 1) (.indexed "c" 1)),
    .conditional "c" 2 (.reset (.indexed "q" 0)),
    .barrier [.register "q"], .output [.indexed "c" 1, .indexed "q" 0]]

#guard decide (exampleProgram.renderString = .ok
    ("OPENQASM 2.0;\ninclude \"qelib1.inc\";\nqreg q[2];\ncreg c[2];\n" ++
    "gate phase(theta) a {\n  U(0,0,theta) a;\n  barrier a;\n}\n" ++
    "opaque blackbox a;\nphase((pi/2)) q[0];\nCX q[0],q[1];\n" ++
    "measure q[1] -> c[1];\nif(c==2) reset q[0];\nbarrier q;\n// output: c[1],q[0]\n"))

#guard decide ((exampleProgram.render.toOption.map Rendered.outputs) =
    some [[.indexed "c" 1, .indexed "q" 0]])
#guard decide ((Statement.quantum (.unitary (.app "bad;name" [.register "q"]))).render =
    .error (.invalidIdentifier "bad;name"))
#guard decide ((Declaration.qreg "q" 0).render = .error (.zeroRegister "q"))
#guard decide ((Statement.barrier []).render = .error (.emptyArguments "barrier"))
#guard decide (renderInclude "bad\"; reset q;" = .error (.invalidInclude "bad\"; reset q;"))
#guard decide (({ includes := [], statements := [.error "unsupported operation"] } : Program).render =
    .error (.compilerError "unsupported operation"))

#guard decide ((Statement.opaque "blackbox" (some []) ["a"]).render = .ok "opaque blackbox a;\n")
#guard decide ((GateOp.unitary (.cx (.indexed "q" 0) (.register "a"))).render =
    .error .indexedGateArgument)
#guard decide ((Expr.variable "pi").render = .error (.invalidIdentifier "pi"))
#guard decide ((Expr.binary .add (.unary .exp (.natural 0))
    (.unary .sqrt (.rational (1 / 4)))).render = .ok "(exp(0)+sqrt((1/4)))")

end LeanQWIRE.QASM.Syntax
