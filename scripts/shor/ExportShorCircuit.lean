import Lean
import SQIR.Shor.ExtrShor.ExecutablePlan
import SQIR.Shor.Main.Execution
import SQIR.Shor.CompleteResources

/-! Generate the proved exact-angle Shor gate plan and OpenQASM.

Usage: lake env lean --run scripts/shor/ExportShorCircuit.lean N a PREFIX [precision]
The optional precision override is for circuit experiments; the default is the
verified estimatorWidth N. Noncoprime bases return their checked classical factor.
-/
open Lean SQIR SQIR.Shor

def coefficient (q : Rat) : Json := Json.arr #[toJson q.num, toJson q.den]

def gateJson {n : Nat} : SymbolicNative.Gate n → Json
  | .single q a b c => Json.mkObj [("op",toJson "u3"),("target",toJson q.val),
      ("theta",coefficient a),("phi",coefficient b),("lambda",coefficient c)]
  | .cnot c t _ => Json.mkObj [("op",toJson "cx"),("control",toJson c.val),("target",toJson t.val)]

def renderOrThrow {α : Type} (x : Except QWIRE.QASM.Syntax.RenderError α) : IO α :=
  match x with
  | .ok value => pure value
  | .error e => throw (IO.userError (reprStr e))

def main (args : List String) : IO Unit := do
  let (number,base,outputStem,precision) ← match args with
    | [N,a,outputStem] => pure (N,a,outputStem,none)
    | [N,a,outputStem,m] => pure (N,a,outputStem,some m)
    | _ => throw (IO.userError "Usage: ExportShorCircuit N a PREFIX [precision]")
  let some N := number.toNat? | throw (IO.userError "N must be a natural number")
  let some a := base.toNat? | throw (IO.userError "a must be a natural number")
  if N < 2 || a == 0 || N ≤ a then throw (IO.userError "Require N>1 and 0<a<N")
  let n := arithmeticWidth N
  let m ← match precision with
    | none => pure (estimatorWidth N)
    | some s => match s.toNat? with
      | some m => pure m
      | none => throw (IO.userError "Precision must be a natural number")
  if a.gcd N != 1 then
    let factor := Execution.process N m ⟨a,0⟩
    let result := Json.mkObj [("format",toJson "leanqwire-shor-native-v1"),
      ("status",toJson "classical-factor"),("modulus",toJson N),("base",toJson a),
      ("precision",toJson m),("factor",toJson factor)]
    IO.FS.writeFile (outputStem++".json") result.compress
    IO.println result.compress
    return
  let w := Arithmetic.Modular.workspace n
  let gates := Executable.circuit m n a N
  let qubits := m+(n+w)
  let counts := gates.foldl (fun (s,c) g => match g with
    | .single .. => (s+1,c)
    | .cnot .. => (s,c+1)) (0,0)
  let header := Json.mkObj [("format",toJson "leanqwire-shor-native-v1"),
    ("status",toJson "quantum-circuit"),("modulus",toJson N),("base",toJson a),
    ("dataWidth",toJson n),("workspace",toJson w),("precision",toJson m),
    ("qubits",toJson qubits),("gateCount",toJson (counts.1+counts.2)),
    ("provedGateUpperBound",toJson (ResourceBounds.circuitBudget m n)),
    ("singleCount",toJson counts.1),("cnotCount",toJson counts.2)]
  IO.FS.withFile (outputStem++".json") .write fun out => do
    let h := header.compress
    out.putStr (h.dropEnd 1).toString
    out.putStr ",\"gates\":["
    let mut first := true
    for g in gates do
      if !first then out.putStr ","
      first := false
      out.putStr (gateJson g).compress
    out.putStr "]}\n"
  IO.FS.withFile (outputStem++".qasm") .write fun out => do
    let declarations : QWIRE.QASM.Syntax.Program := { includes := [], statements :=
      [.declaration (.qreg "q" qubits)] ++
        (if m = 0 then [] else [.declaration (.creg "c" m)]) }
    out.putStr (← renderOrThrow declarations.renderString)
    for g in gates do
      out.putStr ((← renderOrThrow (Assembly.encodeGate g).render)++";\n")
    for op in Assembly.measurementOps m do
      out.putStr (← renderOrThrow op.render)
  IO.println header.compress
