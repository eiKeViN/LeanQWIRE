import LeanQWIRE.QASM.Dynamic
import LeanQWIRE.QASM.Reversible
import LeanQWIRE.Oracle.ArithmeticExport

/-! Export actual compiler outputs for the optional independent OpenQASM validation script. -/

open LeanQWIRE LeanQWIRE.Oracle LeanQWIRE.QASM

def sample : BoolExpr 2 := .xor (.and (.var 0) (.not (.var 1))) (.var 0)

/-- Mixed computational input allocation exercises the dynamic, rather than static, backend. -/
def prepare : (w : Wire) → w.Basis → Dynamic .unit w
  | .unit, _ => .id .unit
  | .bit, b => .new b
  | .qubit, b => .init b
  | .tensor a b, p => .seq (.relabel (WireIso.unitLeft .unit).symm)
      (.par (prepare a p.1) (prepare b p.2))

def namedControl : Dynamic .unit
    (.tensor .qubit (.tensor .bit (.tensor .qubit (.tensor .qubit .qubit)))) :=
  .seq (prepare _ (true, true, true, true, false))
    (.seq (.par (.id .qubit) (.par (.id .bit)
      (.par (.id .qubit) (.par (.id .qubit) (.static (.single .h))))))
      (.namedUnitary nestedControlExample))

def saveDynamic {w : Wire} (directory : System.FilePath) (name : String)
    (program : Dynamic .unit w) : IO Unit := do
  match program.toOpenQASM with
  | .error _ => throw (IO.userError s!"Failed to export {name}")
  | .ok result => IO.FS.writeFile (directory / s!"{name}.qasm") result.source

def main (args : List String) : IO Unit := do
  let directory ← match args with
    | [path] => pure (System.FilePath.mk path)
    | _ => throw (IO.userError "Usage: lake env lean --run scripts/ExportFixtures.lean OUTPUT_DIRECTORY")
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "boolean.qasm") sample.toOpenQASM.source
  IO.FS.writeFile (directory / "ripple.qasm") (Arithmetic.rippleToOpenQASM 1).source
  saveDynamic directory "coin" DynamicExamples.coin
  saveDynamic directory "branch" DynamicExamples.branch
  saveDynamic directory "nested" DynamicExamples.nested
  saveDynamic directory "bnot" DynamicExamples.negate
  saveDynamic directory "named-control" namedControl
  IO.println "Wrote actual compiler outputs"
