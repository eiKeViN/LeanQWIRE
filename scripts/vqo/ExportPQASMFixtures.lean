import Lean
import VQO.PQASM.Examples
import VQO.PQASM.TypeCheck
import VQO.PQASM.Domain
import Mathlib.Data.Fin.Rev

/-! Export actual PQASM compiler outputs. Independent expected matrices live in
`scripts.vqo.check_pqasm_fixtures`; source mode acceptance and local symbolic
readiness are recorded separately from physical inverse correctness. -/

open Lean SQIR.Shor VQO

namespace VQOPQASMExport
open PQASM

def coefficient (q : Rat) : Json := toJson [toJson q.num, toJson q.den]

def gateJson {n : Nat} : SymbolicNative.Gate n → Json
  | .single q a b c => Json.mkObj [("op", toJson "u3"), ("target", toJson q.val),
      ("theta", coefficient a), ("phi", coefficient b), ("lambda", coefficient c)]
  | .cnot c t _ => Json.mkObj [("op", toJson "cx"),
      ("control", toJson c.val), ("target", toJson t.val)]

def positions {r : Nat} (sizes : Fin r → Nat) : List (Pos sizes) :=
  (List.finRange r).flatMap fun x => (List.finRange (sizes x)).map fun i => ⟨x, i⟩

def field (name : String) (value : Nat) : String × Json := (name, toJson value)

def sample {n : Nat} (input : Nat) : State 7 (![n,1] : Fin 2 → Nat) := fun p =>
  if p.1 = 1 then .phi (2*n+1 : Nat) (37 : Nat)
  else .nor (input.testBit p.2.val) (2*p.2.val+1 : Nat)

/-- The gates are taken only from actual compiler results. Forward and syntax
inverse are compiled independently; the physical dagger uses the native API. -/
def nativeCase (n : Nat) (name kind : String) (source : Raw.Expr)
    (expectedSourceAccepted requireReady : Bool) (fields : List (String × Json))
    (inverse : Bool := false) (reversed : Bool := true) : IO Json := do
  let sizes : Fin 2 → Nat := ![n,1]
  let some forward := source.elaborate sizes
    | throw (IO.userError ("Bounds rejected PQASM fixture: " ++ name))
  let e := if inverse then forward.inverse else forward
  let env : ModeEnv 2 := ![.nor, .had 0]
  let layout := if reversed then (OQASM.Layout.canonical sizes).trans Fin.revPerm
      else OQASM.Layout.canonical sizes
  let some out := Compiler.compile layout e
    | throw (IO.userError ("Compiler rejected PQASM fixture: " ++ name))
  let some original := Compiler.compile layout forward
    | throw (IO.userError ("Compiler rejected forward PQASM fixture: " ++ name))
  let inputs := List.range (2^n)
  let ready := inputs.map fun input => Domain.check e (sample input)
  let ps := positions sizes
  return Json.mkObj ([("name", toJson name), ("kind", toJson kind),
    ("qubits", toJson (OQASM.width sizes)), ("targetSize", toJson n),
    ("phaseBits", toJson (7 : Nat)), ("phiSpectators", toJson [n]),
    ("inputs", toJson inputs), ("inputReady", toJson ready),
    ("requireReady", toJson requireReady),
    ("sourceAccepted", toJson (e.inferMode env).isSome),
    ("expectedSourceAccepted", toJson expectedSourceAccepted),
    ("inverse", toJson inverse), ("reversed", toJson reversed),
    ("inputLayout", toJson (ps.map fun p => (layout p).val)),
    ("outputLayout", toJson (ps.map fun p => (out.layoutOut p).val)),
    ("gateCount", toJson out.gates.length), ("gates", toJson (List.map gateJson out.gates))] ++
    (if inverse then [("physicalDaggerGates", toJson (List.map gateJson original.gates.dagger))] else []) ++ fields)

def prefixProgram : Raw.Expr := Raw.sequence [
  .h (0,0), .h (0,1), .h (0,2), .oqasm (.rz 3 (0,0)),
  .oqasm (.rrz 4 (0,1)), .oqasm (.rz 2 (0,2))]

def rotationFields : List (String × Json) := [field "prefix" 3,
  ("rotations", toJson ([Json.mkObj [field "target" 0, field "power" 3, ("sign", toJson (1 : Int))],
    Json.mkObj [field "target" 1, field "power" 4, ("sign", toJson (-1 : Int))],
    Json.mkObj [field "target" 2, field "power" 2, ("sign", toJson (1 : Int))]] : List Json))]

def cases : IO (List Json) := do
  let mut result := []
  for reversed in [false,true] do
    result := result ++ [← nativeCase 3 s!"prefix-had-rz-rrz-layout-{reversed}" "prefix-phase"
      prefixProgram true true rotationFields false reversed]
  result := result ++ [← nativeCase 3 "prefix-syntax-inverse" "prefix-phase"
    prefixProgram false true rotationFields true]
  result := result ++ [← nativeCase 3 "prefix-physical-roundtrip" "identity"
    (.seq prefixProgram prefixProgram.inverse) false true []]
  for n in [1,2,3,4] do
    for b in List.range (n+1) do
      result := result ++ [← nativeCase n s!"appx-qft-{n}-cut-{b}" "appx-qft"
        (Raw.appx_QFT 0 b n n) (decide (n = 1 ∨ n ≤ b)) true
        [field "cut" b, field "stop" n, field "size" n]]
  result := result ++ [← nativeCase 4 "appx-qft-partial-prefix" "appx-qft"
    (Raw.appx_QFT 0 0 2 4) false true [field "cut" 0, field "stop" 2, field "size" 4]]
  result := result ++ [← nativeCase 4 "appx-qft-partial-cut" "appx-qft"
    (Raw.appx_QFT 0 1 3 4) false true [field "cut" 1, field "stop" 3, field "size" 4]]
  for b in [0,1,2,3] do
    result := result ++ [← nativeCase 3 s!"appx-qft-syntax-inverse-cut-{b}" "appx-qft"
      (Raw.appx_QFT 0 b 3 3) (decide (3 ≤ b)) false
      [field "cut" b, field "stop" 3, field "size" 3] true]
  for b in [0,1,2,4,5] do
    result := result ++ [← nativeCase 5 s!"many-cr-offset-cut-{b}" "many-cr"
      (.oqasm (Raw.many_CR 0 b 4 1)) true true
      [field "cut" b, field "offset" 1, field "count" 4]]
  result := result ++ [← nativeCase 5 "many-cr-syntax-inverse" "many-cr"
    (.oqasm (Raw.many_CR 0 0 4 1)) true true
    [field "cut" 0, field "offset" 1, field "count" 4] true]
  for n in [1,2,3] do
    result := result ++ [← nativeCase n s!"half-k-graph-{n}" "half-k"
      (Raw.half_k_graph 0 3 n) (decide (n = 1)) true [field "rotation" 3]]
    result := result ++ [← nativeCase n s!"half-k-syntax-inverse-{n}" "half-k"
      (Raw.half_k_graph 0 3 n) true true [field "rotation" 3] true]
  result := result ++ [← nativeCase 3 "embedded-oqasm-virtual-layout" "embedded-layout"
    (Raw.sequence [.oqasm (.seq (.rev 0) (.x (0,0))), .h (0,0)]) true true []]
  return result

def rejections : List Json :=
  let sizes : Fin 2 → Nat := ![2,1]
  let bad := Raw.Expr.h (0,2)
  let p : Pos sizes := ⟨0,⟨0,by decide⟩⟩
  let arbitrary : State 7 sizes := fun _ => .phi 3 37
  let unsafeH := Expr.h p
  let rotated := Expr.seq (.h p) (.seq (.oqasm (.rz 3 p)) (.h p));
  [Json.mkObj [("name", toJson "out-of-bounds-h"), ("stage", toJson "bounds"),
      ("rejected", toJson ((bad.elaborate sizes).isNone))],
   Json.mkObj [("name", toJson "arbitrary-phi-h"), ("stage", toJson "domain"),
      ("rejected", toJson (!(Domain.check unsafeH arbitrary)))],
   Json.mkObj [("name", toJson "h-rz-h-general-phi"), ("stage", toJson "domain"),
      ("rejected", toJson (!(Domain.check rotated (sample 0))))]]

def symbolicInverseCounterexample : Bool :=
  let sizes : Fin 2 → Nat := ![1,1]
  let p : Pos sizes := ⟨0,⟨0,by decide⟩⟩
  let preparation : Expr sizes := .seq (.h p) (.oqasm (.rz 3 p))
  let e : Expr sizes := .h p
  let s := preparation.eval (sample 0)
  decide (e.inverse.eval (e.eval s) p ≠ s p)

end VQOPQASMExport

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "Usage: ExportPQASMFixtures OUTPUT.json")
  let cases ← VQOPQASMExport.cases
  IO.FS.writeFile output (Json.mkObj [("format", toJson "leanqwire-vqo-pqasm-native-v1"),
    ("cases", toJson cases), ("rejections", toJson VQOPQASMExport.rejections),
    ("symbolicInverseCounterexample", toJson VQOPQASMExport.symbolicInverseCounterexample)]).compress
  IO.println s!"Exported {cases.length} actual PQASM native fixtures"
