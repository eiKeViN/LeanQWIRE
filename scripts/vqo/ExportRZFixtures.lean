import Lean
import VQO.OQASM.Compiler
import VQO.OQASM.TypeCheck
import VQO.RZArith.Products
import VQO.RZArith.Division
import VQO.RZArith.Approximate
import VQO.RZArith.RawModular
import Mathlib.Data.Fin.Rev

/-! Export actual literal RZArith U3/CNOT lists. Independent expected arithmetic
and complete complex states are supplied by `scripts.vqo.check_rz_fixtures`.
-/

open Lean SQIR.Shor VQO OQASM

namespace VQORZExport
open RZArith.Raw

def coefficient (q : Rat) : Json := toJson [toJson q.num, toJson q.den]

def gateJson {n : Nat} : SymbolicNative.Gate n → Json
  | .single q a b c => Json.mkObj [("op", toJson "u3"), ("target", toJson q.val),
      ("theta", coefficient a), ("phi", coefficient b), ("lambda", coefficient c)]
  | .cnot c t _ => Json.mkObj [("op", toJson "cx"),
      ("control", toJson c.val), ("target", toJson t.val)]

def positions {r : Nat} (sizes : Fin r → Nat) : List (Pos sizes) :=
  (List.finRange r).flatMap fun x => (List.finRange (sizes x)).map fun i => ⟨x, i⟩

def field (name : String) (value : Nat) : String × Json := (name, toJson value)
def word (name : String) (value : List Nat) : String × Json := (name, toJson value)

/-- Every circuit is actually bounds-checked, mode-checked and compiled. Its
incoming placement reverses the entire physical register, including spectators. -/
def nativeCase {r : Nat} (sizes : Fin r → Nat) (name kind : String)
    (source : RZArith.Raw.Expr) (inputs : List Nat) (spectator : Fin r)
    (fields : List (String × Json)) : IO Json := do
  let some e := source.elaborate sizes
    | throw (IO.userError ("Bounds rejected native fixture: " ++ name))
  let env : ModeEnv r := fun x => if x = spectator then .phi (sizes spectator) else .nor
  let some _ := e.inferMode env
    | throw (IO.userError ("Modes rejected native fixture: " ++ name))
  let layout := (Layout.canonical sizes).trans Fin.revPerm
  let some out := OQASM.Compiler.compile layout e
    | throw (IO.userError ("Compiler rejected native fixture: " ++ name))
  let ps := positions sizes
  return Json.mkObj ([("name", toJson name), ("kind", toJson kind),
    ("qubits", toJson (width sizes)), ("phaseBits", toJson (7 : Nat)),
    ("typed", toJson true), ("inputs", toJson inputs),
    ("phiSpectators", toJson ((ps.zipIdx.filter fun p => p.1.1 = spectator).map Prod.snd)),
    ("inputLayout", toJson (ps.map fun p => (layout p).val)),
    ("outputLayout", toJson (ps.map fun p => (out.layoutOut p).val)),
    ("gateCount", toJson out.gates.length), ("gates", toJson (List.map gateJson out.gates))] ++ fields)

def rejection {r : Nat} (sizes : Fin r → Nat) (name : String)
    (source : RZArith.Raw.Expr) (env : ModeEnv r := fun _ => .nor) : Json :=
  match source.elaborate sizes with
  | none => Json.mkObj [("name", toJson name), ("stage", toJson "bounds"), ("rejected", toJson true)]
  | some e => Json.mkObj [("name", toJson name), ("stage", toJson "mode"),
      ("rejected", toJson (e.inferMode env).isNone)]

def sandwich (x n : Nat) (body : RZArith.Raw.Expr) : RZArith.Raw.Expr :=
  sequence [.rev x, .qft x n, body, .rqft x n, .rev x]

def cases : IO (List Json) := do
  let mut result := []
  let one : Fin 2 → Nat := ![3,1]
  for C in [0,1,5,11] do
    result := result ++ [← nativeCase one s!"rz-add-{C}-all-three-bit-inputs" "constant-add"
      (rz_adder_form 0 3 (nat2fb C)) (List.range 8) 1
      [word "target" [0,1,2], field "constant" C]]
  result := result ++ [← nativeCase one "rz-subtract-wraparound" "constant-subtract"
    (rz_sub_right 0 3 (nat2fb 3)) (List.range 8) 1
    [word "target" [0,1,2], field "constant" 3]]
  let two : Fin 3 → Nat := ![2,2,1]
  for (name,kind,e) in [("rz-variable-add", "add", rz_full_adder_form 0 2 1),
      ("rz-variable-subtract", "subtract", rz_full_sub_form 0 2 1)] do
    result := result ++ [← nativeCase two name kind e (List.range 16) 2
      [word "target" [0,1], word "addend" [2,3], field "carry" 4]]
  let controlled : Fin 3 → Nat := ![2,1,1]
  result := result ++ [← nativeCase controlled "rz-controlled-add-both-branches" "controlled-constant-add"
    (sandwich 0 2 (one_cu_adder 0 2 (1,0) (nat2fb 3))) (List.range 8) 2
    [word "target" [0,1], field "constant" 3, field "control" 2]]
  let compareSizes : Fin 3 → Nat := ![3,1,1]
  let dirtyFlag := (List.range 6).flatMap fun x => [x,x+8]
  result := result ++ [← nativeCase compareSizes "rz-comparator-less-than-dirty-flag" "compare-lt"
    (rz_comparator 0 3 (1,0) 3) dirtyFlag 2
    [word "target" [0,1,2], field "constant" 3, field "flag" 3]]
  result := result ++ [← nativeCase compareSizes "rz-restored-fourier-comparison-dirty-flag" "compare-lt"
    (sandwich 0 3 (rz_compare 0 3 (1,0) 3)) dirtyFlag 2
    [word "target" [0,1,2], field "constant" 3, field "flag" 3]]
  for complement in [false,true] do
    result := result ++ [← nativeCase compareSizes s!"rz-highbit-complement-{complement}" "highbit"
      (sandwich 0 3 (if complement then qft_acu 0 (1,0) 3 else qft_cu 0 (1,0) 3))
      ((List.range 8).flatMap fun x => [x,x+8]) 2
      [word "target" [0,1,2], field "flag" 3, ("complement", toJson complement)]]
  let modularInputs := [0,4,2]
  result := result ++ [← nativeCase compareSizes "rz-modular-add-clean-flag" "constant-modular-add"
    (sequence [.qft 0 3, mod_adder 0 3 (1,0) (nat2fb 2) (nat2fb 3), .rqft 0 3])
    modularInputs 2 [word "target" [2,1,0], field "constant" 2, field "modulus" 3]]
  let modControl : Fin 4 → Nat := ![3,1,1,1]
  result := result ++ [← nativeCase modControl "rz-alternative-controlled-modular-add" "controlled-constant-modular-add"
    (sequence [.qft 0 3, rz_modadder_alt (2,0) 0 3 (1,0) (nat2fb 2) (nat2fb 3), .rqft 0 3])
    (modularInputs.flatMap fun x => [x,x+16]) 3
    [word "target" [2,1,0], field "constant" 2, field "modulus" 3, field "control" 4]]
  let mm : Fin 4 → Nat := ![3,3,1,1]
  let mmInputs := modularInputs.flatMap fun y => modularInputs.map fun x => y+x*8
  for alt in [false,true] do
    result := result ++ [← nativeCase mm s!"rz-modular-accumulate-alt-{alt}" "modular-accumulate"
      (if alt then rz_modmult_half_alt 0 1 3 (2,0) 5 3 else rz_modmult_half 0 1 3 (2,0) 5 3)
      mmInputs 3 [word "target" [2,1,0], word "source" [5,4,3], field "constant" 5, field "modulus" 3]]
    result := result ++ [← nativeCase mm s!"rz-modular-transfer-alt-{alt}" "modular-multiply"
      (if alt then rz_modmult_full_alt 0 1 3 (2,0) 2 2 3 else rz_modmult_full 0 1 3 (2,0) 2 2 3)
      (modularInputs.map fun x => x*8) 3
      [word "target" [2,1,0], word "source" [5,4,3], field "constant" 2, field "modulus" 3]]
  let nonunit : Fin 4 → Nat := ![4,4,1,1]
  let be := fun x => (List.range 4).foldl (fun a i => 2*a + if x.testBit i then 1 else 0) 0
  let nonunitInputs := (List.range 6).flatMap fun y => (List.range 6).map fun x => be y+16*be x
  result := result ++ [← nativeCase nonunit "rz-nonunit-modular-accumulate-dirty-target" "modular-accumulate"
    (rz_modmult_half 0 1 4 (2,0) 14 6) nonunitInputs 3
    [word "target" [3,2,1,0], word "source" [7,6,5,4], field "constant" 14, field "modulus" 6]]
  result := result ++ [← nativeCase two "rz-natural-constant-product-dirty-accumulator" "constant-multiply"
    (nat_mult 2 0 1 (nat2fb 11)) (List.range 16) 2
    [word "source" [0,1], word "target" [2,3], field "constant" 11]]
  let productSizes : Fin 4 → Nat := ![2,2,2,1]
  let productInputs := List.range 64
  for (name,kind,e) in [("rz-natural-full-product", "multiply", nat_full_mult 2 0 1 2),
      ("rz-fused-product-benchmark", "multiply-add-benchmark", nat_con_add_mult 2 0 1 2),
      ("rz-old-product-benchmark", "multiply-add-benchmark", nat_old_con_add_mult 2 0 1 2)] do
    result := result ++ [← nativeCase productSizes name kind e productInputs 3
      [word "left" [0,1], word "right" [2,3], word "target" [4,5]]]
  let fixedSizes : Fin 5 → Nat := ![2,2,2,2,1]
  result := result ++ [← nativeCase fixedSizes "rz-source-fixed-product-clean-history" "source-fixed-multiply"
    (flt_full_mult 2 0 1 2 3) productInputs 4
    [word "left" [0,1], word "right" [2,3], word "target" [4,5]]]
  let divisionSizes : Fin 3 → Nat := ![3,3,1]
  for M in [1,2,3] do
    result := result ++ [← nativeCase divisionSizes s!"rz-divmod-{M}-signed-payload" "divmod"
      (rz_div_mod 3 0 1 M) (List.range 4) 2
      [word "target" [0,1,2], word "quotient" [3,4,5], field "modulus" M]]
    result := result ++ [← nativeCase divisionSizes s!"rz-approx-divmod-{M}-signed-payload" "divmod"
      (appx_div_mod 3 0 1 M) (List.range 4) 2
      [word "target" [0,1,2], word "quotient" [3,4,5], field "modulus" M]]
  let quotientSizes : Fin 4 → Nat := ![3,3,3,1]
  result := result ++ [← nativeCase quotientSizes "rz-quotient-source-counterexample-zero-over-three"
    "literal-xor-constant" (rz_div 3 0 1 2 3) ((List.range 8).map fun x => x*8) 3
    [word "target" [3,4,5], field "constant" 2]]
  for b in [0,1,2] do
    for subtract in [false,true] do
      result := result ++ [← nativeCase one s!"rz-approx-constant-{b}-subtract-{subtract}"
        (if subtract then "constant-subtract" else "constant-add")
        (if subtract then appx_sub_form 0 3 b (nat2fb 11) else appx_adder_form 0 3 b (nat2fb 11))
        (List.range 8) 1 [word "target" ((List.range b).map fun i => 3-b+i), field "constant" 11]]
  for b in [0,1,2] do
    result := result ++ [← nativeCase two s!"rz-approx-variable-{b}" "add"
      (appx_full_adder_form 0 2 b 1) (List.range 16) 2
      [word "target" ((List.range b).map fun i => 2-b+i),
       word "addend" ((List.range b).map fun i => 4-b+i), field "carry" 4]]
  return result

def rejected : List Json :=
  let sizes : Fin 4 → Nat := ![3,3,3,1];
  [rejection sizes "rz-fixed-constant-missing-fourier-transform" (flt_mult 3 0 1 (nat2fb 5)),
   rejection sizes "rz-full-comparator-fourier-control" (rz_full_comparator 0 3 (3,0) 1),
   rejection sizes "rz-remainder-copy-from-fourier" (rz_moder 3 0 1 2 3),
   rejection sizes "rz-zero-divisor-quotient-history-overflow" (rz_div 3 0 1 2 0),
   rejection sizes "rz-oversized-qft-prefix" (appx_adder_form 0 3 4 (nat2fb 1))]

end VQORZExport

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "Usage: ExportRZFixtures OUTPUT.json")
  let cases ← VQORZExport.cases
  IO.FS.writeFile output (Json.mkObj [("format", toJson "leanqwire-vqo-rz-native-v1"),
    ("cases", toJson cases), ("rejections", toJson VQORZExport.rejected)]).compress
  IO.println s!"Exported {cases.length} actual literal Fourier arithmetic fixtures"
