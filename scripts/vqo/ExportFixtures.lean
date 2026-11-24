import Lean
import VQO.OQASM.Compiler
import VQO.OQASM.Semantics
import VQO.CLArith.Adder
import VQO.CLArith.Compare
import VQO.CLArith.Modular
import VQO.CLArith.ModularAccumulate
import VQO.CLArith.Doubling
import VQO.CLArith.Multiply
import VQO.CLArith.Division

/-! Export actual VQO symbolic-state runs and actual emitted U3/CNOT circuits.

Usage: lake env lean --run scripts/vqo/ExportFixtures.lean OUTPUT.json
Independent expected arithmetic is supplied by scripts.vqo.check_fixtures.
-/

open Lean SQIR SQIR.Shor VQO

namespace VQOExport

def coefficient (q : Rat) : Json := toJson [toJson q.num, toJson q.den]

def gateJson {n : Nat} : SymbolicNative.Gate n → Json
  | .single q a b c => Json.mkObj [("op", toJson "u3"), ("target", toJson q.val),
      ("theta", coefficient a), ("phi", coefficient b), ("lambda", coefficient c)]
  | .cnot c t _ => Json.mkObj [("op", toJson "cx"),
      ("control", toJson c.val), ("target", toJson t.val)]

def wordJson {m n : Nat} (word : Fin n → Fin m) : Json :=
  toJson ((List.finRange n).map fun i => (word i).val)

def nativeCase {m : Nat} (name kind : String) (gates : SymbolicNative.Circuit m)
    (inputs : List Nat) (fields : List (String × Json)) : Json :=
  Json.mkObj ([("name", toJson name), ("kind", toJson kind), ("qubits", toJson m),
    ("gateCount", toJson gates.length), ("gates", toJson (List.map gateJson gates)),
    ("inputs", toJson inputs)] ++ fields)

def positions {r : Nat} (sizes : Fin r → Nat) : List (OQASM.Pos sizes) :=
  (List.finRange r).flatMap fun x => (List.finRange (sizes x)).map fun i => ⟨x, i⟩

def valJson {k : Nat} : OQASM.Val k → Json
  | .nor b p => Json.mkObj [("mode", toJson "nor"), ("bit", toJson b), ("phase", toJson p.val)]
  | .phi p t => Json.mkObj [("mode", toJson "phi"), ("phase", toJson p.val),
      ("relative", toJson t.val)]

def oqasmCase {k r : Nat} {sizes : Fin r → Nat} (name : String)
    (layout : OQASM.Layout sizes) (e : OQASM.Expr sizes) (s : OQASM.State k sizes) : IO Json := do
  let some out := OQASM.Compiler.compile layout e
    | throw (IO.userError ("OQASM fixture was rejected: " ++ name))
  let ps := positions sizes
  let result := e.eval s
  return Json.mkObj [("name", toJson name), ("kind", toJson "oqasm"),
    ("qubits", toJson (OQASM.width sizes)), ("phaseBits", toJson k),
    ("gateCount", toJson out.gates.length), ("gates", toJson (List.map gateJson out.gates)),
    ("inputLayout", toJson (ps.map fun p => (layout p).val)),
    ("outputLayout", toJson (ps.map fun p => (out.layoutOut p).val)),
    ("inputValues", toJson (ps.map fun p => valJson (s p))),
    ("outputValues", toJson (ps.map fun p => valJson (result p)))]

def layout7 : CLArith.AdderLayout 7 2 :=
  ⟨4, ![2, 0], ![3, 1]⟩

theorem layout7_valid : layout7.Valid := by decide

def arithmeticCases : List Json :=
  let r := layout7
  let h := layout7_valid
  let all := List.range 128
  let carry0 := all.filter fun x => !x.testBit 4
  let addFields := [("addend", wordJson r.addend), ("target", wordJson r.target),
    ("carry", toJson r.carry.val)]
  let constantInputs := (List.range 128).filter fun x =>
    !x.testBit 4 && !x.testBit 0 && !x.testBit 2;
  [nativeCase "add-permuted-carry-dirty-spectators" "add" (CLArith.adder01Native r h) all addFields,
   nativeCase "constant-add-truncation-clean-workspace" "constant-add"
      (CLArith.constantAdderNative r h 11) constantInputs (addFields ++ [("constant", toJson (11 : Nat))]),
   nativeCase "subtract-permuted-dirty-spectators" "subtract"
      (CLArith.subtractor01Native r h) carry0 addFields,
   nativeCase "strict-comparison-dirty-flag" "greater"
      (CLArith.comparator01Native r 6 (by decide)) carry0
      [("left", wordJson r.addend), ("right", wordJson r.target), ("flag", toJson (6 : Nat))],
   nativeCase "controlled-add-both-branches" "controlled-add"
      ((CLArith.controlledAdder r 6).compileSymbolic (CLArith.controlledAdder_valid r h 6 (by decide)))
      all (addFields ++ [("control", toJson (6 : Nat))]),
   nativeCase "initialize-dirty-word" "initialize"
      ((CLArith.init_v r.target 6).compileSymbolic (CLArith.init_v_valid _ _)) all
      [("target", wordJson r.target), ("constant", toJson (6 : Nat))],
   nativeCase "bitwise-complement" "negate"
      ((CLArith.negator0 r.target).compileSymbolic (CLArith.negator0_valid _)) all
      [("target", wordJson r.target)]]

def modAddLayout : CLArith.ModularAddLayout 12 3 :=
  ⟨⟨0, ![2,3,4], ![8,9,10]⟩, ![5,6,7], 1⟩

def modularCases : List Json :=
  let r := modAddLayout
  let inputs := (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    [a*4 + 3*32 + b*256, a*4 + 3*32 + b*256 + 2048]
  let mult := CLArith.ModularMultiplyLayout.canonical 2
  let data : Fin 2 → Fin (Arithmetic.Modular.total 2) := Arithmetic.Modular.dataWire 2
  let target := mult.outputWord;
  [nativeCase "modular-add-restores-both-flags" "modular-add"
      (CLArith.modadder21Native r (by decide)) inputs
      [("addend", wordJson r.adder.addend), ("target", wordJson r.adder.target),
       ("modulusWord", wordJson r.modulus)],
   nativeCase "clean-modular-mult-in-place" "modular-multiply-in-place"
      (CLArith.modmultInPlaceNative mult 3 2) [0,1,2]
      [("target", wordJson data), ("modulus", toJson (3 : Nat)), ("constant", toJson (2 : Nat))],
   nativeCase "source-modular-mult-transfers-output" "modular-multiply"
      (CLArith.modmultNative mult 3 2) [0,1,2]
      [("source", wordJson data), ("target", wordJson target),
       ("modulus", toJson (3 : Nat)), ("constant", toJson (2 : Nat))]]

def productLayout : CLArith.MultiplyLayout 8 2 := ⟨⟨0, ![1,2], ![5,6]⟩, ![3,4]⟩

def productCases : List Json :=
  let r := productLayout
  let inputs := (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).flatMap fun z => [a*2+b*8+z*32, a*2+b*8+z*32+128]
  let fields := [("left", wordJson r.adder.addend), ("right", wordJson r.multiplier),
    ("target", wordJson r.adder.target)]
  let out : CLArith.MultiplyLayout 10 2 := ⟨⟨0, ![1,2], ![5,6]⟩, ![3,4]⟩
  let extra : Fin 2 → Fin 10 := ![7,8]
  let fixed : CLArith.AdderLayout 11 3 := ⟨0, ![1,2,3], ![7,8,9]⟩
  let controls : Fin 3 → Fin 11 := ![4,5,6]
  let fixedInputs := (List.range 8).flatMap fun b => (List.range 8).map fun z => b*16+z*128
  let constants := [0,3,16,31]
  let constantCases := constants.map fun C =>
    nativeCase s!"fixed-constant-{C}-finite-truncation" "fixed-constant-multiply"
      (CLArith.cl_flt_multNative fixed (by decide) controls (by decide) C) fixedInputs
      [("source", wordJson controls), ("target", wordJson fixed.target), ("constant", toJson C)];
  [nativeCase "variable-product-all-two-bit-operands" "multiply"
      (CLArith.cl_full_multNative r (by decide)) inputs fields,
   nativeCase "constant-product-unreduced-coefficient" "constant-multiply"
      (CLArith.cl_nat_multNative r.adder (by decide) 11) inputs
      [("source", wordJson r.adder.addend), ("target", wordJson r.adder.target), ("constant", toJson (11 : Nat))],
   nativeCase "out-of-place-product-restores-copy-word" "multiply"
      (CLArith.cl_full_mult_out_placeNative out (by decide) extra (by decide) (by decide) (by decide))
      (inputs.filter fun x => !x.testBit 7) [("left", wordJson out.adder.addend),
        ("right", wordJson out.multiplier), ("target", wordJson out.adder.target)],
   nativeCase "fixed-variable-product-cleans-history" "fixed-multiply"
      (CLArith.clf_full_multNative out (by decide) extra)
      (inputs.filter fun x => !x.testBit 7) [("left", wordJson out.adder.addend),
        ("right", wordJson out.multiplier), ("target", wordJson out.adder.target)],
   nativeCase "three-round-multiply-add-benchmark" "multiply-add-benchmark"
      (CLArith.cl_nat_con_add_multNative r (by decide) (by decide)) inputs fields] ++ constantCases

def divisionLayout : CLArith.DivisionLayout 14 3 :=
  ⟨⟨0, ![1,2,3], ![4,5,6]⟩, ![7,8,9]⟩

def divisionCases : List Json :=
  let r := divisionLayout
  let output : Fin 3 → Fin 14 := ![10,11,12]
  let inputs := (List.range 8).flatMap fun a => [a*16, a*16+8192]
  let oracleInputs := (List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun d => [a*16+d*1024, a*16+d*1024+8192]
  (List.range 10).flatMap fun M =>
    [nativeCase s!"divmod-{M}-all-three-bit-inputs" "divmod"
        (CLArith.cl_div_modNative r (by decide) M) inputs
        [("target", wordJson r.work.target), ("quotient", wordJson r.quotient), ("modulus", toJson M)],
     nativeCase s!"quotient-{M}-dirty-xor-output" "quotient-oracle"
        (CLArith.cl_divNative r (by decide) output (by decide) M) oracleInputs
        [("source", wordJson r.work.target), ("target", wordJson output), ("modulus", toJson M)],
     nativeCase s!"remainder-{M}-dirty-xor-output" "remainder-oracle"
        (CLArith.cl_moderNative r (by decide) output (by decide) M) oracleInputs
        [("source", wordJson r.work.target), ("target", wordJson output), ("modulus", toJson M)]]

def accumulationCases : List Json :=
  let r := CLArith.ModularMultiplyLayout.canonical 3
  let inputs := (List.range 6).flatMap fun a => (List.range 6).map fun y => a + y*1024
  let data := Arithmetic.Modular.dataWire 3
  let double : CLArith.DoublingLayout 9 3 := ⟨⟨0, ![1,2,3], ![4,5,6]⟩, 7⟩
  let doubledInputs := (List.range 3).flatMap fun a => [3*2+a*16, 3*2+a*16+256];
  [nativeCase "nonunit-modular-accumulate-dirty-target" "modular-accumulate"
      (CLArith.modmult_halfNative r 6 14) inputs
      [("source", wordJson data), ("target", wordJson r.outputWord),
       ("constant", toJson (14 : Nat)), ("modulus", toJson (6 : Nat))],
   nativeCase "cyclic-left-rotation-both-high-bits" "rotate-left"
      (CLArith.doubler1Native double.arith.target) ((List.range 8).map fun x => x*16)
      [("target", wordJson double.arith.target)],
   nativeCase "modular-double-retains-reduction-bit" "modular-double"
      (CLArith.moddoubler01Native double (by decide)) doubledInputs
      [("target", wordJson double.arith.target), ("modulusWord", wordJson double.arith.addend),
       ("flag", toJson double.flag.val)]]

def schema : Fin 1 → Nat := fun _ => 3

def inputState : OQASM.State 5 schema := fun p =>
  .nor (p.2.val != 1) (p.2.val + 1)

def sourceCases : IO (List Json) := do
  let l := OQASM.Layout.canonical schema
  let p0 : OQASM.Pos schema := ⟨0, ⟨0, by decide⟩⟩
  let p2 : OQASM.Pos schema := ⟨0, ⟨2, by decide⟩⟩
  let qftPrefix := OQASM.Expr.qft (sizes := schema) 0 2
  let full := OQASM.Expr.qft (sizes := schema) 0 3
  let mut cases := []
  for (name,e,s) in [
      ("qft-prefix-plus-hadamard-tail", qftPrefix, inputState),
      ("qft-full-exact-dyadic-phases", full, inputState),
      ("inverse-qft-from-consistent-phi", full.inverse, full.eval inputState),
      ("qft-rqft-scalar-phase-roundtrip", .seq full full.inverse, inputState),
      ("virtual-shift-then-x", .seq (.lshift 0) (.x p0), inputState),
      ("virtual-reverse-and-rotations", .seq (.rev 0) (.seq (.rz 3 p2) (.rrz 3 p2)), inputState),
      ("coherent-controlled-phase", .cu p0 (.rz 2 p2), inputState),
      ("controlled-phase-disabled", .cu p0 (.rz 2 p2), Function.update inputState p0 (.nor false 3))
    ] do
    cases := cases ++ [← oqasmCase name l e s]
  let separate : Fin 2 → Nat := ![1,3]
  let layout := OQASM.Layout.canonical separate
  let control : OQASM.Pos separate := ⟨0, ⟨0, by decide⟩⟩
  let target : OQASM.Pos separate := ⟨1, ⟨2, by decide⟩⟩
  let s : OQASM.State 5 separate := fun p => .nor (p.2.val != 1) (p.2.val + 2)
  let body : OQASM.Expr separate := .seq (.lshift 1) (.seq (.rshift 1) (.rz 2 target))
  cases := cases ++ [← oqasmCase "controlled-neutral-virtual-body" layout (.cu control body) s]
  return cases

end VQOExport

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "Usage: ExportFixtures OUTPUT.json")
  let cases := VQOExport.arithmeticCases ++ VQOExport.modularCases ++ VQOExport.productCases ++
    VQOExport.divisionCases ++ VQOExport.accumulationCases ++ (← VQOExport.sourceCases)
  IO.FS.writeFile output (Json.mkObj [("format", toJson "leanqwire-vqo-native-v1"),
    ("cases", toJson cases)]).compress
  IO.println s!"Exported {cases.length} actual VQO circuit fixtures"
