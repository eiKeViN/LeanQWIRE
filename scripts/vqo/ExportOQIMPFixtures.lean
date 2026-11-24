import Lean
import VQO.OracleExample.Compilation
import Mathlib.Data.Fin.Rev

/-! Actual OQIMP -> raw OQASM -> checked native U3/CNOT fixtures.
Expected integer arithmetic and complete states are built independently in Python.
The full 32-bit ChaCha path evaluates the actual classical compiler AST as Boolean
bits; it is explicitly separate from the small native amplitude fixtures.
-/
open Lean VQO VQO.OQIMP VQO.OracleExample VQO.OQASM
namespace VQOOQIMPExport
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def coefficient (q : Rat) : Json := toJson [toJson q.num,toJson q.den]
def gateJson {n : Nat} : SQIR.Shor.SymbolicNative.Gate n → Json
  | .single q a b c => Json.mkObj [("op",toJson "u3"),("target",toJson q.val),
    ("theta",coefficient a),("phi",coefficient b),("lambda",coefficient c)]
  | .cnot c t _ => Json.mkObj [("op",toJson "cx"),("control",toJson c.val),("target",toJson t.val)]

def positions {r : Nat} (sizes : Fin r → Nat) : List (Pos sizes) :=
  (List.finRange r).flatMap fun x => (List.finRange (sizes x)).map fun i => ⟨x,i⟩
def regField (name : String) (value : List Nat) : String × Json := (name,toJson value)
def numField (name : String) (value : Nat) : String × Json := (name,toJson value)
def asCircuit : CompileResult → Option RZArith.Raw.Expr
  | some (.value (e,_,_,_)) => some (e.getD .skip)
  | _ => none

def compileExpression (size : Nat) (decls : List (Ty × Nat)) (flag : Flag)
    (e : QExp) (store : CStore := []) (functions : FMapCompiled := []) : CompileResult :=
  transQExp size (fun _ => 1) identityVMap ((genGEnv decls).getD []) flag store
    4 5 6 0 functions (initEStoreG decls) (initEStoreG decls) e

/-- The actual compiler is called after bounds, modes, fresh controls and neutral
control-body checks. The reversed finite placement also moves the spectator. -/
def nativeRaw {r : Nat} (sizes : Fin r → Nat) (name kind : String)
    (raw : RZArith.Raw.Expr) (inputs : List Nat) (spectator : Fin r)
    (fields : List (String × Json)) : IO Json := do
  let env : ModeEnv r := fun x => if x = spectator then .phi (sizes spectator) else .nor
  let some checked := raw.check sizes env
    | throw (IO.userError s!"checked native rejected {name}")
  let layout := (Layout.canonical sizes).trans Fin.revPerm
  let out := checked.compile layout
  let ps := positions sizes
  return Json.mkObj ([("name",toJson name),("kind",toJson kind),
    ("origin",toJson "actual-oqimp-compiler"),("qubits",toJson (width sizes)),
    ("phaseBits",toJson (8:Nat)),("typed",toJson true),("inputs",toJson inputs),
    ("phiSpectators",toJson ((ps.zipIdx.filter fun p => p.1.1 = spectator).map Prod.snd)),
    ("inputLayout",toJson (ps.map fun p => (layout p).val)),
    ("outputLayout",toJson (ps.map fun p => (out.layoutOut p).val)),
    ("gateCount",toJson out.gates.length),("gates",toJson (List.map gateJson out.gates))] ++ fields)

def nativeExpression {r : Nat} (sizes : Fin r → Nat) (name kind : String)
    (size : Nat) (decls : List (Ty × Nat)) (flag : Flag) (source : QExp)
    (inputs : List Nat) (spectator : Fin r) (fields : List (String × Json))
    (store : CStore := []) (functions : FMapCompiled := []) : IO Json := do
  let some raw := asCircuit (compileExpression size decls flag source store functions)
    | throw (IO.userError s!"source compiler rejected {name}")
  nativeRaw sizes name kind raw inputs spectator fields

/-- Safe finite-array Boolean interpretation of the actual classical AST.
Unsupported phase gates are rejected. This is not amplitude simulation. -/
def booleanEval (e : RZArith.Raw.Expr) (s : Array (Array Bool)) : Option (Array (Array Bool)) := do
  match e with
  | .skip => return s
  | .x (x,i) =>
      let row ← s[x]?
      let b ← row[i]?
      return s.set! x (row.set! i (!b))
  | .cu (x,i) body =>
      let row ← s[x]?
      let b ← row[i]?
      if b then booleanEval body s else return s
  | .seq a b => booleanEval b (← booleanEval a s)
  | .rshift x | .lshift x | .rev x =>
      let row ← s[x]?
      if row.isEmpty then none else
        let row' := row.mapIdx fun i _ =>
          let j := match e with
            | .rshift _ => (i+1)%row.size
            | .lshift _ => (i+row.size-1)%row.size
            | _ => row.size-1-i
          row[j]!
        return s.set! x row'
  | _ => none

def wordsOf (s : Array (Array Bool)) (n : Nat) : List Nat :=
  (List.range n).map fun x => (s[x]!).toList.zipIdx.foldl
    (fun a (b,i) => a + if b then 2^i else 0) 0

def fullChaCha (doubleRounds : Nat) (input : List Nat) : IO Json := do
  let source := chachaQExpRounds doubleRounds fun i => .g i.val
  let compiled := transQExp 32 (fun _ => 1) identityVMap chachaBEnv .classic [] 16 17 18 0 []
    chachaEStore chachaEStore source
  let some raw := asCircuit compiled | throw (IO.userError "32-bit ChaCha source failed")
  let initial := ((input.map fun x => (List.range 32).map x.testBit |>.toArray) ++
    [Array.replicate 32 false,Array.replicate 32 false,#[false]]).toArray
  let some final := booleanEval raw initial | throw (IO.userError "32-bit non-Boolean gate/bounds")
  let scratchClean := (final.toList.drop 16).all fun row => row.all (! ·)
  return Json.mkObj [("name",toJson s!"chacha32-{doubleRounds}-double-rounds"),
    ("kind",toJson "classical-ast-boolean"),("width",toJson (32:Nat)),
    ("doubleRounds",toJson doubleRounds),("input",toJson input),
    ("output",toJson (wordsOf final 16)),("scratchClean",toJson scratchClean)]

def nativeCases : IO (List Json) := do
  let decls : List (Ty × Nat) := [(.nor .q .nat,0),(.nor .q .nat,1)]
  let sizes : Fin 8 → Nat := ![2,2,2,2,2,2,2,1]
  let mut cases := []
  for fl in [Flag.classic,.qfta] do
    for op in [QOp.nadd,.nsub,.qxor] do
      let kind := match op with | .nadd => "add" | .nsub => "subtract" | _ => "xor"
      cases := cases ++ [← nativeExpression sizes s!"unary-{repr fl}-{kind}" kind 2 decls fl
        (.unary (scalar (.g 0)) op (scalar (.g 1))) (List.range 16) 7
        [regField "target" [0,1],regField "addend" [2,3]]]
    for constant in [0,1,3,5] do
      cases := cases ++ [← nativeExpression sizes s!"constant-{repr fl}-{constant}" "constant-add" 2 decls fl
        (.unary (scalar (.g 0)) .nadd (natural constant)) (List.range 16) 7
        [regField "target" [0,1],numField "constant" constant]]
    cases := cases ++ [← nativeExpression sizes s!"history-inverse-{repr fl}" "identity" 2 decls fl
      (statements [.unary (scalar (.g 0)) .nadd (scalar (.g 1)),.inv (scalar (.g 0))])
      (List.range 16) 7 []]
    let quarterDecls := (List.range 4).map fun x => (.nor .q .nat,x)
    cases := cases ++ [← nativeExpression sizes s!"scaled-quarter-{repr fl}" "quarter-round" 2 quarterDecls fl
      (qrScaled 2 (.g 0) (.g 1) (.g 2) (.g 3)) (List.range 256) 7
      [numField "wordWidth" 2,regField "a" [0,1],regField "b" [2,3],
       regField "c" [4,5],regField "d" [6,7]]]
  -- Partial evaluation selects both classical branches before native compilation.
  let branchDecls := decls ++ [(.nor .c .nat,8)]
  for c in [0,1] do
    cases := cases ++ [← nativeExpression sizes s!"classical-branch-{c}" "constant-add" 2 branchDecls .qfta
      (.ite (.isEven (scalar (.g 8)))
        (.unary (scalar (.g 0)) .nadd (natural 1))
        (.unary (scalar (.g 0)) .nadd (natural 3))) (List.range 16) 7
      [regField "target" [0,1],numField "constant" (if c=0 then 1 else 3)]
      [((.g 8,0),natToBits c)]]
  -- Explicit quantum call: the actual saved function circuit is used, copied,
  -- and inverted. Arguments are absent, avoiding the source ignored-argument defect.
  let f : CompiledFunction := ⟨scalar (.g 1), .x (1,0),fun _ => 1,identityVMap,
    (genGEnv decls).getD [],[]⟩
  cases := cases ++ [← nativeExpression sizes "quantum-call-compute-copy-uncompute" "xor-plus-one-bit" 2 decls .qfta
    (.call (scalar (.g 0)) 42 []) (List.range 16) 7
    [regField "target" [0,1],regField "source" [2,3]] [] [(42,f)]]
  -- Whole program wrapper, with the explicitly repaired allocation/body route.
  let p : Prog := ⟨2,[(.nor .q .nat,10),(.nor .q .nat,11)],
    [⟨42,[],[],.unary (scalar (.g 10)) .nadd (natural 1),scalar (.g 10)⟩],42,11⟩
  for fl in [Flag.classic,.qfta] do
    let some program := compileProgramExecutable p fl
      | throw (IO.userError "executable whole-program route failed")
    let programSizes : Fin 6 → Nat := ![2,2,1,2,2,1]
    cases := cases ++ [← nativeRaw programSizes s!"whole-program-{repr fl}" "program-increment-copy"
      program.source.body ((List.range 16).map fun x => x*32) 5
      [regField "source" [5,6],regField "target" [7,8]]]
  -- Full source division-multiplication expression, using an explicitly finite
  -- allocation for registers 3 and 4. The source's supplied extraction layout
  -- instead allocates only 0 and 1 and is separately rejected below.
  let dmcSizes : Fin 9 → Nat := ![0,0,0,4,4,0,0,1,1]
  for fl in [Flag.classic,.qfta] do
    let some raw := asCircuit (compileDMC 4 fl)
      | throw (IO.userError "dmc expression source failed")
    cases := cases ++ [← nativeRaw dmcSizes s!"dmc-explicit-finite-layout-{repr fl}" "add"
      raw (List.range 256) 8 [regField "target" [0,1,2,3],regField "addend" [4,5,6,7]]]
  let productDecls := (List.range 3).map fun x => (.nor .q .nat,x)
  for fl in [Flag.classic,.qfta] do
    cases := cases ++ [← nativeExpression sizes s!"literal-multiply-wrong-target-{repr fl}"
      "source-multiply-wrong-target" 2 productDecls fl
      (.binary (scalar (.g 0)) .nmul (scalar (.g 1)) (scalar (.g 2)))
      (List.range 64) 7 [regField "target" [0,1],regField "left" [2,3],regField "right" [4,5],
        ("counterexample",toJson true)]]
  let divisionDecls := [(.nor .q .nat,0),(.nor .q .nat,1)]
  let divisionSizes : Fin 8 → Nat := ![3,3,0,0,3,3,1,1]
  cases := cases ++ [← nativeExpression divisionSizes "classic-quotient-oracle-dirty-target"
    "quotient-oracle" 3 divisionDecls .classic
    (.binary (scalar (.g 0)) .ndiv (scalar (.g 1)) (natural 3))
    ((List.range 4).flatMap fun y => (List.range 8).map fun x => x+8*y) 7
    [regField "target" [0,1,2],regField "source" [3,4,5],numField "modulus" 3]]
  cases := cases ++ [← nativeExpression divisionSizes "literal-qfta-zero-over-three-counterexample"
    "source-quotient-zero-over-three" 3 divisionDecls .qfta
    (.binary (scalar (.g 0)) .ndiv (scalar (.g 1)) (natural 3)) (List.range 8) 7
    [regField "target" [0,1,2],("counterexample",toJson true)]]
  return cases

def rejection (name stage : String) (rejected : Bool) : Json := Json.mkObj
  [("name",toJson name),("stage",toJson stage),("rejected",toJson rejected)]

def rejections : List Json :=
  let decls : List (Ty × Nat) := [(.nor .q .nat,0),(.nor .q .nat,1)]
  let compiler := compileExpression 2 decls .qfta;
  [rejection "literal-qr-missing-G100-history" "source" (compileQR.isNone),
   rejection "literal-collision-local-global-environment" "source" (compileCollision.isNone),
   rejection "literal-sha-init-numeric-equality-lookup" "source"
     ((transQExp 32 (fun _ => 64) identityVMap
       [(.g 0,.array .q .nat 64),(.g 1,.array .q .nat 8)] .qfta [] 2 3 4 0 []
       (initEStoreG [(.array .q .nat 64,0),(.array .q .nat 8,1)])
       (initEStoreG [(.array .q .nat 64,0),(.array .q .nat 8,1)]) (sha256Init (.g 0) (.g 1))).isNone),
   rejection "inverse-empty-history" "source" (compiler (.inv (scalar (.g 0)))).isNone,
   rejection "unknown-function-call" "source" (compiler (.call (scalar (.g 0)) 99 [])).isNone,
   rejection "out-of-bounds-raw-coordinate" "bounds"
     ((RZArith.Raw.Expr.x (8,0)).check (fun _ : Fin 8 => 2) (fun _ => .nor)).isNone,
   rejection "literal-dmc-extraction-omits-s-and-c" "bounds"
     (match asCircuit (compileDMC 4 .classic) with
      | none => false
      | some raw => (raw.check (![4,4,0,0,0,0,0,1] : Fin 8 → Nat) (fun _ => .nor)).isNone),
   rejection "guarded-all-quantum-multiply-source-bug" "guard"
     ((transQExpGuarded 2 (fun _ => 1) identityVMap
       ((genGEnv ((List.range 3).map fun x => (.nor .q .nat,x))).getD []) .qfta [] 4 5 6 0 []
       [] [] (.binary (scalar (.g 0)) .nmul (scalar (.g 1)) (scalar (.g 2)))).isNone),
   rejection "fourier-control-mode" "mode"
     ((RZArith.Raw.Expr.cu (0,0) (.x (1,0))).check (fun _ : Fin 2 => 1)
       (fun _ => .phi 1)).isNone]

def partialCases : IO (List Json) := do
  let decls := (List.range 3).map fun x => (.nor .c .nat,x)
  let initial : CStore := [((.g 0,0),natToBits 7),((.g 1,0),natToBits 14),((.g 2,0),natToBits 3)]
  let mut result := []
  for op in [QOp.nadd,.nsub,.ndiv,.nmod] do
    let some (.value (cir,_,store,_)) := compileExpression 8 decls .qfta
      (.binary (scalar (.g 0)) op (scalar (.g 1)) (scalar (.g 2))) initial
      | throw (IO.userError "partial evaluation failed")
    let some value := FMap.find (.g 0,0) store | throw (IO.userError "partial store missing")
    result := result ++ [Json.mkObj [("name",toJson s!"partial-{repr op}"),
      ("op",toJson (reprStr op)),("left",toJson (14:Nat)),("right",toJson (3:Nat)),
      ("width",toJson (8:Nat)),("value",toJson (bitsToNat value 8)),("circuitAbsent",toJson cir.isNone)]]
  return result

end VQOOQIMPExport

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: ExportOQIMPFixtures OUTPUT.json")
  let cases ← VQOOQIMPExport.nativeCases
  let input := (List.finRange 16).map fun i => (OracleExample.rfcInput i).toNat
  let partialCases ← VQOOQIMPExport.partialCases
  let boolean ← [1,10].mapM fun rounds => VQOOQIMPExport.fullChaCha rounds input
  IO.FS.writeFile output (Json.mkObj [("format",toJson "leanqwire-vqo-oqimp-native-v1"),
    ("cases",toJson cases),("rejections",toJson VQOOQIMPExport.rejections),
    ("booleanCases",toJson boolean),("partialCases",toJson partialCases),("sha256K",toJson OracleExample.sha256K),
    ("sha256Initial",toJson OracleExample.sha256Initial)]).compress
  IO.println s!"Exported {cases.length} actual OQIMP native circuits and {boolean.length} full-word Boolean circuits"
