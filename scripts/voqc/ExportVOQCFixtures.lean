import VOQC.Main.Nam
import VOQC.Main.Lcr
import VOQC.SwapRoute.Pipeline
import VOQC.GreedyLayout.Mapping
import VOQC.MappingGateSet.FullAdapter
import Lean
import Lean.Data.Json.Basic

/-! Export actual executable rational optimizer, LCR, and physical router outputs. -/

open SQIR VOQC Lean

private def gateJson : RawGate → Json
  | .h q => Json.arr #[toJson "h",toJson q]
  | .x q => Json.arr #[toJson "x",toJson q]
  | .z q => Json.arr #[toJson "z",toJson q]
  | .phase a q => Json.arr #[toJson "p",toJson a.num,toJson a.den,toJson q]
  | .cx c t => Json.arr #[toJson "cx",toJson c,toJson t]

private def circuitJson (c : RawCircuit) : Json := Json.arr (List.map gateJson c).toArray

private structure Pass where
  name : String
  exact : Bool
  lengthBound : Bool
  preserveEdges : Bool
  run : {n : Nat} → Circuit n → Circuit n
  raw : Nat → RawCircuit → Option RawCircuit

private def passes : List Pass := [
  ⟨"cancel",true,true,true,fun c => cancelGates c,cancelGatesRaw⟩,
  ⟨"not",false,false,true,fun c => notPropagation c,notPropagationRaw⟩,
  ⟨"hadamard",false,true,true,fun c => hadamardReduction c,hadamardReductionRaw⟩,
  ⟨"hadamard_dnpm",false,true,false,fun c => hadamardReductionDnpm c,hadamardReductionDnpmRaw⟩,
  ⟨"rotations",true,true,true,fun c => mergeRotations c,mergeRotationsRaw⟩,
  ⟨"nam_light",false,false,true,fun c => optimizeNamLight c,optimizeNamLightRaw⟩,
  ⟨"nam",false,false,true,fun c => optimizeNam c,optimizeNamRaw⟩]

private def fixtureJson (n : Nat) (label : String) (raw : RawCircuit) : IO Json := do
  let some c := RawCircuit.check n raw | throw (IO.userError s!"Invalid generated fixture {label}")
  let outputs := passes.toArray.map fun p => Json.mkObj [
    ("pass",toJson p.name),("exact",toJson p.exact),("length_bound",toJson p.lengthBound),
    ("preserve_edges",toJson p.preserveEdges),("gates",circuitJson (p.run c).erase)]
  pure (Json.mkObj [("width",toJson n),("case",toJson label),("input",circuitJson raw),
    ("outputs",Json.arr outputs)])

private def alphabet (n : Nat) : List RawGate :=
  (List.range n).flatMap (fun q => [.h q,.x q,.z q]) ++
    (List.range n).flatMap (fun c => ((List.range n).filter (· != c)).map (.cx c))

private def phaseAlphabet (n : Nat) : List RawGate :=
  alphabet n ++ (List.range n).flatMap (fun q =>
    ([1/4,-(1/4),1/2] : List ℚ).map (RawGate.phase · q))

private def words (letters : List RawGate) : Nat → List RawCircuit
  | 0 => [[]]
  | k+1 => letters.flatMap (fun g => (words letters k).map (g::·))

private def mixedFixture (seed length : Nat) : RawCircuit :=
  let letters := (phaseAlphabet 4 ++ (List.range 4).flatMap (fun q =>
    ([0,-(9/4),3/2,2,9/4] : List ℚ).map (RawGate.phase · q))).toArray
  (List.range length).map (fun k =>
    letters[(seed*1664525+k*1013904223+k*k*97+seed*k*23) % letters.size]?.getD (.h 0))

private def sourceCases : List (String × Nat × RawCircuit) := [
  ("not_pending_control",4,[.x 0,.cx 0 2,.h 1,.cx 2 3,.phase (1/4) 3,.h 3,.x 0,.x 2]),
  ("not_scalar",1,[.x 0,.phase 1 0,.x 0]),
  ("not_negative",2,[.x 0,.phase (-(1/4)) 0,.x 0]),
  ("h_rule1",4,[.h 1,.phase (1/2) 1,.h 1]),
  ("h_rule2",4,[.h 1,.phase (3/2) 1,.h 1]),
  ("h_rule3",4,[.h 1,.phase (1/2) 1,.cx 0 1,.phase (3/2) 1,.h 1]),
  ("h_rule4",4,[.h 1,.phase (3/2) 1,.cx 0 1,.phase (1/2) 1,.h 1]),
  ("h_unary_gaps",4,[.h 1,.x 0,.phase (1/2) 1,.h 2,.h 1]),
  ("h_control_gap",4,[.h 1,.phase (1/2) 1,.h 0,.cx 0 1,.x 2,.phase (3/2) 1,.h 1]),
  ("h_blocker",4,[.h 1,.phase (1/2) 1,.x 1,.cx 0 1,.phase (3/2) 1,.h 1]),
  ("h_wrong_endpoint",4,[.h 0,.phase (1/2) 0,.cx 0 1,.phase (3/2) 0,.h 0]),
  ("dnpm_reversal",4,[.h 0,.h 1,.cx 0 1,.h 0,.h 1]),
  ("dnpm_gaps",4,[.x 1,.h 0,.h 1,.h 3,.cx 0 1,.h 1,.x 2,.h 0]),
  ("dnpm_blocker",4,[.h 0,.h 1,.x 1,.cx 0 1,.h 0,.h 1]),
  ("h_source5",4,[.h 2,.h 3,.x 0,.h 1,.cx 2 1,.phase (1/2) 3,.h 0,.h 2,
    .phase (1/2) 0,.cx 3 2,.h 3,.phase (1/2) 3,.cx 2 3,.h 0,.x 0,.phase (3/2) 3,.h 1,.h 3]),
  ("rotation_swap_parity",2,[.phase (1/4) 0,.cx 0 1,.cx 1 0,.cx 0 1,.phase (-(1/4)) 1]),
  ("rotation_inactive_H",2,[.phase (1/4) 0,.h 1,.cx 1 0,.cx 1 0,.phase (-(1/4)) 0]),
  ("rotation_active_H",2,[.phase (1/4) 0,.h 0,.phase (-(1/4)) 0]),
  ("rotation_restore",2,[.phase (1/4) 0,.x 0,.cx 0 1,.x 0,.phase (-(1/4)) 0]),
  ("rotation_complement",1,[.phase (1/4) 0,.x 0,.phase (-(1/4)) 0]),
  ("rotation_periodic",1,[.phase (-(9/4)) 0,.z 0,.phase (1/4) 0]),
  ("rotation_source3",4,[.phase (1/4) 3,.cx 0 3,.phase (1/2) 0,.cx 1 2,.cx 0 1,
    .phase (-(1/4)) 2,.phase (1/4) 0,.cx 1 2,.cx 2 1,.phase (-(1/4)) 1,.cx 3 0,
    .cx 0 3,.phase (1/4) 0,.phase (1/4) 3]),
  ("rotation_source4",2,[.phase (1/4) 1,.cx 0 1,.z 1,.cx 0 1,.z 0,.phase (1/4) 1,.cx 1 0]),
  ("rotation_source5",4,[.cx 2 3,.phase (1/4) 0,.phase (1/4) 3,.cx 0 1,.cx 2 3,
    .cx 1 2,.cx 1 0,.cx 3 2,.cx 1 2,.cx 0 1,.phase (1/4) 2,.phase (-(1/4)) 1]),
  ("rotation_source6",3,[.phase (1/4) 1,.phase (1/4) 2,.cx 0 1,.cx 1 2,.cx 1 0,
    .phase (1/4) 0,.cx 2 1,.phase (-(1/4)) 1]),
  ("empty_zero_width",0,[])]

private def rejectionJson (n : Nat) (raw : RawCircuit) : Json :=
  Json.mkObj [("width",toJson n),("input",circuitJson raw),
    ("check_rejected",toJson (RawCircuit.check n raw).isNone),
    ("passes",Json.arr (passes.toArray.map fun p => Json.mkObj [
      ("pass",toJson p.name),("rejected",toJson (p.raw n raw).isNone)]))]

private def lcrJson (n : Nat) (label : String) (raw : RawCircuit) (p : Pass) : IO Json := do
  let some c := RawCircuit.check n raw | throw (IO.userError "Invalid loop body")
  let common := [("width",toJson n),("case",toJson label),("pass",toJson p.name),
    ("exact",toJson p.exact),("body",circuitJson raw)]
  match lcr c p.run with
  | none => pure (Json.mkObj (common ++ [("accepted",toJson false)]))
  | some (left,center,right) =>
    let repeats := ([2,3,4,7,16] : List Nat).toArray.map fun iterations => Json.mkObj [
      ("iterations",toJson iterations),("input",circuitJson (c.repeat iterations).erase),
      ("output",circuitJson (left ++ center.repeat (iterations-2) ++ right).erase)]
    pure (Json.mkObj (common ++ [("accepted",toJson true),("left",circuitJson left.erase),
      ("center",circuitJson center.erase),("right",circuitJson right.erase),("repeats",Json.arr repeats)]))

private inductive Unary where
  | h | x | z | phase (a : ℚ)
  deriving DecidableEq

private def unaryJson (q : Nat) : Unary → Json
  | .h => gateJson (.h q)
  | .x => gateJson (.x q)
  | .z => gateJson (.z q)
  | .phase a => gateJson (.phase a q)

private def mappingGateJson {n} : MapGate Unary n → Json
  | .single u q => unaryJson q.val u
  | .cx c t _ => Json.arr #[toJson "cx",toJson c.val,toJson t.val]
  | .swap a b _ => Json.arr #[toJson "swap",toJson a.val,toJson b.val]

private def mappingJson {n} (c : MapCircuit Unary n) : Json := Json.arr (List.map mappingGateJson c).toArray

private def toMappingGate {n} : Gate n → MapGate Unary n
  | .h q => .single .h q
  | .x q => .single .x q
  | .z q => .single .z q
  | .phase a q => .single (.phase a) q
  | .cx c t hct => .cx c t hct

private def layoutJson {n} (lay : Layout n) : Json := toJson (List.ofFn (fun q : Fin n => (lay q).val))

private def graphJson {n} (g : ConnectivityGraph n) : Json :=
  toJson ((List.finRange n).flatMap fun a => ((List.finRange n).filter (g.edge a)).map
    (fun b => [a.val,b.val]))


namespace NativeFixtureExport
open Lean Elab Command Meta
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure NativeFixture (n : Nat) where
  input : NativeCircuit n
  output : NativeCircuit n
  initial : Layout n
  final : Layout n
  graph : ConnectivityGraph n

noncomputable def build {n} (graph : ConnectivityGraph n) (input : MapCircuit (Full.Gate 1) n)
    (initial : Layout n) (h : (routeAndDecompose graph Full.Gate.h input initial).isSome = true) :
    NativeFixture n :=
  let out := (routeAndDecompose graph Full.Gate.h input initial).get h
  ⟨Full.mappingToNative input,Full.mappingToNative out.gates,initial,out.layout,graph⟩

def outputPath : IO String := do
  pure ((← IO.getEnv "LEANQWIRE_VOQC_NATIVE_OUTPUT").getD "/tmp/leanqwire-voqc-native-fixtures.json")

run_cmd liftIO <| IO.FS.writeFile (← liftIO outputPath) "[]"

private def pairJson (a b : Rat) : Json :=
  Json.arr #[toJson a.num, toJson a.den, toJson b.num, toJson b.den]

private def lastTwo (xs : Array Expr) : MetaM (Expr × Expr) := do
  if xs.size < 2 then throwError "Expected binary arithmetic application"
  pure (xs[xs.size - 2]!, xs[xs.size - 1]!)

private partial def reflectScalar (input : Expr) : MetaM (Rat × Rat) := do
  let e := input.consumeMData
  let fn := e.getAppFn.constName?
  let xs := e.getAppArgs
  if fn == some ``Real.pi then return (1, 0)
  if fn == some ``OfNat.ofNat then
    if let some n := Meta.getRawNatValue? xs[1]! then return (0, n)
  if fn == some ``Neg.neg then
    let (a,b) ← reflectScalar xs.back!
    return (-a,-b)
  if fn == some ``HAdd.hAdd || fn == some ``Add.add then
    let (l,r) ← lastTwo xs
    let (a,b) ← reflectScalar l
    let (c,d) ← reflectScalar r
    return (a+c,b+d)
  if fn == some ``HSub.hSub || fn == some ``Sub.sub then
    let (l,r) ← lastTwo xs
    let (a,b) ← reflectScalar l
    let (c,d) ← reflectScalar r
    return (a-c,b-d)
  if fn == some ``HMul.hMul || fn == some ``Mul.mul then
    let (l,r) ← lastTwo xs
    let (a,b) ← reflectScalar l
    let (c,d) ← reflectScalar r
    unless a*c == 0 do throwError "Nonlinear pi expression in native angle"
    return (a*d+b*c,b*d)
  if fn == some ``HDiv.hDiv || fn == some ``Div.div then
    let (l,r) ← lastTwo xs
    let (a,b) ← reflectScalar l
    let (c,d) ← reflectScalar r
    unless c == 0 && d != 0 do throwError "Non-rational or zero native angle denominator"
    return (a/d,b/d)
  if fn == some ``Rat.cast || fn == some ``RatCast.ratCast || fn == some ``IntCast.intCast || fn == some ``NatCast.natCast then
    return ← reflectScalar xs.back!
  let expanded ← withTransparency .default (whnf e)
  unless expanded == e do return ← reflectScalar expanded
  if let some q ← Meta.getRatValue? e then return (0,q)
  if let some z ← Meta.getIntValue? e then return (0,z)
  if let some n ← Meta.getNatValue? e then return (0,n)
  throwError "Unsupported native angle expression {e} (head {fn})"

private def reflectPosition (e : Expr) : MetaM Nat := do
  let value ← mkAppM ``Fin.val #[e]
  let value ← withTransparency .all (whnf value)
  if let some n ← Meta.getNatValue? value then return n
  throwError "Non-numeral native operand {e}"

private partial def reflectGate (input : Expr) : MetaM Json := do
  let e ← withTransparency .default (whnf input)
  let xs := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``SQIR.NativeGate.single =>
    let q ← reflectPosition xs[1]!
    let (a,b) ← reflectScalar xs[2]!
    let (c,d) ← reflectScalar xs[3]!
    let (f,g) ← reflectScalar xs[4]!
    return Json.arr #[toJson "u3",toJson q,pairJson a b,pairJson c d,pairJson f g]
  | some ``SQIR.NativeGate.cnot =>
    return Json.arr #[toJson "cx",toJson (← reflectPosition xs[1]!),toJson (← reflectPosition xs[2]!)]
  | _ => throwError "Expected actual native gate constructor, got {e}"

private partial def reflectCircuit (input : Expr) : MetaM (Array Json) := do
  let e ← withTransparency .default (whnf input)
  let xs := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``List.nil => pure #[]
  | some ``List.cons =>
    let head ← reflectGate xs[1]!
    let tail ← reflectCircuit xs[2]!
    return #[head] ++ tail
  | _ => throwError "Expected actual native instruction list, got {e}"


private partial def reflectNats (input : Expr) : MetaM (Array Json) := do
  let e ← withTransparency .default (whnf input)
  match e.getAppFn.constName? with
  | some ``List.nil => pure #[]
  | some ``List.cons =>
    let xs := e.getAppArgs
    let value ← withTransparency .all (whnf xs[1]!)
    let some n ← Meta.getNatValue? value | throwError "Non-numeral layout entry {value}"
    return #[toJson n] ++ (← reflectNats xs[2]!)
  | _ => throwError "Expected layout table {e}"

private def reflectLayout (input : Expr) : MetaM Json := do
  let inverse ← mkAppM ``Equiv.symm #[input]
  let table ← mkAppM ``VOQC.Layout.toList #[inverse]
  return Json.arr (← reflectNats table)

private def reflectGraph (width : Nat) (graph : Expr) : MetaM Json := do
  let mut edges : Array Json := #[]
  for a in List.range width do
    for b in List.range width do
      let ae ← mkAppM ``Fin.ofNat #[mkNatLit width,mkNatLit a]
      let be ← mkAppM ``Fin.ofNat #[mkNatLit width,mkNatLit b]
      let edge ← mkAppM ``ConnectivityGraph.edge #[graph,ae,be]
      let edge ← withTransparency .all (whnf edge)
      if edge.isConstOf ``Bool.true then
        edges := edges.push (Json.arr #[toJson a,toJson b])
      else unless edge.isConstOf ``Bool.false do throwError "Nonconstant graph edge {edge}"
  pure (Json.arr edges)

syntax (name := exportNativeVOQC) "export_native_voqc " str " := " term : command

elab_rules : command
  | `(export_native_voqc $metadata:str := $body:term) => do
    let spec ← match Json.parse metadata.getString with
      | .ok v => pure v
      | .error e => throwError "{e}"
    let width ← match spec.getObjValAs? Nat "width" with
      | .ok v => pure v
      | .error e => throwError "{e}"
    let record ← liftTermElabM do
      let expected := mkApp (mkConst ``NativeFixture) (mkNatLit width)
      let e ← Term.elabTerm body (some expected)
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let input ← reflectCircuit (← mkAppM ``NativeFixture.input #[e])
      let output ← reflectCircuit (← mkAppM ``NativeFixture.output #[e])
      let initial ← reflectLayout (← mkAppM ``NativeFixture.initial #[e])
      let final ← reflectLayout (← mkAppM ``NativeFixture.final #[e])
      let graphExpr ← mkAppM ``NativeFixture.graph #[e]
      let edges ← reflectGraph width graphExpr
      pure (Json.mkObj [("spec",spec),("input",Json.arr input),("output",Json.arr output),
        ("initial_layout",initial),("final_layout",final),("edges",edges)])
    liftIO do
      let path ← outputPath
      let raw ← IO.FS.readFile path
      let previous ← match Json.parse raw with
        | .ok (.arr values) => pure values
        | _ => throw (IO.userError "Invalid native fixture accumulator")
      IO.FS.writeFile path (Json.arr (previous.push record)).compress

def input4 : MapCircuit (Full.Gate 1) 4 :=
  [.single .h 0,.cx 0 3 (by decide),.single (.rzq (1/4)) 1,
    .single .tdg 2,.swap 1 3 (by decide),.cx 3 0 (by decide),.single .x 2]

def cycle4 : Layout 4 := Equiv.swap 0 1 * Equiv.swap 1 2

def directed4 : ConnectivityGraph 4 := ⟨fun a b => decide (a.val+1=b.val)⟩

export_native_voqc "{\"case\":\"native_line_identity\",\"width\":4}" :=
  build (ConnectivityGraph.line 4) input4 1 (by decide)
export_native_voqc "{\"case\":\"native_directed_cycle\",\"width\":4}" :=
  build directed4 input4 cycle4 (by decide)
export_native_voqc "{\"case\":\"native_ring_cycle\",\"width\":4}" :=
  build (ConnectivityGraph.ring 4) input4 cycle4 (by decide)
export_native_voqc "{\"case\":\"native_grid_cycle\",\"width\":4}" :=
  build (ConnectivityGraph.grid 2 2) input4 cycle4 (by decide)

end NativeFixtureExport

private def mappingFixtureJson {n} (graph : ConnectivityGraph n) (label : String)
    (raw : RawCircuit) (initial : Layout n) : IO Json := do
  let some c := RawCircuit.check n raw | throw (IO.userError "Invalid mapping input")
  let input := List.map toMappingGate c
  let some routed := swapRoute graph input initial | throw (IO.userError s!"Routing failed {label}")
  let some native := routeAndDecompose graph .h input initial |
    throw (IO.userError s!"Native decomposition failed {label}")
  let validated := checkSwapEquivalence (fun a b : Unary => decide (a=b)) input routed.gates
    1 initial
  pure (Json.mkObj [("width",toJson n),("case",toJson label),("input",circuitJson raw),
    ("edges",graphJson graph),("initial_layout",layoutJson initial),
    ("routed",mappingJson routed.gates),("routed_layout",layoutJson routed.layout),
    ("output",mappingJson native.gates),("final_layout",layoutJson native.layout),
    ("validator_accepted",toJson validated.isSome),
    ("validator_layouts",(match validated with
      | none => Json.null
      | some (a,b) => Json.arr #[layoutJson a,layoutJson b]))])

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Usage: lake env lean --run scripts/voqc/ExportVOQCFixtures.lean OUTPUT.json")
  IO.eprintln "Exporting actual rational passes"
  let mut fixtures : Array Json := #[]
  for k in List.range 4 do
    for raw in words (phaseAlphabet 2) k do
      fixtures := fixtures.push (← fixtureJson 2 "exhaustive_phase_length_le3" raw)
      if fixtures.size % 1024 == 0 then IO.eprintln s!"  {fixtures.size} inputs"
  for raw in words (alphabet 2) 4 do
    fixtures := fixtures.push (← fixtureJson 2 "exhaustive_core_length4" raw)
    if fixtures.size % 1024 == 0 then IO.eprintln s!"  {fixtures.size} inputs"
  IO.eprintln s!"  {fixtures.size} exhaustive inputs complete"
  for (label,n,raw) in sourceCases do
    fixtures := fixtures.push (← fixtureJson n label raw)
  for seed in List.range 128 do
    fixtures := fixtures.push (← fixtureJson 4 s!"mixed4_{seed}" (mixedFixture seed 48))
    if seed % 16 == 0 then IO.eprintln s!"  mixed input {seed}"
  IO.eprintln "Exporting actual LCR decompositions"
  let rejected := [(0,[.phase 0 0]),(2,[.cx 1 1]),(2,[.h 2]),
    (2,[.x 0,.phase 0 3]),(1,[.h 0,.cx 0 1])] |>.toArray.map (fun (n,raw) => rejectionJson n raw)
  let mut loops : Array Json := #[]
  let loopBodies : List (String × Nat × RawCircuit) := [
    ("source_lcr",3,[.cx 0 1,.h 0,.phase (1/4) 0,.cx 0 1]),
    ("unmatched_loop",2,[.h 0,.phase (1/4) 0,.h 0]),
    ("empty_loop",0,[]),("phase_loop",2,[.phase (1/4) 1]),
    ("h_involution",2,[.h 0]),("cx_involution",4,[.cx 0 3]),
    ("noncommuting_center",2,[.phase (1/4) 0,.h 0]),
    ("crossed_loop",4,[.cx 0 3,.h 1,.phase (-(1/4)) 0,.cx 0 3])]
  for (label,n,body) in loopBodies do
    for p in passes.filter (fun p => p.name == "cancel" || p.name == "nam") do
      loops := loops.push (← lcrJson n label body p)
  let mut mappings : Array Json := #[]
  IO.eprintln "Exporting actual framed mapping outputs"
  let directional : ConnectivityGraph 4 := ⟨fun a b => decide (a.val+1=b.val)⟩
  let topologies := [("line",ConnectivityGraph.line 4),("directed_line",directional),
    ("ring",ConnectivityGraph.ring 4),("grid",ConnectivityGraph.grid 2 2)]
  for (name,graph) in topologies do
    IO.eprintln s!"  {name}"
    for c in List.range 4 do
      for t in (List.range 4).filter (· != c) do
        mappings := mappings.push (← mappingFixtureJson graph s!"{name}_pair_{c}_{t}"
          [.h c,.cx c t,.phase (-(1/4)) t] 1)
    for seed in List.range 16 do
      let raw := mixedFixture seed 24
      mappings := mappings.push (← mappingFixtureJson graph s!"{name}_mixed_{seed}" raw (Equiv.swap 0 3))
      mappings := mappings.push (← mappingFixtureJson graph s!"{name}_cycle_{seed}" raw
        (Equiv.swap 0 1 * Equiv.swap 1 2))
      let some checked := RawCircuit.check 4 raw | throw (IO.userError "Bad greedy input")
      let greedy := GreedyLayout.forCircuit (List.map toMappingGate checked) graph
      mappings := mappings.push (← mappingFixtureJson graph s!"{name}_greedy_{seed}" raw greedy)
  let disconnected : ConnectivityGraph 4 := ⟨fun _ _ => false⟩
  let mappingRejections := Json.mkObj [
    ("disconnected",toJson (swapRoute (U := Unary) disconnected [.cx 0 3 (by decide)] 1).isNone),
    ("bad_path",toJson (swapRouteWith (U := Unary) directional (fun _ _ => some [0,3])
      [.cx 0 3 (by decide)] 1).isNone),
    ("repeated_path",toJson (swapRouteWith (U := Unary) directional (fun _ _ => some [0,1,0,1,2,3])
      [.cx 0 3 (by decide)] 1).isNone)]
  let nativeRaw ← IO.FS.readFile (← NativeFixtureExport.outputPath)
  let nativeFixtures ← match Json.parse nativeRaw with
    | .ok v => pure v
    | .error e => throw (IO.userError e)
  IO.FS.writeFile path (Json.mkObj [("fixtures",Json.arr fixtures),("rejections",Json.arr rejected),
    ("loops",Json.arr loops),("mappings",Json.arr mappings),("mapping_rejections",mappingRejections),("native_mappings",nativeFixtures)]).compress
  IO.println s!"Wrote {fixtures.size} rational inputs × {passes.length} actual passes, {loops.size} LCR results, {mappings.size} mapping results"
