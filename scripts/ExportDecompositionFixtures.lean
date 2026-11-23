import SQIR.GateDecompositions.Basic
import SQIR.GateDecompositions.MultiControlledSyntax
import Lean

/-! Reify actual native gate-list definitions. Real angle expressions are reflected as exact
rational affine expressions a*pi+b; no second hand-written copy of the emitted word is used. -/

open Lean Elab Command Meta

def decompositionOutputPath : IO String := do
  pure ((← IO.getEnv "LEANQWIRE_DECOMP_OUTPUT").getD "/tmp/leanqwire-decomposition-fixtures.json")

run_cmd do
  liftIO <| IO.FS.writeFile (← liftIO decompositionOutputPath) "[]"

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

syntax (name := exportDecomposition) "export_decomposition " str " := " term : command

elab_rules : command
  | `(export_decomposition $metadata:str := $body:term) => do
    let spec ← match Json.parse metadata.getString with
      | .ok v => pure v
      | .error e => throwError "{e}"
    let width ← match spec.getObjValAs? Nat "width" with
      | .ok v => pure v
      | .error e => throwError "{e}"
    let gates ← liftTermElabM do
      let expected := mkApp (mkConst ``SQIR.NativeCircuit) (mkNatLit width)
      let e ← Term.elabTerm body (some expected)
      Term.synthesizeSyntheticMVarsNoPostponing
      reflectCircuit (← instantiateMVars e)
    liftIO do
      let path ← decompositionOutputPath
      let raw ← IO.FS.readFile path
      let previous ← match Json.parse raw with
        | .ok (.arr values) => pure values
        | _ => throw (IO.userError "Invalid fixture output accumulator")
      IO.FS.writeFile path (Json.arr (previous.push (Json.mkObj [("spec",spec),("gates",Json.arr gates)]))).compress

open SQIR SQIR.Decompositions

export_decomposition "{\"name\":\"ch\",\"width\":2,\"positions\":[0,1],\"parameters\":[]}" :=
  CH (0 : Fin 2) 1 (by decide)
export_decomposition "{\"name\":\"ch\",\"width\":5,\"positions\":[4,1],\"parameters\":[]}" :=
  CH (4 : Fin 5) 1 (by decide)
export_decomposition "{\"name\":\"cu1\",\"width\":2,\"positions\":[0,1],\"parameters\":[\"-3/7\"]}" :=
  CU1 (-(3 * Real.pi / 7)) (0 : Fin 2) 1 (by decide)
export_decomposition "{\"name\":\"cu1\",\"width\":5,\"positions\":[4,1],\"parameters\":[\"5/4\"]}" :=
  CU1 (5 * Real.pi / 4) (4 : Fin 5) 1 (by decide)
export_decomposition "{\"name\":\"cu2\",\"width\":2,\"positions\":[0,1],\"parameters\":[\"1/3\",\"-2/5\"]}" :=
  CU2 (Real.pi / 3) (-(2 * Real.pi / 5)) (0 : Fin 2) 1 (by decide)
export_decomposition "{\"name\":\"cu2\",\"width\":5,\"positions\":[4,1],\"parameters\":[\"1/3\",\"-2/5\"]}" :=
  CU2 (Real.pi / 3) (-(2 * Real.pi / 5)) (4 : Fin 5) 1 (by decide)
export_decomposition "{\"name\":\"cu3\",\"width\":2,\"positions\":[0,1],\"parameters\":[\"2/7\",\"-1/3\",\"5/4\"]}" :=
  CU3 (2 * Real.pi / 7) (-(Real.pi / 3)) (5 * Real.pi / 4) (0 : Fin 2) 1 (by decide)
export_decomposition "{\"name\":\"cu3\",\"width\":5,\"positions\":[4,1],\"parameters\":[\"2/7\",\"-1/3\",\"5/4\"]}" :=
  CU3 (2 * Real.pi / 7) (-(Real.pi / 3)) (5 * Real.pi / 4) (4 : Fin 5) 1 (by decide)
export_decomposition "{\"name\":\"ccu1\",\"width\":3,\"positions\":[0,1,2],\"parameters\":[\"1/3\"]}" :=
  CCU1 (Real.pi / 3) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
export_decomposition "{\"name\":\"ccu1\",\"width\":5,\"positions\":[4,1,3],\"parameters\":[\"-7/5\"]}" :=
  CCU1 (-(7 * Real.pi / 5)) (4 : Fin 5) 1 3 (by decide) (by decide) (by decide)
export_decomposition "{\"name\":\"cswap\",\"width\":3,\"positions\":[0,1,2],\"parameters\":[]}" :=
  CSWAP (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
export_decomposition "{\"name\":\"cswap\",\"width\":5,\"positions\":[4,1,3],\"parameters\":[]}" :=
  CSWAP (4 : Fin 5) 1 3 (by decide) (by decide) (by decide)
export_decomposition "{\"name\":\"ccz\",\"width\":3,\"positions\":[0,1,2],\"parameters\":[]}" :=
  CCZ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
export_decomposition "{\"name\":\"ccz\",\"width\":5,\"positions\":[4,1,3],\"parameters\":[]}" :=
  CCZ (4 : Fin 5) 1 3 (by decide) (by decide) (by decide)
export_decomposition "{\"name\":\"c3x\",\"width\":4,\"positions\":[0,1,2,3],\"parameters\":[]}" :=
  C3X (0 : Fin 4) 1 2 3 (by decide)
export_decomposition "{\"name\":\"c3x\",\"width\":6,\"positions\":[5,1,4,2],\"parameters\":[]}" :=
  C3X (5 : Fin 6) 1 4 2 (by decide)
export_decomposition "{\"name\":\"rc3x\",\"width\":4,\"positions\":[0,1,2,3],\"parameters\":[]}" :=
  RC3X (0 : Fin 4) 1 2 3 (by decide)
export_decomposition "{\"name\":\"rc3x\",\"width\":6,\"positions\":[5,1,4,2],\"parameters\":[]}" :=
  RC3X (5 : Fin 6) 1 4 2 (by decide)
export_decomposition "{\"name\":\"rtx\",\"width\":1,\"positions\":[0],\"parameters\":[\"-3/7\"]}" :=
  RTX (-(3 * Real.pi / 7)) (0 : Fin 1)
export_decomposition "{\"name\":\"rtx\",\"width\":5,\"positions\":[3],\"parameters\":[\"5/3\"]}" :=
  RTX (5 * Real.pi / 3) (3 : Fin 5)
export_decomposition "{\"name\":\"crtx\",\"width\":2,\"positions\":[0,1],\"parameters\":[\"-3/7\"]}" :=
  CRTX (-(3 * Real.pi / 7)) (0 : Fin 2) 1 (by decide)
export_decomposition "{\"name\":\"crtx\",\"width\":5,\"positions\":[4,1],\"parameters\":[\"5/3\"]}" :=
  CRTX (5 * Real.pi / 3) (4 : Fin 5) 1 (by decide)
export_decomposition "{\"name\":\"c3sqrtx\",\"width\":4,\"positions\":[0,1,2,3],\"parameters\":[]}" :=
  C3SQRTX (0 : Fin 4) 1 2 3 (by decide)
export_decomposition "{\"name\":\"c3sqrtx\",\"width\":6,\"positions\":[5,1,4,2],\"parameters\":[]}" :=
  C3SQRTX (5 : Fin 6) 1 4 2 (by decide)
export_decomposition "{\"name\":\"c4x\",\"width\":5,\"positions\":[0,1,2,3,4],\"parameters\":[]}" :=
  C4X (0 : Fin 5) 1 2 3 4 (by decide)
export_decomposition "{\"name\":\"c4x\",\"width\":7,\"positions\":[6,1,5,2,4],\"parameters\":[]}" :=
  C4X (6 : Fin 7) 1 5 2 4 (by decide)

run_cmd do
  let path ← liftIO decompositionOutputPath
  let raw ← liftIO (IO.FS.readFile path)
  match Json.parse raw with
  | .ok (.arr values) => logInfo m!"Wrote {values.size} actual native decomposition fixtures to {path}"
  | _ => throwError "Invalid fixture output"
