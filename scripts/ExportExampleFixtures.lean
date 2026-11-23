import SQIR.Examples.GHZ
import SQIR.Examples.Deutsch
import SQIR.Examples.BernsteinVazirani
import SQIR.Examples.ThreeQubitCode.Channel
import Lean

/-! Reify actual native gate-list definitions. Real angle expressions are reflected as exact
rational affine expressions a*pi+b; no second hand-written copy of the emitted word is used. -/

open Lean Elab Command Meta

def exampleOutputPath : IO String := do
  pure ((← IO.getEnv "LEANQWIRE_EXAMPLE_OUTPUT").getD "/tmp/leanqwire-example-fixtures.json")

run_cmd do
  liftIO <| IO.FS.writeFile (← liftIO exampleOutputPath) "[]"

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

syntax (name := exportExample) "export_example " str " := " term : command

elab_rules : command
  | `(export_example $metadata:str := $body:term) => do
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
      let path ← exampleOutputPath
      let raw ← IO.FS.readFile path
      let previous ← match Json.parse raw with
        | .ok (.arr values) => pure values
        | _ => throw (IO.userError "Invalid fixture output accumulator")
      IO.FS.writeFile path (Json.arr (previous.push (Json.mkObj [("spec",spec),("gates",Json.arr gates)]))).compress

open SQIR

export_example "{\"name\":\"ghz\",\"width\":0,\"prefix\":0}" :=
  (Examples.GHZ.circuit 0 0 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":1,\"prefix\":1}" :=
  (Examples.GHZ.circuit 1 1 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":2,\"prefix\":2}" :=
  (Examples.GHZ.circuit 2 2 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":3,\"prefix\":3}" :=
  (Examples.GHZ.circuit 3 3 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":4,\"prefix\":4}" :=
  (Examples.GHZ.circuit 4 4 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":5,\"prefix\":5}" :=
  (Examples.GHZ.circuit 5 5 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":6,\"prefix\":6}" :=
  (Examples.GHZ.circuit 6 6 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":7,\"prefix\":7}" :=
  (Examples.GHZ.circuit 7 7 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":4,\"prefix\":1}" :=
  (Examples.GHZ.circuit 4 1 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":5,\"prefix\":2}" :=
  (Examples.GHZ.circuit 5 2 (by omega)).toProgram.lower
export_example "{\"name\":\"ghz\",\"width\":7,\"prefix\":3}" :=
  (Examples.GHZ.circuit 7 3 (by omega)).toProgram.lower
export_example "{\"name\":\"deutsch\",\"width\":2,\"oracle\":0}" :=
  (Examples.Deutsch.circuit (Examples.Deutsch.oracle (fun _ => false))).toProgram.lower
export_example "{\"name\":\"deutsch\",\"width\":2,\"oracle\":1}" :=
  (Examples.Deutsch.circuit (Examples.Deutsch.oracle (fun _ => true))).toProgram.lower
export_example "{\"name\":\"deutsch\",\"width\":2,\"oracle\":2}" :=
  (Examples.Deutsch.circuit (Examples.Deutsch.oracle (fun b => b))).toProgram.lower
export_example "{\"name\":\"deutsch\",\"width\":2,\"oracle\":3}" :=
  (Examples.Deutsch.circuit (Examples.Deutsch.oracle (fun b => !b))).toProgram.lower
export_example "{\"name\":\"bv\",\"width\":0,\"secret\":0}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (fun _ : Fin 0 => false)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":1,\"secret\":0}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false] : Register 1)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":1,\"secret\":1}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true] : Register 1)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":2,\"secret\":0}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false] : Register 2)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":2,\"secret\":1}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false] : Register 2)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":2,\"secret\":2}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true] : Register 2)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":2,\"secret\":3}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true] : Register 2)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":0}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, false] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":1}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, false] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":2}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true, false] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":3}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, false] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":4}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, true] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":5}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, true] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":6}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true, true] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":3,\"secret\":7}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, true] : Register 3)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":0}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, false, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":1}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, false, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":2}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true, false, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":3}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, false, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":4}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, true, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":5}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, true, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":6}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true, true, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":7}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, true, false] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":8}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, false, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":9}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, false, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":10}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true, false, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":11}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, false, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":12}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, true, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":13}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, true, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":14}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, true, true, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":4,\"secret\":15}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, true, true] : Register 4)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":5,\"secret\":0}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![false, false, false, false, false] : Register 5)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":5,\"secret\":13}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, false, true, true, false] : Register 5)).toProgram).lower
export_example "{\"name\":\"bv\",\"width\":5,\"secret\":31}" :=
  (Examples.BernsteinVazirani.circuit (Examples.BernsteinVazirani.oracle (![true, true, true, true, true] : Register 5)).toProgram).lower
export_example "{\"name\":\"bit_flip\",\"width\":5,\"error\":0}" :=
  (Examples.ThreeQubitCode.BitFlip.circuit .none).toNative
export_example "{\"name\":\"bit_flip\",\"width\":5,\"error\":1}" :=
  (Examples.ThreeQubitCode.BitFlip.circuit .q0).toNative
export_example "{\"name\":\"bit_flip\",\"width\":5,\"error\":2}" :=
  (Examples.ThreeQubitCode.BitFlip.circuit .q1).toNative
export_example "{\"name\":\"bit_flip\",\"width\":5,\"error\":3}" :=
  (Examples.ThreeQubitCode.BitFlip.circuit .q2).toNative
export_example "{\"name\":\"phase_flip\",\"width\":5,\"error\":0}" :=
  (Examples.ThreeQubitCode.PhaseFlip.circuit .none).toNative
export_example "{\"name\":\"phase_flip\",\"width\":5,\"error\":1}" :=
  (Examples.ThreeQubitCode.PhaseFlip.circuit .q0).toNative
export_example "{\"name\":\"phase_flip\",\"width\":5,\"error\":2}" :=
  (Examples.ThreeQubitCode.PhaseFlip.circuit .q1).toNative
export_example "{\"name\":\"phase_flip\",\"width\":5,\"error\":3}" :=
  (Examples.ThreeQubitCode.PhaseFlip.circuit .q2).toNative
export_example "{\"name\":\"double_flip\",\"width\":5}" :=
  (Examples.ThreeQubitCode.BitFlip.encode ++ [Gate.x (0 : Fin 5), Gate.x 1] ++ Examples.ThreeQubitCode.BitFlip.recover ++ Examples.ThreeQubitCode.BitFlip.decode).toNative
