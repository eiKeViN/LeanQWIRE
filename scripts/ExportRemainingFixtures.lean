import SQIR.Examples.DeutschJozsa.Inductive
import SQIR.Examples.QPE.Basic
import SQIR.Examples.Grover.Padded
import SQIR.Examples.Wiesner.Basic
import SQIR.Examples.Simon
import SQIR.Examples.Superdense
import SQIR.Examples.Teleport
import SQIR.Examples.NineQubitCode.Basic
import SQIR.Examples.QPE.Reversal
import Lean

/-! Reify actual native gate-list definitions. Real angle expressions are reflected as exact
rational affine expressions a*pi+b; no second hand-written copy of the emitted word is used. -/

open Lean Elab Command Meta

def exampleOutputPath : IO String := do
  pure ((← IO.getEnv "LEANQWIRE_REMAINING_OUTPUT").getD "/tmp/leanqwire-remaining-fixtures.json")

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
  if fn == some ``HPow.hPow || fn == some ``Pow.pow then
    let (l,r) ← lastTwo xs
    let k ← withTransparency .all (whnf r)
    let some n ← Meta.getNatValue? k | throwError "Non-natural scalar exponent {r}"
    let (a,b) ← reflectScalar l
    if n == 0 then return (0,1)
    if n == 1 then return (a,b)
    unless a == 0 do throwError "Nonlinear pi power in angle {input}"
    return (0,b^n)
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

private partial def reflectProgram (input : Expr) : MetaM Json := do
  let e ← withTransparency .default (whnf input)
  let xs := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``SQIR.Program.skip => return Json.mkObj [("kind", toJson "skip")]
  | some ``SQIR.Program.seq =>
    return Json.mkObj [("kind",toJson "seq"),("first",← reflectProgram xs[1]!),
      ("second",← reflectProgram xs[2]!)]
  | some ``SQIR.Program.unitary =>
    let native ← mkAppM ``SQIR.UnitaryProgram.lower #[xs[1]!]
    return Json.mkObj [("kind",toJson "unitary"),("gates",Json.arr (← reflectCircuit native))]
  | some ``SQIR.Program.measure =>
    return Json.mkObj [("kind",toJson "measure"),("q",toJson (← reflectPosition xs[1]!)),
      ("true",← reflectProgram xs[2]!),("false",← reflectProgram xs[3]!)]
  | _ => throwError "Unsupported actual measured program: {e}"

syntax "export_program " str " := " term : command
elab_rules : command
  | `(export_program $metadata:str := $body:term) => do
    let spec ← match Json.parse metadata.getString with
      | .ok v => pure v
      | .error e => throwError "{e}"
    let width ← match spec.getObjValAs? Nat "width" with
      | .ok v => pure v
      | .error e => throwError "{e}"
    let program ← liftTermElabM do
      let e ← Term.elabTerm body (some (mkApp (mkConst ``SQIR.Program) (mkNatLit width)))
      Term.synthesizeSyntheticMVarsNoPostponing
      reflectProgram (← instantiateMVars e)
    liftIO do
      let path ← exampleOutputPath
      let raw ← IO.FS.readFile path
      let previous ← match Json.parse raw with
        | .ok (.arr values) => pure values
        | _ => throw (IO.userError "Invalid fixture output")
      IO.FS.writeFile path (Json.arr (previous.push (Json.mkObj [("spec",spec),("program",program)]))).compress

open SQIR

-- Exhaust all data/preparation/reading strings through width three without maintaining
-- hand-written duplicate instruction words.
run_cmd do
  for n in List.range 4 do
    let reg (v : Nat) : String :=
      if n = 0 then "(fun _ : Fin 0 => false)" else
        "(![" ++ String.intercalate ", " ((List.range n).map (fun q =>
          if v / 2^q % 2 = 1 then "true" else "false")) ++ "] : Register " ++ toString n ++ ")"
    for d in List.range (2^n) do
      for a in List.range (2^n) do
        for b in List.range (2^n) do
          let metadata := (Json.mkObj [("name",toJson "wiesner"),("width",toJson n),
            ("data",toJson d),("alice",toJson a),("bob",toJson b)]).compress
          let source := "export_example " ++ (toJson metadata).compress ++
            " := (Examples.Wiesner.circuit " ++ toString n ++ " " ++ reg d ++ " " ++ reg a ++ " " ++ reg b ++ ").lower"
          let parsed ← match Parser.runParserCategory (← getEnv) `command source with
            | .ok stx => pure stx
            | .error e => throwError "{e}"
          elabCommand parsed

export_example "{\"name\":\"superdense\",\"width\":2,\"b1\":0,\"b2\":0}" :=
  (Examples.Superdense.circuit false false).toNative
export_example "{\"name\":\"superdense\",\"width\":2,\"b1\":0,\"b2\":1}" :=
  (Examples.Superdense.circuit false true).toNative
export_example "{\"name\":\"superdense\",\"width\":2,\"b1\":1,\"b2\":0}" :=
  (Examples.Superdense.circuit true false).toNative
export_example "{\"name\":\"superdense\",\"width\":2,\"b1\":1,\"b2\":1}" :=
  (Examples.Superdense.circuit true true).toNative
export_example "{\"name\":\"simon\",\"width\":4,\"oracle\":\"parity\"}" :=
  (Examples.Simon.circuit (n := 2) (Circuit.toProgram ([Gate.cx (0 : Fin 4) 2 (by decide), Gate.cx 1 2 (by decide)] : Circuit 4))).lower
export_example "{\"name\":\"simon\",\"width\":4,\"oracle\":\"identity\"}" :=
  (Examples.Simon.circuit (n := 2) (Circuit.toProgram ([Gate.cx (0 : Fin 4) 2 (by decide), Gate.cx 1 3 (by decide)] : Circuit 4))).lower
export_example "{\"name\":\"qft_unreversed\",\"width\":1}" :=
  (Examples.QFT.circuit 1).lower
export_example "{\"name\":\"qft_unreversed\",\"width\":2}" :=
  (Examples.QFT.circuit 2).lower
export_example "{\"name\":\"qft_unreversed\",\"width\":3}" :=
  (Examples.QFT.circuit 3).lower
export_example "{\"name\":\"qft_unreversed\",\"width\":4}" :=
  (Examples.QFT.circuit 4).lower
export_example "{\"name\":\"qft_unreversed\",\"width\":5}" :=
  (Examples.QFT.circuit 5).lower
export_example "{\"name\": \"qft\", \"width\": 1}" :=
  (Examples.QFT.fourier 1).lower
export_example "{\"name\": \"iqft\", \"width\": 1}" :=
  (Examples.QFT.inverse 1).lower
export_example "{\"name\": \"qft\", \"width\": 2}" :=
  (Examples.QFT.fourier 2).lower
export_example "{\"name\": \"iqft\", \"width\": 2}" :=
  (Examples.QFT.inverse 2).lower
export_example "{\"name\": \"qft\", \"width\": 3}" :=
  (Examples.QFT.fourier 3).lower
export_example "{\"name\": \"iqft\", \"width\": 3}" :=
  (Examples.QFT.inverse 3).lower
export_example "{\"name\": \"qft\", \"width\": 4}" :=
  (Examples.QFT.fourier 4).lower
export_example "{\"name\": \"iqft\", \"width\": 4}" :=
  (Examples.QFT.inverse 4).lower
export_example "{\"name\": \"qft\", \"width\": 5}" :=
  (Examples.QFT.fourier 5).lower
export_example "{\"name\": \"iqft\", \"width\": 5}" :=
  (Examples.QFT.inverse 5).lower
export_program "{\"name\":\"teleport\",\"width\":3}" := Examples.Teleport.program
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":0,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [], fun j => if j = 0 then some 0 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":0,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [0], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":0,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [0], fun j => if j = 0 then some 0 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":0,\"q\":0,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (0 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":1,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [], fun j => if j = 0 then some 1 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":1,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [1], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":1,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [1], fun j => if j = 0 then some 1 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":0,\"q\":1,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (1 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":2,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [], fun j => if j = 0 then some 2 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":2,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [2], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":0,\"q\":2,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨0, [2], fun j => if j = 0 then some 2 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":0,\"q\":2,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (2 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":0,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [], fun j => if j = 1 then some 0 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":0,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [0], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":0,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [0], fun j => if j = 1 then some 0 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":1,\"q\":0,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (3 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":1,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [], fun j => if j = 1 then some 1 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":1,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [1], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":1,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [1], fun j => if j = 1 then some 1 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":1,\"q\":1,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (4 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":2,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [], fun j => if j = 1 then some 2 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":2,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [2], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":1,\"q\":2,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨1, [2], fun j => if j = 1 then some 2 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":1,\"q\":2,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (5 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":0,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [], fun j => if j = 2 then some 0 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":0,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [0], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":0,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [0], fun j => if j = 2 then some 0 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":2,\"q\":0,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (6 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":1,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [], fun j => if j = 2 then some 1 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":1,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [1], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":1,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [1], fun j => if j = 2 then some 1 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":2,\"q\":1,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (7 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":2,\"kind\":\"x\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [], fun j => if j = 2 then some 2 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":2,\"kind\":\"z\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [2], fun _ => none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_discrete\",\"width\":9,\"block\":2,\"q\":2,\"kind\":\"xz\"}" :=
  (Examples.NineQubitCode.circuit (⟨2, [2], fun j => if j = 2 then some 2 else none⟩ : Examples.NineQubitCode.Error)).lower
export_example "{\"name\":\"nine_unitary\",\"width\":9,\"block\":2,\"q\":2,\"theta\":\"2/7\",\"phi\":\"-1/3\",\"lam\":\"5/4\"}" :=
  (Examples.NineQubitCode.encode.seq ((UnitaryProgram.single (8 : Fin 9) (2*Real.pi/7) (-Real.pi/3) (5*Real.pi/4)).seq Examples.NineQubitCode.decode)).lower
export_example "{\"name\":\"dj\",\"width\":3,\"oracle\":0}" :=
  (Examples.DeutschJozsa.circuit (n := 2) (UnitaryProgram.skip 3)).lower
export_example "{\"name\":\"dj\",\"width\":3,\"oracle\":1}" :=
  (Examples.DeutschJozsa.circuit (n := 2) (Circuit.toProgram ([Gate.x (0 : Fin 3)] : Circuit 3))).lower
export_example "{\"name\":\"dj\",\"width\":3,\"oracle\":2}" :=
  (Examples.DeutschJozsa.circuit (n := 2) (Circuit.toProgram ([Gate.cx (1 : Fin 3) 0 (by decide)] : Circuit 3))).lower
export_example "{\"name\":\"dj\",\"width\":3,\"oracle\":3}" :=
  (Examples.DeutschJozsa.circuit (n := 2) (UnitaryProgram.CCX (1 : Fin 3) 2 0 (by decide) (by decide) (by decide))).lower
export_example "{\"name\":\"dj\",\"width\":4,\"oracle\":0}" :=
  (Examples.DeutschJozsa.circuit (n := 3) (UnitaryProgram.skip 4)).lower
export_example "{\"name\":\"dj\",\"width\":4,\"oracle\":1}" :=
  (Examples.DeutschJozsa.circuit (n := 3) (Circuit.toProgram ([Gate.x (0 : Fin 4)] : Circuit 4))).lower
export_example "{\"name\":\"dj\",\"width\":4,\"oracle\":2}" :=
  (Examples.DeutschJozsa.circuit (n := 3) (Circuit.toProgram ([Gate.cx (1 : Fin 4) 0 (by decide)] : Circuit 4))).lower
export_example "{\"name\":\"dj\",\"width\":4,\"oracle\":3}" :=
  (Examples.DeutschJozsa.circuit (n := 3) (UnitaryProgram.CCX (1 : Fin 4) 2 0 (by decide) (by decide) (by decide))).lower
export_example "{\"name\":\"grover\",\"width\":2,\"iterations\":0}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 1) 0).lower
export_example "{\"name\":\"grover\",\"width\":2,\"iterations\":1}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 1) 1).lower
export_example "{\"name\":\"grover\",\"width\":2,\"iterations\":2}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 1) 2).lower
export_example "{\"name\":\"grover\",\"width\":2,\"iterations\":3}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 1) 3).lower
export_example "{\"name\":\"grover\",\"width\":2,\"iterations\":4}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 1) 4).lower
export_example "{\"name\":\"grover\",\"width\":3,\"iterations\":0}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 2) 0).lower
export_example "{\"name\":\"grover\",\"width\":3,\"iterations\":1}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 2) 1).lower
export_example "{\"name\":\"grover\",\"width\":3,\"iterations\":2}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 2) 2).lower
export_example "{\"name\":\"grover\",\"width\":3,\"iterations\":3}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 2) 3).lower
export_example "{\"name\":\"grover\",\"width\":3,\"iterations\":4}" :=
  (Examples.Grover.circuit (Examples.Grover.phaseAll 2) 4).lower
export_example "{\"name\":\"grover_padded\",\"width\":3,\"iterations\":0}" :=
  (Examples.Grover.Padded.circuit (n := 1) (s := 0) (UnitaryProgram.CCX (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) 0).lower
export_example "{\"name\":\"grover_padded\",\"width\":3,\"iterations\":1}" :=
  (Examples.Grover.Padded.circuit (n := 1) (s := 0) (UnitaryProgram.CCX (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) 1).lower
export_example "{\"name\":\"grover_padded\",\"width\":3,\"iterations\":2}" :=
  (Examples.Grover.Padded.circuit (n := 1) (s := 0) (UnitaryProgram.CCX (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) 2).lower
export_example "{\"name\":\"grover_padded\",\"width\":3,\"iterations\":3}" :=
  (Examples.Grover.Padded.circuit (n := 1) (s := 0) (UnitaryProgram.CCX (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) 3).lower
export_example "{\"name\":\"qpe\",\"width\":2,\"precision\":1,\"phase\":0}" :=
  (Examples.QPE.circuit 1 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*0/(2^1)))).lower
export_example "{\"name\":\"qpe\",\"width\":2,\"precision\":1,\"phase\":1}" :=
  (Examples.QPE.circuit 1 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*1/(2^1)))).lower
export_example "{\"name\":\"qpe\",\"width\":3,\"precision\":2,\"phase\":0}" :=
  (Examples.QPE.circuit 2 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*0/(2^2)))).lower
export_example "{\"name\":\"qpe\",\"width\":3,\"precision\":2,\"phase\":1}" :=
  (Examples.QPE.circuit 2 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*1/(2^2)))).lower
export_example "{\"name\":\"qpe\",\"width\":3,\"precision\":2,\"phase\":2}" :=
  (Examples.QPE.circuit 2 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*2/(2^2)))).lower
export_example "{\"name\":\"qpe\",\"width\":3,\"precision\":2,\"phase\":3}" :=
  (Examples.QPE.circuit 2 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*3/(2^2)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":0}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*0/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":1}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*1/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":2}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*2/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":3}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*3/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":4}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*4/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":5}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*5/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":6}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*6/(2^3)))).lower
export_example "{\"name\":\"qpe\",\"width\":4,\"precision\":3,\"phase\":7}" :=
  (Examples.QPE.circuit 3 (UnitaryProgram.U1 (0 : Fin 1) (2*Real.pi*7/(2^3)))).lower
