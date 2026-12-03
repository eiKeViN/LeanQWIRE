/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Display.Protocol
public import ViCAR.Tactic.Foliation
public import ViCAR.Tactic.Monoidal

/-!
# Display extraction from retained typed diagram metadata

C5 supplies operation recognition and actual object boundaries. Object ports are
flattened only with the selected tensor; unknown arrows stay black boxes. Numeric
ZX widths expand to individual ports within a fixed display bound, while symbolic
widths remain labelled bundles. Presentation never changes a proof goal.
-/

public meta section

namespace ViCAR.Display

open Lean Meta
open ViCAR.Tactic (rawRelation?)
open ViCAR.Tactic.Diagram (Tree NodeKind AtomKind)


/-- A rendering bound, independent of any mathematical dimension restriction. -/
def maxExpandedPorts : Nat := 32

private def text (e : Expr) : MetaM String := do
  let s := (← withOptions
    (fun opts => opts.set `pp.maxSteps (1000 : Nat) |>.set `pp.maxDepth (16 : Nat))
    (ppExpr e)).pretty
  return if s.length ≤ 240 then s else String.ofList (s.toList.take 237) ++ "…"

private def isZX (ctx : ViCAR.Tactic.Diagram.Context) : Bool :=
  ctx.data.getAppFn.isConstOf `ViCAR.ZXModel.data ||
    ctx.tensor.getAppFn.isConstOf `VyZX.ZX.stack

private def objectOperations (ctx : ViCAR.Tactic.Diagram.Context) : MetaM (Expr × Expr) := do
  let tensor ← mkAppOptM ``MonoidalData.tensorObj
    #[some ctx.objects, some ctx.data, some ctx.monoidal]
  let unit ← mkAppOptM ``MonoidalData.tensorUnit
    #[some ctx.objects, some ctx.data, some ctx.monoidal]
  return (← ViCAR.Tactic.Diagram.selectedProjection ctx.monoidal 0 tensor,
    ← ViCAR.Tactic.Diagram.selectedProjection ctx.monoidal 1 unit)

/-- Flatten selected tensor boundaries, retaining symbolic widths as visible bundles. -/
partial def ports (ctx : ViCAR.Tactic.Diagram.Context) (object : Expr) (fuel : Nat := 64) :
    MetaM (Array Port) := do
  let object := (← instantiateMVars object).consumeMData
  -- Decode known object tags without normalizing their payload: reducing `n + 2`
  -- to successors would hide a visible selected tensor boundary.
  if fuel > 0 && object.isAppOfArity ``CategoryData.QuotientCat.obj 3 then
    if let some raw ← withTransparency .default <| project? object.getAppArgs[2]! 0 then
      return ← ports ctx raw (fuel - 1)
  if isZX ctx then
    if let some n ← getNatValue? object then
      if n ≤ maxExpandedPorts then
        return (Array.range n).map fun i => { label := s!"q{i}" }
    -- Symbolic register expressions can still expose known tensor boundaries.
  let (tensor, unit) ← objectOperations ctx
  if !object.hasExprMVar &&
      (← withNewMCtxDepth <| withTransparency .default <| isDefEq object unit) then
    return #[]
  if fuel > 0 then
    let fallback ← mkAppOptM ``MonoidalData.tensorObj
      #[some ctx.objects, some ctx.data, some ctx.monoidal]
    let mut factors? : Option (Expr × Expr) := none
    for operation in [fallback, tensor] do
      if let some args ← ViCAR.Tactic.Diagram.matchOperation? operation object then
        if args.size == 2 &&
            ViCAR.Tactic.Diagram.properSubexpression object args[0]! &&
            ViCAR.Tactic.Diagram.properSubexpression object args[1]! then
          factors? := some (args[0]!, args[1]!)
          break
    -- Arithmetic notation elaborates through these class projections. Check the
    -- actual selected tensor before exposing its visible operands; an arbitrary
    -- object definition or an alternative tensor is never unfolded here.
    if factors?.isNone && !object.hasExprMVar &&
        (object.isAppOfArity ``HAdd.hAdd 6 || object.isAppOfArity ``Add.add 4 ||
          object.isAppOfArity ``Nat.add 2) then
      let args := object.getAppArgs
      let A := args[args.size - 2]!
      let B := args[args.size - 1]!
      if ← withNewMCtxDepth <| withTransparency .default <|
          isDefEq (mkApp2 tensor A B) object then
        factors? := some (A, B)
    if let some (A, B) := factors? then
      let left ← ports ctx A (fuel - 1)
      let right ← ports ctx B (fuel - 1)
      if left.size + right.size ≤ maxExpandedPorts then return left ++ right
  return #[{ label := ← text object, bundle := isZX ctx }]

private def atomPresentation (e : Expr) (kind : AtomKind) : String × Bool :=
  match kind with
  | .associator inverse => ("associator", inverse)
  | .leftUnitor inverse => ("leftUnitor", inverse)
  | .rightUnitor inverse => ("rightUnitor", inverse)
  | .braiding inverse => ("braiding", inverse)
  | .inverse => ("inverse", true)
  | .dagger => ("dagger", false)
  | .transport => ("transport", false)
  | .opaque =>
    let name := e.consumeMData.getAppFn.constName?.getD .anonymous
    if name == `VyZX.ZX.blockSwap || name == `VyZX.ZX.swap then ("braiding", false)
    else if name == `VyZX.ZX.associator then ("associator", false)
    else if name == `VyZX.ZX.invassociator then ("associator", true)
    else if name == `ViCAR.ZXModel.wireTransport || name == `VyZX.ZX.cast then
      ("transport", false)
    else ("opaque", false)

private def routing (boundaryPorts : Expr → MetaM (Array Port)) (tree : Tree) (kind : String)
    (inverse : Bool) (source target : Array Port) : MetaM (Array Nat) := do
  if kind != "braiding" then
    if ["associator", "leftUnitor", "rightUnitor"].contains kind &&
        source.map (·.label) == target.map (·.label) &&
        source.map (·.bundle) == target.map (·.bundle) then
      return Array.range source.size
    return #[]
  let e := tree.original.consumeMData
  let name := e.getAppFn.constName?.getD .anonymous
  if name == `VyZX.ZX.swap && source.size == 2 && target.size == 2 then
    return #[1, 0]
  let iso? := if name == ``IsoData.hom || name == ``IsoData.inv ||
      name == `CategoryTheory.Iso.hom || name == `CategoryTheory.Iso.inv then
    e.getAppArgs.back? else some e
  let some iso := iso? | return #[]
  let args := iso.getAppArgs
  if args.size < 2 then return #[]
  let left ← boundaryPorts args[args.size - 2]!
  let right ← boundaryPorts args[args.size - 1]!
  let a := left.size
  let b := right.size
  if a + b != source.size || source.size != target.size then return #[]
  let first := if inverse then b else a
  let second := if inverse then a else b
  return (Array.range second).map (first + ·) ++ Array.range first

private partial def fromTree (boundaryPorts : Expr → MetaM (Array Port))
    (tree : Tree) (fuel : Nat) :
    MetaM View := do
  let source ← boundaryPorts tree.source
  let target ← boundaryPorts tree.target
  let sourceObject ← text tree.source
  let targetObject ← text tree.target
  let label ← text tree.original
  if fuel == 0 then
    return .node "atom" label source target #[] "opaque" false #[]
      sourceObject targetObject true
  match tree.kind with
  | .identity =>
    return .node "identity" "id" source target #[] "" false (Array.range source.size)
      sourceObject targetObject
  | .composition | .tensor =>
    let children ← tree.children.mapM fun child => fromTree boundaryPorts child (fuel - 1)
    let kind := if tree.kind == .composition then "composition" else "tensor"
    let compatible := if kind == "tensor" then
        children.foldl (fun n child => n + child.source.size) 0 == source.size &&
        children.foldl (fun n child => n + child.target.size) 0 == target.size
      else children.size == 2 && children[0]!.source.size == source.size &&
        children[1]!.target.size == target.size &&
        children[0]!.target.size == children[1]!.source.size
    unless compatible do
      return .node "atom" label source target #[] "opaque" false #[]
        sourceObject targetObject true
    return .node kind "" source target children "" false #[] sourceObject targetObject
  | .atom atomKind =>
    let (kind, inverse) := atomPresentation tree.original atomKind
    let permutation ← routing boundaryPorts tree kind inverse source target
    return .node "atom" label source target #[] kind inverse permutation sourceObject targetObject

private def extractWith (ctx : ViCAR.Tactic.Diagram.Context)
    (boundaryPorts : Expr → MetaM (Array Port)) (A B e : Expr) : MetaM View := do
  if e.sizeWithoutSharing > 8000 then
    return .node "atom" (← text e) (← boundaryPorts A) (← boundaryPorts B) #[] "opaque"
      false #[] (← text A) (← text B) true
  let tree ← ViCAR.Tactic.Diagram.reify ctx A B e
  if tree.nodeCount > 256 then
    return .node "atom" (← text e) (← boundaryPorts A) (← boundaryPorts B) #[] "opaque"
      false #[] (← text A) (← text B) true
  fromTree boundaryPorts tree 64

/-- Extract one actual typed morphism with bounded presentation expansion. -/
def extract (ctx : ViCAR.Tactic.Diagram.Context) (A B e : Expr) : MetaM View :=
  withoutModifyingState <| extractWith ctx (fun X => ports ctx X) A B e

private def relationLabel (ctx : ViCAR.Tactic.Diagram.Context) (type : Expr) : MetaM String := do
  let head := type.consumeMData.getAppFn.constName?.getD .anonymous
  if head == `VyZX.ZX.Exact then return "Exact ZX"
  if head == `VyZX.ZX.Proportional then return "Projective ZX"
  if ctx.data.getAppFn.isConstOf `ViCAR.ZXModel.data then
    let mode := ctx.data.getAppArgs.back!
    if mode.isConstOf `ViCAR.ZXModel.Mode.exact then return "Exact ZX"
    if mode.isConstOf `ViCAR.ZXModel.Mode.projective then return "Projective ZX"
  return if (← whnf type).isAppOfArity ``Eq 3 then "Equality" else "Semantic relation"

/-- Lift exactly the selected raw tensor, independently of any ambient tensor instance. -/
private def quotientContext (ctx : ViCAR.Tactic.Diagram.Context) :
    MetaM ViCAR.Tactic.Diagram.Context := do
  let objects ← mkAppOptM ``CategoryData.QuotientCat #[some ctx.objects, some ctx.data]
  let category ← mkAppOptM ``CategoryData.quotientCategory
    #[some ctx.objects, some ctx.data, none]
  let monoidal ← mkAppOptM ``MonoidalData.monoidalCategory
    #[some ctx.objects, some ctx.data, none, some ctx.monoidal, none]
  ViCAR.Tactic.Diagram.Context.ofMonoidal
    (← mkAppOptM ``MonoidalData.ofCategory #[some objects, some category, some monoidal])

private def quotientPorts (ctx : ViCAR.Tactic.Diagram.Context) (object : Expr) :
    MetaM (Array Port) := do
  let fallback ← mkAppOptM ``CategoryData.QuotientCat.obj
    #[some ctx.objects, some ctx.data, some object]
  let raw ← withTransparency .default <| project? object 0
  ports ctx (raw.getD fallback)

private def quotientMorphism (raw native : ViCAR.Tactic.Diagram.Context) (e : Expr) :
    MetaM Expr := do
  if e.sizeWithoutSharing > 8000 then return e
  let context ← ViCAR.Tactic.Monoidal.Context.ofMonoidal raw.monoidal
  let selected := native.monoidal.getAppArgs.back!
  -- Reuse the native presentation adapter under exactly this selected tensor.
  -- The local instance and its references never escape into the proof context.
  withLetDecl `vicarDisplayTensor (← inferType selected) selected fun inst => do
    let presented ← ViCAR.Tactic.Monoidal.nativeMorphism context e (useConsumerRules := false)
    let presented ← zetaDeltaFVars presented #[inst.fvarId!]
    let presented ← Meta.transform presented (pre := fun term =>
      pure <| if term.isAppOfArity ``id 2 then .visit term.getAppArgs[1]! else .continue)
    if ← withTransparency .default <| isDefEq presented e then return presented
    return e

private def quotientLabel (ctx : ViCAR.Tactic.Diagram.Context) (type : Expr) : MetaM String := do
  let label ← relationLabel ctx type
  return if label == "Equality" then "Selected quotient equality" else label

private def equationScene? (ctx : ViCAR.Tactic.Diagram.Context)
    (boundaryPorts : Expr → MetaM (Array Port)) (label : String) (type : Expr)
    (present : Expr → MetaM Expr := fun e => pure e) :
    MetaM (Option Scene) := do
  let saved ← saveState
  let relation? ← try rawRelation? type (some ctx.data) catch _ => pure none
  let some (_, A, B, f, g) := relation? | saved.restore; return none
  if [A, B, f, g].any (·.hasExprMVar) then
    return some {
      message := "This relation does not determine its morphisms and object boundaries." }
  return some {
    status := "ok"
    relationLabel := label
    «lhs» := some (← extractWith ctx boundaryPorts A B (← present f))
    «rhs» := some (← extractWith ctx boundaryPorts A B (← present g))
  }

/-- Extract a raw equation or its selected native quotient after categorical automation.

The quotient adapter retains the original tensor, relation label and boundary decoder;
it does not choose representatives of opaque quotient morphisms.
-/
def sceneFromGoal (ctx? : Option ViCAR.Tactic.Diagram.Context) (type : Expr) : MetaM Scene :=
    withoutModifyingState do
  try
    let ctx ← ctx?.getDM (ViCAR.Tactic.Diagram.nativeContext (← whnf type))
    if let some scene ← equationScene? ctx (fun X => ports ctx X) (← relationLabel ctx type)
        type then return scene
    if ctx?.isSome then
      let native ← quotientContext ctx
      if let some scene ← equationScene? native (quotientPorts ctx) (← quotientLabel ctx type)
          (← whnf type) (quotientMorphism ctx native) then return scene
    return { message := "Select a supported morphism equation or supply its monoidal data." }
  catch ex =>
    return { status := "unsupported", message := ← ex.toMessageData.toString }

private def morphismBounds? (ctx : ViCAR.Tactic.Diagram.Context) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let saved ← saveState
  let hom ← mkAppOptM ``CategoryData.Hom #[some ctx.objects, some ctx.data]
  let (args, _, _) ← forallMetaTelescope (← inferType hom)
  unless ← withTransparency .default <| isDefEq (mkAppN hom args) (← inferType e) do
    saved.restore
    return none
  let args ← args.mapM instantiateMVars
  if args.any (·.hasExprMVar) then
    throwError "The selected hom type does not determine its object boundaries."
  return some (args[0]!, args[1]!)

/-- Extract a raw or selected quotient morphism with determined object boundaries. -/
def sceneFromMorphism (ctx : ViCAR.Tactic.Diagram.Context) (e : Expr) : MetaM Scene :=
    withoutModifyingState do
  try
    if let some (A, B) ← morphismBounds? ctx e then
      return { status := "ok", selected := some (← extractWith ctx (fun X => ports ctx X) A B e) }
    let native ← quotientContext ctx
    if let some (A, B) ← morphismBounds? native e then
      return {
        status := "ok"
        relationLabel := ← quotientLabel ctx (← mkEq e e)
        selected := some (← extractWith native (quotientPorts ctx) A B
          (← quotientMorphism ctx native e))
      }
    return { message := "The selected expression is not a morphism of this interpretation." }
  catch ex =>
    return { message := ← ex.toMessageData.toString }

end ViCAR.Display
