/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Diagram.Basic
public import ViCAR.Tactic.Diagram.Operations

/-!
# Elaborated diagram trees with retained original atoms

The metadata tree retains actual Lean expressions and both endpoint objects for
future display clients. Its reflected typed expression is checked through the
ordinary evaluator. Recognition never unfolds an unrecognized morphism.
-/

public meta section

namespace ViCAR.Tactic.Diagram

open Lean Meta

/-- A structural atom's presentation role; its actual raw arrow is retained. -/
inductive AtomKind where
  | opaque
  | associator (inverse : Bool)
  | leftUnitor (inverse : Bool)
  | rightUnitor (inverse : Bool)
  | braiding (inverse : Bool)
  | inverse
  | dagger
  | transport
  deriving Inhabited, BEq

/-- Recognized diagram operations, independent of pretty-printed text. -/
inductive NodeKind where
  | atom (kind : AtomKind)
  | identity
  | composition
  | tensor
  deriving Inhabited, BEq

/-- One typed metadata node, retaining the original Lean term and reflected syntax. -/
inductive Tree where
  | node (source target original reflected : Expr) (kind : NodeKind) (children : Array Tree)

def Tree.source : Tree → Expr | .node source _ _ _ _ _ => source
def Tree.target : Tree → Expr | .node _ target _ _ _ _ => target
def Tree.original : Tree → Expr | .node _ _ original _ _ _ => original
def Tree.reflected : Tree → Expr | .node _ _ _ reflected _ _ => reflected
def Tree.kind : Tree → NodeKind | .node _ _ _ _ kind _ => kind
def Tree.children : Tree → Array Tree | .node _ _ _ _ _ children => children

/-- Count retained nodes without expanding any atom's body. -/
partial def Tree.nodeCount (tree : Tree) : Nat :=
  1 + tree.children.foldl (fun n child => n + child.nodeCount) 0

/-- Count actual generators; structural arrows remain generators during foliation. -/
partial def Tree.atomCount (tree : Tree) : Nat :=
  match tree.kind with
  | .atom _ => 1
  | _ => tree.children.foldl (fun n child => n + child.atomCount) 0

private def structuralKind (name : Name) (inverse : Bool) : Option AtomKind :=
  if name == ``MonoidalData.associator ||
      name == `CategoryTheory.MonoidalCategoryStruct.associator then some (.associator inverse)
  else if name == ``MonoidalData.leftUnitor ||
      name == `CategoryTheory.MonoidalCategoryStruct.leftUnitor then some (.leftUnitor inverse)
  else if name == ``MonoidalData.rightUnitor ||
      name == `CategoryTheory.MonoidalCategoryStruct.rightUnitor then some (.rightUnitor inverse)
  else if name == ``BraidedData.braiding ||
      name == `CategoryTheory.BraidedCategory.braiding then some (.braiding inverse)
  else none

/-- Classify visible structural syntax while preserving it as a typed atom. -/
def classifyAtom (e : Expr) : AtomKind := Id.run do
  let e := e.consumeMData
  let name := e.getAppFn.constName?.getD .anonymous
  let inverse := name == ``IsoData.inv || name == `CategoryTheory.Iso.inv
  if name == ``IsoData.hom || name == `CategoryTheory.Iso.hom || inverse then
    if let some iso := e.getAppArgs.back? then
      if let some kind := structuralKind (iso.getAppFn.constName?.getD .anonymous) inverse then
        return kind
    if inverse then return .inverse
  if name == `CategoryTheory.inv then return .inverse
  if name == `VyZX.ZX.adjoint || name == `Matrix.conjTranspose then return .dagger
  if name == `Eq.rec || name == `Eq.ndrec || name == `Eq.mp || name == `Eq.mpr ||
      name == `VyZX.ZX.cast || name == `ViCAR.ZXModel.wireTransport ||
      name == `CategoryTheory.eqToHom then return .transport
  return .opaque

private def reflected (ctx : Context) (name : Name) (args : Array (Option Expr)) :
    MetaM Expr :=
  mkAppOptM name (#[some ctx.objects, some ctx.data, some ctx.monoidal] ++ args)

/-- Reify one raw arrow, retaining both boundaries supplied by its surrounding syntax. -/
partial def reify (ctx : Context) (source target e : Expr) : MetaM Tree := do
  let e := (← instantiateMVars e).consumeMData
  if let some args ← ctx.matchComposition? e then
    let f := args[3]!
    let g := args[4]!
    let endpointsMatch ← withNewMCtxDepth <| withTransparency .default do
      return (← isDefEq source args[0]!) && (← isDefEq target args[2]!)
    if endpointsMatch && properSubexpression e f && properSubexpression e g then
      let left ← reify ctx args[0]! args[1]! f
      let right ← reify ctx args[1]! args[2]! g
      let diagramExpr ← reflected ctx ``ViCAR.Diagram.Expr.comp
        #[some args[0]!, some args[1]!, some args[2]!,
          some left.reflected, some right.reflected]
      return .node source target e diagramExpr .composition #[left, right]
  if let some args ← ctx.matchTensor? e then
    let f := args[4]!
    let g := args[5]!
    let inferredSource ← mkAppOptM ``MonoidalData.tensorObj
      #[some ctx.objects, some ctx.data, some ctx.monoidal, some args[0]!, some args[2]!]
    let inferredTarget ← mkAppOptM ``MonoidalData.tensorObj
      #[some ctx.objects, some ctx.data, some ctx.monoidal, some args[1]!, some args[3]!]
    let endpointsMatch ← withNewMCtxDepth <| withTransparency .default do
      return (← isDefEq source inferredSource) && (← isDefEq target inferredTarget)
    if endpointsMatch && properSubexpression e f && properSubexpression e g then
      let left ← reify ctx args[0]! args[1]! f
      let right ← reify ctx args[2]! args[3]! g
      let diagramExpr ← reflected ctx ``ViCAR.Diagram.Expr.tensor
        #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
          some left.reflected, some right.reflected]
      return .node source target e diagramExpr .tensor #[left, right]
  if ← withNewMCtxDepth <| withTransparency .default <| isDefEq source target then
    if let some args ← ctx.matchIdentity? e then
      if ← withNewMCtxDepth <| withTransparency .default <| isDefEq source args[0]! then
        let diagramExpr ← reflected ctx ``ViCAR.Diagram.Expr.id #[some source]
        return .node source target e diagramExpr .identity #[]
    if ← ctx.isIdentityAt source e then
      let diagramExpr ← reflected ctx ``ViCAR.Diagram.Expr.id #[some source]
      return .node source target e diagramExpr .identity #[]
  let diagramExpr ← reflected ctx ``ViCAR.Diagram.Expr.atom #[some source, some target, some e]
  return .node source target e diagramExpr (.atom (classifyAtom e)) #[]

/-- Materialize selected object operations without unfolding an unknown object. -/
partial def materializeObject (ctx : Context) (object : Expr) : MetaM Expr := do
  let object := object.consumeMData
  let args := object.getAppArgs
  if object.isAppOfArity ``MonoidalData.tensorObj 5 then
    if ← withNewMCtxDepth <| withTransparency .default <| isDefEq args[2]! ctx.monoidal then
      let left ← materializeObject ctx args[3]!
      let right ← materializeObject ctx args[4]!
      let fallback ← mkAppOptM ``MonoidalData.tensorObj
        #[some ctx.objects, some ctx.data, some ctx.monoidal]
      let operation ← selectedProjection ctx.monoidal 0 fallback
      return (mkAppN operation #[left, right]).headBeta
  if object.isAppOfArity ``MonoidalData.tensorUnit 3 then
    if ← withNewMCtxDepth <| withTransparency .default <| isDefEq args[2]! ctx.monoidal then
      return ← selectedProjection ctx.monoidal 1 object
  match object with
  | .app fn arg => return mkApp (← materializeObject ctx fn) (← materializeObject ctx arg)
  | _ => return object

/-- Render reflected syntax as an actual raw arrow while leaving all atoms opaque. -/
partial def materialize (ctx : Context) (diagramExpr : Expr) : MetaM Expr := do
  let diagramExpr ← whnf diagramExpr
  let args := diagramExpr.getAppArgs
  if diagramExpr.isAppOfArity ``ViCAR.Diagram.Expr.atom 6 then return args[5]!
  if diagramExpr.isAppOfArity ``ViCAR.Diagram.Expr.id 4 then
    return (mkApp ctx.identity (← materializeObject ctx args[3]!)).headBeta
  if diagramExpr.isAppOfArity ``ViCAR.Diagram.Expr.comp 8 then
    let f ← materialize ctx args[6]!
    let g ← materialize ctx args[7]!
    let objects ← (#[args[3]!, args[4]!, args[5]!]).mapM (materializeObject ctx)
    return (mkAppN ctx.composition (objects ++ #[f, g])).headBeta
  if diagramExpr.isAppOfArity ``ViCAR.Diagram.Expr.tensor 9 then
    let f ← materialize ctx args[7]!
    let g ← materialize ctx args[8]!
    let objects ← (#[args[3]!, args[4]!, args[5]!, args[6]!]).mapM (materializeObject ctx)
    return (mkAppN ctx.tensor (objects ++ #[f, g])).headBeta
  throwError "ViCAR: normalized diagram did not reduce to typed expression constructors"

end ViCAR.Tactic.Diagram
