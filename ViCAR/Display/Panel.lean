/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Display.Extract
public import ProofWidgets.Component.Panel.Basic
public import ProofWidgets.Compat
public meta import Lean.Meta.ExprLens

/-!
# Cursor-sensitive diagram panel

ProofWidgets supplies the current goal and its context on each render. A selected
monoidal datum is retained as an RPC reference, independently of proof-state
transformations. No proof state or mathematical instance is changed by display.
-/

public meta section

namespace ViCAR.Display

open Lean Meta Server Elab Tactic

/-- Dynamic Infoview context plus the optional explicitly selected tensor. -/
structure GetDiagramParams where
  ctx : WithRpcRef Elab.ContextInfo
  mvarId : MVarId
  selectedLocations : Array SubExpr.GoalsLocation := #[]
  monoidal : Option (WithRpcRef ProofWidgets.ExprWithCtx) := none
  deriving RpcEncodable

/-- Static widget properties; Infoview supplies the current goals separately. -/
structure SelectionProps where
  monoidal : Option (WithRpcRef ProofWidgets.ExprWithCtx) := none
  deriving RpcEncodable

private def withSelectedContext (monoidal : Option (WithRpcRef ProofWidgets.ExprWithCtx))
    (k : Option ViCAR.Tactic.Diagram.Context → MetaM Scene) : MetaM Scene := do
  match monoidal with
  | none => k none
  | some ref =>
    let saved := ref.val
    -- Keep declarations supporting the selected expression even if a later tactic
    -- clears them. This context is used only for presentation, never for proving.
    let current ← getLCtx
    let merged := current.foldl (fun acc decl =>
      if acc.contains decl.fvarId then acc else acc.addDecl decl) saved.lctx
    withLCtx merged (← getLocalInstances) do
      let monoidal ← instantiateMVars saved.expr
      if monoidal.hasExprMVar then
        return { message := "The selected tensor still contains unresolved metavariables." }
      k (some (← ViCAR.Tactic.Diagram.Context.ofMonoidal monoidal))

private def atLocation (loc : SubExpr.GoalsLocation) (k : Expr → MetaM Scene) : MetaM Scene :=
  loc.mvarId.withContext do
    match loc.loc with
    | .hyp fvar => k (.fvar fvar)
    | .hypType fvar pos =>
      viewSubexpr (fun _ => k) pos (← instantiateMVars (← fvar.getType))
    | .hypValue fvar pos =>
      let some value ← fvar.getValue? |
        return { message := "The selected hypothesis has no defining value." }
      viewSubexpr (fun _ => k) pos (← instantiateMVars value)
    | .target pos =>
      viewSubexpr (fun _ => k) pos (← instantiateMVars (← loc.mvarId.getType))

private def currentScene (args : GetDiagramParams) : MetaM Scene :=
  args.mvarId.withContext do
    let type ← instantiateMVars (← args.mvarId.getType)
    let mut scene ← withSelectedContext args.monoidal fun ctx? => sceneFromGoal ctx? type
    for loc in args.selectedLocations do
      if loc.mvarId != args.mvarId then continue
      let selected ← atLocation loc fun e =>
        withSelectedContext args.monoidal fun ctx? => do
          try
            let ctx ← ctx?.getDM (ViCAR.Tactic.Diagram.nativeContext (← mkEq e e))
            sceneFromMorphism ctx e
          catch ex => return { message := ← ex.toMessageData.toString }
      if selected.selected.isSome then
        scene := { scene with selected := selected.selected, status := "ok" }
        if scene.lhs.isNone then
          scene := { scene with relationLabel := "Selected morphism", message := "" }
        break
      else
        scene := { scene with message := "The selection is not a supported morphism. " ++
          selected.message }
    return scene

/-- Extract a fresh scene from the actual cursor goal and shift-click selection. -/
@[server_rpc_method]
def getDiagram (args : GetDiagramParams) : RequestM (RequestTask Json) :=
  RequestM.asTask do
    try
      return toJson (← args.ctx.val.runMetaM {} (currentScene args))
    catch ex =>
      return toJson ({ status := "error", message := ex.message } : Scene)

/-- The live panel consumes only presentation data returned by `getDiagram`. -/
@[widget_module]
def Panel : ProofWidgets.Component ProofWidgets.PanelWidgetProps where
  javascript := include_str ".." / "widget" / "dist" / "diagram.js"

/-- Show diagrams throughout the nested proof; `using M` fixes the exact raw tensor. -/
syntax (name := withViCARDiagrams)
  "with_vicar_diagrams" (" using " term)? " => " tacticSeq : tactic

@[tactic withViCARDiagrams]
def evalWithViCARDiagrams : Tactic := fun stx => do
  match stx with
  | `(tactic| with_vicar_diagrams $[using $m]? => $seq) =>
    withMainContext do
      let monoidal ← m.mapM fun m => do
        let value ← Term.elabTerm m none
        Term.synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        discard <| ViCAR.Tactic.Diagram.Context.ofMonoidal value
        if value.hasExprMVar then
          throwError "ViCAR display: the selected MonoidalData must be fully elaborated"
        WithRpcRef.mk (← ProofWidgets.ExprWithCtx.save value)
      let props : SelectionProps := { monoidal }
      Widget.savePanelWidgetInfo Panel.javascriptHash (rpcEncode props) stx
      evalTacticSeq seq
  | _ => throwUnsupportedSyntax

end ViCAR.Display
