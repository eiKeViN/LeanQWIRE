/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal
public meta import Lean.Meta

/-!
# Shared recognition of selected categorical operations

Recognition unfolds the selected data record's projections, retaining the head of
the operation itself. Unknown morphisms are never delta-reduced. Matching a full
typed application preserves endpoint objects even when a hom type is not injective.
The foliation and coherence adapters share this interface.
-/

public meta section

namespace ViCAR.Tactic.Diagram

open Lean Meta

/-- The explicit raw category and tensor selected by an elaborated monoidal datum. -/
structure Context where
  /-- Carrier of objects. -/
  objects : Expr
  /-- Selected raw category data. -/
  data : Expr
  /-- Selected tensor and structural operations. -/
  monoidal : Expr
  /-- Identity function, with only its record projection reduced. -/
  identity : Expr
  /-- Composition function, with only its record projection reduced. -/
  composition : Expr
  /-- Tensor function, with only its record projection reduced. -/
  tensor : Expr

/-- Reduce a field of the selected record, preserving opaque operation arguments. -/
def selectedProjection (record : Expr) (index : Nat) (fallback : Expr) : MetaM Expr :=
  withTransparency .default do
    return (← project? record index).getD fallback

/-- Build a shared operation context from an explicitly selected tensor. -/
def Context.ofMonoidal (monoidal : Expr) : MetaM Context := withTransparency .default do
  let type ← whnf (← inferType monoidal)
  unless type.isAppOfArity ``MonoidalData 2 do
    throwError "ViCAR: `using` expects MonoidalData, with its raw category and tensor choice"
  let args := type.getAppArgs
  let objects := args[0]!
  let data := args[1]!
  let idFallback ← mkAppOptM ``CategoryData.id #[some objects, some data]
  let compFallback ← mkAppOptM ``CategoryData.comp #[some objects, some data]
  let tensorFallback ← mkAppOptM ``MonoidalData.tensorHom
    #[some objects, some data, some monoidal]
  let identity ← selectedProjection data 2 idFallback
  let composition ← selectedProjection data 3 compFallback
  let tensor ← selectedProjection monoidal 2 tensorFallback
  return { objects, data, monoidal, identity, composition, tensor }

/-- Match a selected operation without unfolding the candidate morphism's head. -/
def matchOperation? (operation e : Expr) : MetaM (Option (Array Expr)) := do
  let saved ← saveState
  try
    let (args, _, _) ← forallMetaTelescope (← inferType operation)
    let candidate := (mkAppN operation args).headBeta.consumeMData
    let e := (← instantiateMVars e).consumeMData
    -- The operation boundary must already be visible in the elaborated input.
    unless candidate.getAppFn == e.getAppFn do
      saved.restore
      return none
    unless ← withTransparency .default <| isDefEq candidate e do
      saved.restore
      return none
    let args ← args.mapM instantiateMVars
    if args.any (·.hasExprMVar) then
      saved.restore
      return none
    return some args
  catch _ =>
    saved.restore
    return none

/-- Recognize either explicit or concrete selected identity syntax. -/
def Context.matchIdentity? (ctx : Context) (e : Expr) : MetaM (Option (Array Expr)) := do
  if let some args ← matchOperation? ctx.identity e then return some args
  let fn ← mkAppOptM ``CategoryData.id #[some ctx.objects, some ctx.data]
  matchOperation? fn e

/-- Recognize a computed identity at its known boundary, without unfolding the input. -/
def Context.isIdentityAt (ctx : Context) (source e : Expr) : MetaM Bool := do
  let identity ← withTransparency .default <| whnf (mkApp ctx.identity source)
  let e := (← instantiateMVars e).consumeMData
  if identity.getAppFn != e.getAppFn then return false
  withTransparency .default <| isDefEq identity e

/-- Recognize either explicit or concrete selected composition syntax. -/
def Context.matchComposition? (ctx : Context) (e : Expr) : MetaM (Option (Array Expr)) := do
  if let some args ← matchOperation? ctx.composition e then return some args
  let fn ← mkAppOptM ``CategoryData.comp #[some ctx.objects, some ctx.data]
  matchOperation? fn e

/-- Recognize either explicit or concrete selected tensor syntax. -/
def Context.matchTensor? (ctx : Context) (e : Expr) : MetaM (Option (Array Expr)) := do
  if let some args ← matchOperation? ctx.tensor e then return some args
  let fn ← mkAppOptM ``MonoidalData.tensorHom
    #[some ctx.objects, some ctx.data, some ctx.monoidal]
  matchOperation? fn e

/-- Require a recognized operand to be retained within the original syntax tree. -/
def properSubexpression (outer inner : Expr) : Bool :=
  outer != inner && (outer.find? (· == inner)).isSome

end ViCAR.Tactic.Diagram
