/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# Typed diagram display protocol

The protocol is presentation data. It carries actual endpoint labels and explicit
wire routing; no display field asserts that an equation has been proved.
-/

public meta section

namespace ViCAR.Display

open Lean

/-- A displayed wire, or a labelled bundle when its width is symbolic or large. -/
structure Port where
  label : String
  bundle : Bool := false
  deriving ToJson, FromJson, Inhabited

/-- A compositional diagram with actual input/output ports and optional routing.

A permutation lists the input index connected to each output index. It already
includes the orientation of an inverse arrow; clients must not invert it again.
-/
inductive View where
  | node (kind label : String) (source target : Array Port) (children : Array View)
      (atomKind : String := "") (inverse : Bool := false)
      (permutation : Array Nat := #[]) (sourceObject targetObject : String := "")
      (collapsed : Bool := false)
  deriving Inhabited

def View.kind : View → String | .node kind .. => kind
def View.label : View → String | .node _ label .. => label
def View.source : View → Array Port | .node _ _ source .. => source
def View.target : View → Array Port | .node _ _ _ target .. => target
def View.children : View → Array View | .node _ _ _ _ children .. => children
def View.atomKind : View → String | .node _ _ _ _ _ atomKind .. => atomKind
def View.inverse : View → Bool | .node _ _ _ _ _ _ inverse .. => inverse
def View.permutation : View → Array Nat | .node _ _ _ _ _ _ _ permutation .. => permutation
def View.collapsed : View → Bool | .node _ _ _ _ _ _ _ _ _ _ collapsed => collapsed

/-- Serialize without a constructor tag so clients receive the documented flat schema. -/
partial def View.toJson : View → Json
  | .node kind label source target children atomKind inverse permutation
      sourceObject targetObject collapsed =>
    Json.mkObj [("kind", Lean.toJson kind), ("label", Lean.toJson label),
      ("source", Lean.toJson source),
      ("target", Lean.toJson target), ("children", Json.arr (children.map View.toJson)),
      ("atomKind", Lean.toJson atomKind), ("inverse", Lean.toJson inverse),
      ("permutation", Lean.toJson permutation), ("sourceObject", Lean.toJson sourceObject),
      ("targetObject", Lean.toJson targetObject), ("collapsed", Lean.toJson collapsed)]

instance : ToJson View := ⟨View.toJson⟩

/-- Current goal presentation, with a structured diagnostic when it is unsupported. -/
structure Scene where
  status : String := "unsupported"
  relationLabel : String := ""
  lhs : Option View := none
  rhs : Option View := none
  selected : Option View := none
  message : String := ""
  deriving ToJson

end ViCAR.Display
