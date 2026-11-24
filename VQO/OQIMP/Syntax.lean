/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Basic

/-! # Literal OQIMP language

Source: `OQIMP.v` at VQO `e57d3fc`. Literals are unbounded bit functions;
precision is supplied explicitly by evaluation and compilation. Globals and
locals, classical and quantum modes, and all twelve source operations remain
distinct. The outer `Option` used by evaluators is separate from `Value.error`.
-/

@[expose] public section
namespace VQO.OQIMP

abbrev Bits := Nat → Bool

inductive Flag where
  | qfta | classic
  deriving DecidableEq, BEq, Repr

inductive QVar where
  | g (name : Nat)
  | l (name : Nat)
  deriving DecidableEq, BEq, Repr

inductive BType where
  | nat | fixedP | bl
  deriving DecidableEq, BEq, Repr

inductive AType where
  | c | q
  deriving DecidableEq, BEq, Repr

inductive Ty where
  | array (mode : AType) (base : BType) (length : Nat)
  | nor (mode : AType) (base : BType)
  deriving DecidableEq, BEq, Repr

inductive QOp where
  | nadd | nsub | nmul | fadd | fsub | fmul | qxor
  | ndiv | nmod | nfac | fdiv | fndiv
  deriving DecidableEq, BEq, Repr

inductive Factor where
  | var (name : QVar)
  | num (base : BType) (bits : Bits)

inductive CFac where
  | index (name : QVar) (index : Factor)
  | nor (value : Factor)

inductive CExp where
  | lt (left right : CFac)
  | eq (left right : CFac)
  | isEven (value : CFac)

inductive QExp where
  | inv (target : CFac)
  | call (target : CFac) (function : Nat) (args : List CFac)
  | ite (condition : CExp) (yes no : QExp)
  | «for» (loopVar : Nat) (bound : CFac) (body : QExp)
  | seq (first second : QExp)
  | skip
  | init (target value : CFac)
  | rotate (target : CFac)
  | unary (target : CFac) (op : QOp) (argument : CFac)
  | binary (target : CFac) (op : QOp) (left right : CFac)

/-- Source functions return one factor after automatically reversing their locals. -/
structure Function where
  name : Nat
  args : List (AType × BType × Nat)
  locals : List (Ty × Nat)
  body : QExp
  result : CFac

structure Prog where
  size : Nat
  globals : List (Ty × Nat)
  functions : List Function
  main : Nat
  result : Nat

/-- A language error is a successful semantic result, distinct from failed lookup. -/
inductive Value (α : Type) where
  | value (result : α)
  | error
  deriving Inhabited

end VQO.OQIMP
