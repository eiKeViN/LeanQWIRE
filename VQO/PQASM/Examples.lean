/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Syntax
public import VQO.RZArith.Raw

/-! # Literal PQASM constructions

The three definitions retain `PQASM.v`'s recursion, gate order and cutoff
conditions. Natural operands are bounds-checked by `Raw.Expr.elaborate`.
As in the OQASM adapter, source dummy-wire `SKIP` operands become empty skips;
no nontrivial operand is clamped, omitted or reordered. Source typing and
physical symbolic readiness are separate checks.
-/

@[expose] public section
namespace VQO.PQASM.Raw

abbrev Position := RZArith.Raw.Position

inductive Expr where
  | oqasm (body : RZArith.Raw.Expr)
  | h (p : Position)
  | seq (first second : Expr)
  deriving DecidableEq, Repr

namespace Expr

def inverse : Expr → Expr
  | .oqasm body => .oqasm body.inverse
  | .h p => .h p
  | .seq first second => .seq second.inverse first.inverse

@[simp] theorem inverse_inverse (e : Expr) : e.inverse.inverse = e := by
  induction e <;> simp [inverse, *]

/-- Bounds-only translation; source typing is deliberately a separate check. -/
def elaborate {r : Nat} (sizes : Fin r → Nat) : Expr → Option (PQASM.Expr sizes)
  | .oqasm body => return .oqasm (← body.elaborate sizes)
  | .h p => return .h (← RZArith.Raw.Expr.position sizes p)
  | .seq first second => return .seq (← first.elaborate sizes) (← second.elaborate sizes)

end Expr

/-- Source left-associated sequential composition. -/
def sequence : List Expr → Expr
  | [] => .oqasm .skip
  | e :: es => es.foldl .seq e

/-- Literal `many_CR`: cutoff compares `b` to the control distance. -/
def many_CR (x b : Nat) : Nat → Nat → RZArith.Raw.Expr
  | 0, _ => .skip
  | 1, _ => .skip
  | n + 2, i =>
    if b ≤ n + 1 then
      .seq (many_CR x b (n + 1) i) (.cu (x, n + 1 + i) (.rz (n + 2) (x, i)))
    else .skip

/-- Literal approximate QFT. In particular a positive cutoff also skips the
first Hadamards; it is not silently replaced by a complete prefix transform. -/
def appx_QFT (x b : Nat) : Nat → Nat → Expr
  | 0, _ => .oqasm .skip
  | n + 1, size =>
    if b ≤ n then
      .seq (.seq (appx_QFT x b n size) (.h (x, n)))
        (.oqasm (many_CR x b (size - n) n))
    else .oqasm .skip

/-- Literal descending-index half K-graph: H and RZ on the highest index first. -/
def half_k_graph (x r : Nat) : Nat → Expr
  | 0 => .oqasm .skip
  | n + 1 => .seq (.seq (.h (x, n)) (.oqasm (.rz r (x, n)))) (half_k_graph x r n)

end VQO.PQASM.Raw
