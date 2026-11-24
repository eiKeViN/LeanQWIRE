/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.State
public import Mathlib.Data.Finset.Union

/-! # OQASM source syntax and structural contracts

Source correspondence: `OQASM.v`. Bounded coordinates replace source bounds on
individual operands. Register prefixes and phase precision retain explicit
well-formedness propositions. The empty skip does not require a dummy wire.
-/

@[expose] public section
namespace VQO.OQASM

inductive Expr {r : Nat} (sizes : Fin r → Nat) where
  | skip
  | x (p : Pos sizes)
  | cu (p : Pos sizes) (body : Expr sizes)
  | rz (q : Nat) (p : Pos sizes)
  | rrz (q : Nat) (p : Pos sizes)
  | sr (q : Nat) (x : Fin r)
  | srr (q : Nat) (x : Fin r)
  | lshift (x : Fin r)
  | rshift (x : Fin r)
  | rev (x : Fin r)
  | qft (x : Fin r) (b : Nat)
  | rqft (x : Fin r) (b : Nat)
  | seq (first second : Expr sizes)
  deriving DecidableEq, Repr

namespace Expr

def register {r : Nat} {sizes : Fin r → Nat} (x : Fin r) : Finset (Pos sizes) :=
  Finset.univ.filter fun p => p.1 = x

/-- All coordinates read or written, including coherent controls. -/
def support {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Finset (Pos sizes)
  | .skip => ∅
  | .x p | .rz _ p | .rrz _ p => {p}
  | .cu p e => insert p e.support
  | .sr q reg | .srr q reg => (register reg).filter fun p => p.2.val ≤ q
  | .lshift reg | .rshift reg | .rev reg | .qft reg _ | .rqft reg _ => register reg
  | .seq a b => a.support ∪ b.support

def inverse {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Expr sizes
  | .skip => .skip
  | .x p => .x p
  | .cu p e => .cu p e.inverse
  | .rz q p => .rrz q p
  | .rrz q p => .rz q p
  | .sr q reg => .srr q reg
  | .srr q reg => .sr q reg
  | .lshift reg => .rshift reg
  | .rshift reg => .lshift reg
  | .rev reg => .rev reg
  | .qft reg b => .rqft reg b
  | .rqft reg b => .qft reg b
  | .seq a b => .seq b.inverse a.inverse

@[simp] theorem inverse_inverse {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.inverse = e := by induction e <;> simp [inverse, *]

@[simp] theorem support_inverse {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.support = e.support := by
  induction e <;> simp [inverse, support, *, Finset.union_comm]

/-- Prefix bounds and positive widths for source register permutations/QFT. -/
def WellFormed {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Prop
  | .skip | .x _ | .rz _ _ | .rrz _ _ => True
  | .cu _ e => e.WellFormed
  | .sr q reg | .srr q reg => q < sizes reg
  | .lshift reg | .rshift reg | .rev reg => 0 < sizes reg
  | .qft reg b | .rqft reg b => b ≤ sizes reg ∧ 0 < sizes reg
  | .seq a b => a.WellFormed ∧ b.WellFormed

/-- The conservative finite-precision bound used by the Coq compiler theorem. -/
def Precise {r : Nat} {sizes : Fin r → Nat} (k : Nat) : Expr sizes → Prop
  | .skip | .x _ | .lshift _ | .rshift _ | .rev _ => True
  | .cu _ e => e.Precise k
  | .rz q _ | .rrz q _ => q < k
  | .sr q _ | .srr q _ => q + 1 < k
  | .qft _ b | .rqft _ b => b < k
  | .seq a b => a.Precise k ∧ b.Precise k

@[simp] theorem wellFormed_inverse {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.WellFormed ↔ e.WellFormed := by
  induction e <;> simp [inverse, WellFormed, *, and_comm]

@[simp] theorem precise_inverse {k r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) :
    e.inverse.Precise k ↔ e.Precise k := by
  induction e <;> simp [inverse, Precise, *, and_comm]

end Expr
end VQO.OQASM
