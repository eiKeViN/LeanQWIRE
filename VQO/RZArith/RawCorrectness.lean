/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Raw
public import VQO.OQASM.TypeCheck

/-! # Checked elaboration and the bounded source representation

Erasure retains every operand and every instruction. Re-elaborating an erased
bounded expression succeeds exactly when its structural bounds are valid.
Mode checking remains separate.
-/

@[expose] public section
namespace VQO.RZArith.Raw
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {r : Nat} {sizes : Fin r → Nat}

def erase : OQASM.Expr sizes → Expr
  | .skip => .skip
  | .x p => .x (p.1.val, p.2.val)
  | .cu p e => .cu (p.1.val, p.2.val) (erase e)
  | .rz q p => .rz q (p.1.val, p.2.val)
  | .rrz q p => .rrz q (p.1.val, p.2.val)
  | .sr q x => .sr q x.val
  | .srr q x => .srr q x.val
  | .lshift x => .lshift x.val
  | .rshift x => .rshift x.val
  | .rev x => .rev x.val
  | .qft x b => .qft x.val b
  | .rqft x b => .rqft x.val b
  | .seq a b => .seq (erase a) (erase b)

@[simp] theorem register_val (x : Fin r) : Expr.register x.val = some x := by
  simp [Expr.register, x.isLt]

@[simp] theorem position_val (p : OQASM.Pos sizes) :
    Expr.position sizes (p.1.val, p.2.val) = some p := by
  rcases p with ⟨x, i⟩
  simp [Expr.position, i.isLt]

/-- The checked raw representation loses no well-formed bounded program. -/
theorem elaborate_erase (e : OQASM.Expr sizes) :
    Expr.elaborate sizes (erase e) = if e.WellFormed then some e else none := by
  induction e with
  | skip | x | rz | rrz => simp [erase, Expr.elaborate, OQASM.Expr.WellFormed]
  | cu p body ih =>
    simp only [erase, Expr.elaborate, position_val, ih, OQASM.Expr.WellFormed]
    split <;> rfl
  | sr q x | srr q x | lshift x | rshift x | rev x | qft x b | rqft x b =>
    simp [erase, Expr.elaborate, OQASM.Expr.WellFormed]
  | seq a b iha ihb =>
    simp only [erase, Expr.elaborate, iha, ihb, OQASM.Expr.WellFormed]
    split <;> split <;> simp_all

theorem elaborate_erase_of_wellFormed (e : OQASM.Expr sizes) (h : e.WellFormed) :
    Expr.elaborate sizes (erase e) = some e := by rw [elaborate_erase, ite_eq_left h]

/-- Every accepted raw program satisfies the bounded language's structural contract. -/
theorem elaborate_wellFormed {raw : Expr} {e : OQASM.Expr sizes}
    (h : raw.elaborate sizes = some e) : e.WellFormed := by
  induction raw generalizing e with
  | skip => cases h; trivial
  | x p | rz q p | rrz q p =>
    cases hp : Expr.position sizes p with
    | none => simp [Expr.elaborate, hp] at h
    | some p =>
      simp [Expr.elaborate, hp] at h
      subst e
      trivial
  | cu p body ih =>
    cases hp : Expr.position sizes p with
    | none => simp [Expr.elaborate, hp] at h
    | some p =>
      cases hb : body.elaborate sizes with
      | none => simp [Expr.elaborate, hp, hb] at h
      | some body =>
        simp [Expr.elaborate, hp, hb] at h
        subst e
        exact ih (e := body) hb
  | sr q x | srr q x | lshift x | rshift x | rev x | qft x b | rqft x b =>
    cases hx : (Expr.register x : Option (Fin r)) with
    | none => simp [Expr.elaborate, hx] at h
    | some x =>
      simp only [Expr.elaborate, hx] at h
      dsimp only [Bind.bind, Option.bind] at h
      split at h
      · cases h; assumption
      · cases h
  | seq a b iha ihb =>
    cases ha : a.elaborate sizes with
    | none => simp [Expr.elaborate, ha] at h
    | some a =>
      cases hb : b.elaborate sizes with
      | none => simp [Expr.elaborate, ha, hb] at h
      | some b =>
        simp [Expr.elaborate, ha, hb] at h
        subst e
        exact ⟨iha ha, ihb hb⟩

@[simp] theorem erase_inverse (e : OQASM.Expr sizes) :
    erase e.inverse = (erase e).inverse := by
  induction e <;> simp [erase, OQASM.Expr.inverse, Expr.inverse, *]

end VQO.RZArith.Raw
