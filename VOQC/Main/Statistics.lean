/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RzQGateSet

/-! # Full-basis source statistics and checked width retargeting

All twenty-one constructors are counted syntactically, independently of real parameter equality.
The Clifford phase counter uses the exact rational angle modulo two, as in the source.
-/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option maxHeartbeats 2000000

inductive GateKind where
  | id | x | y | z | h | s | t | sdg | tdg | rx | ry | rz | rzq | u1 | u2 | u3 | cx | cz | swap | ccx | ccz
  deriving DecidableEq,Repr

def gateKind {k : Nat} : Full.Gate k → GateKind
  | .id => .id
  | .x => .x
  | .y => .y
  | .z => .z
  | .h => .h
  | .s => .s
  | .t => .t
  | .sdg => .sdg
  | .tdg => .tdg
  | .rx _ => .rx
  | .ry _ => .ry
  | .rz _ => .rz
  | .rzq _ => .rzq
  | .u1 _ => .u1
  | .u2 _ _ => .u2
  | .u3 _ _ _ => .u3
  | .cx => .cx
  | .cz => .cz
  | .swap => .swap
  | .ccx => .ccx
  | .ccz => .ccz

def appKind {n : Nat} : Full.App n → GateKind
  | .app g _ => gateKind g

def appArity {n : Nat} : Full.App n → Nat
  | .app (arity := k) _ _ => k

def countKind {n : Nat} (kind : GateKind) (c : Full.Circuit n) : Nat :=
  c.countP (fun a => appKind a == kind)

def count_I {n : Nat} (c : Full.Circuit n) : Nat := countKind .id c
def count_X {n : Nat} (c : Full.Circuit n) : Nat := countKind .x c
def count_Y {n : Nat} (c : Full.Circuit n) : Nat := countKind .y c
def count_Z {n : Nat} (c : Full.Circuit n) : Nat := countKind .z c
def count_H {n : Nat} (c : Full.Circuit n) : Nat := countKind .h c
def count_S {n : Nat} (c : Full.Circuit n) : Nat := countKind .s c
def count_T {n : Nat} (c : Full.Circuit n) : Nat := countKind .t c
def count_Sdg {n : Nat} (c : Full.Circuit n) : Nat := countKind .sdg c
def count_Tdg {n : Nat} (c : Full.Circuit n) : Nat := countKind .tdg c
def count_Rx {n : Nat} (c : Full.Circuit n) : Nat := countKind .rx c
def count_Ry {n : Nat} (c : Full.Circuit n) : Nat := countKind .ry c
def count_Rz {n : Nat} (c : Full.Circuit n) : Nat := countKind .rz c
def count_Rzq {n : Nat} (c : Full.Circuit n) : Nat := countKind .rzq c
def count_U1 {n : Nat} (c : Full.Circuit n) : Nat := countKind .u1 c
def count_U2 {n : Nat} (c : Full.Circuit n) : Nat := countKind .u2 c
def count_U3 {n : Nat} (c : Full.Circuit n) : Nat := countKind .u3 c
def count_CX {n : Nat} (c : Full.Circuit n) : Nat := countKind .cx c
def count_CZ {n : Nat} (c : Full.Circuit n) : Nat := countKind .cz c
def count_SWAP {n : Nat} (c : Full.Circuit n) : Nat := countKind .swap c
def count_CCX {n : Nat} (c : Full.Circuit n) : Nat := countKind .ccx c
def count_CCZ {n : Nat} (c : Full.Circuit n) : Nat := countKind .ccz c

def count_1q {n : Nat} (c : Full.Circuit n) : Nat := c.countP (fun a => appArity a == 1)
def count_2q {n : Nat} (c : Full.Circuit n) : Nat := c.countP (fun a => appArity a == 2)
def count_3q {n : Nat} (c : Full.Circuit n) : Nat := c.countP (fun a => appArity a == 3)
def count_total {n : Nat} (c : Full.Circuit n) : Nat := c.length

theorem countP_cons_add {α : Type} (p : α → Bool) (a : α) (tail : List α) :
    (a :: tail).countP p = tail.countP p + (if p a then 1 else 0) := by
  cases h : p a <;> simp [h]

theorem count_1q_correct {n : Nat} (c : Full.Circuit n) :
    count_1q c = count_I c + count_X c + count_Y c + count_Z c + count_H c + count_S c + count_T c + count_Sdg c + count_Tdg c + count_Rx c + count_Ry c + count_Rz c + count_Rzq c + count_U1 c + count_U2 c + count_U3 c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    have ha : (if appArity a == 1 then 1 else 0) = (if appKind a == .id then 1 else 0) + (if appKind a == .x then 1 else 0) + (if appKind a == .y then 1 else 0) + (if appKind a == .z then 1 else 0) + (if appKind a == .h then 1 else 0) + (if appKind a == .s then 1 else 0) + (if appKind a == .t then 1 else 0) + (if appKind a == .sdg then 1 else 0) + (if appKind a == .tdg then 1 else 0) + (if appKind a == .rx then 1 else 0) + (if appKind a == .ry then 1 else 0) + (if appKind a == .rz then 1 else 0) + (if appKind a == .rzq then 1 else 0) + (if appKind a == .u1 then 1 else 0) + (if appKind a == .u2 then 1 else 0) + (if appKind a == .u3 then 1 else 0) := by
      cases a with | app g qs => cases g <;> rfl
    simp only [count_1q,count_I,count_X,count_Y,count_Z,count_H,count_S,count_T,count_Sdg,count_Tdg,count_Rx,count_Ry,count_Rz,count_Rzq,count_U1,count_U2,count_U3,countKind] at *
    simp only [countP_cons_add]
    omega

theorem count_2q_correct {n : Nat} (c : Full.Circuit n) :
    count_2q c = count_CX c + count_CZ c + count_SWAP c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    have ha : (if appArity a == 2 then 1 else 0) = (if appKind a == .cx then 1 else 0) + (if appKind a == .cz then 1 else 0) + (if appKind a == .swap then 1 else 0) := by
      cases a with | app g qs => cases g <;> rfl
    simp only [count_2q,count_CX,count_CZ,count_SWAP,countKind] at *
    simp only [countP_cons_add]
    omega

theorem count_3q_correct {n : Nat} (c : Full.Circuit n) :
    count_3q c = count_CCX c + count_CCZ c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    have ha : (if appArity a == 3 then 1 else 0) = (if appKind a == .ccx then 1 else 0) + (if appKind a == .ccz then 1 else 0) := by
      cases a with | app g qs => cases g <;> rfl
    simp only [count_3q,count_CCX,count_CCZ,countKind] at *
    simp only [countP_cons_add]
    omega

theorem count_total_correct {n : Nat} (c : Full.Circuit n) :
    count_total c = count_1q c + count_2q c + count_3q c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    have ha : (1 : Nat) = (if appArity a == 1 then 1 else 0) +
        (if appArity a == 2 then 1 else 0) + (if appArity a == 3 then 1 else 0) := by
      cases a with | app g qs => cases g <;> rfl
    simp only [count_total,count_1q,count_2q,count_3q] at *
    simp only [List.length_cons,countP_cons_add]
    omega

def rzqClifford (angle : ℚ) : Bool :=
  let a := Qubit.normalizePhase angle
  decide (a = 0 ∨ a = 1/2 ∨ a = 3/2 ∨ a = 1)

theorem rzqClifford_iff (angle : ℚ) : rzqClifford angle = true ↔
    Qubit.normalizePhase angle = 0 ∨ Qubit.normalizePhase angle = 1/2 ∨
    Qubit.normalizePhase angle = 3/2 ∨ Qubit.normalizePhase angle = 1 := by
  simp only [rzqClifford,decide_eq_true_eq]

def appRzqClifford {n : Nat} : Full.App n → Bool
  | .app (.rzq a) _ => rzqClifford a
  | _ => false

def count_rzq_clifford {n : Nat} (c : Full.Circuit n) : Nat := c.countP appRzqClifford

/-- Width changes recheck the complete external operand lists; failed bounds are explicit. -/
def cast {n : Nat} (c : Full.Circuit n) (m : Nat) : Option (Full.Circuit m) :=
  checkList m (eraseList c)

@[simp] theorem cast_same {n : Nat} (c : Full.Circuit n) : cast c n = some c := by simp [cast]

def checkWellTyped (n : Nat) (c : List (RawApplication Full.Gate)) : Bool :=
  (checkList n c).isSome

theorem checkWellTyped_correct (n : Nat) (c : List (RawApplication Full.Gate)) :
    checkWellTyped n c = true ↔ ∀ a ∈ c,a.WellTyped n := checkList_isSome n c

theorem cast_isSome {n : Nat} (c : Full.Circuit n) (m : Nat) :
    (cast c m).isSome = true ↔ ∀ a ∈ eraseList c,a.WellTyped m := checkList_isSome m _

end VOQC.Main
