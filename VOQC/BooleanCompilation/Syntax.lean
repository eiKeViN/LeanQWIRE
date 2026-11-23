/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic
public import Mathlib.Tactic

/-! # Boolean oracle source syntax and eager workspace sizing

The source grammar and eager workspace recurrence match VOQC BooleanCompilation: AND reserves
two temporary result bits and reuses the maximum child workspace; XOR reuses its whole workspace.
-/

@[expose] public section
namespace VOQC.BooleanCompilation

inductive RawExpr where
  | const (value : Bool)
  | var (index : Nat)
  | and (left right : RawExpr)
  | xor (left right : RawExpr)
  deriving DecidableEq,Repr

inductive Expr (n : Nat) where
  | const (value : Bool)
  | var (index : Fin n)
  | and (left right : Expr n)
  | xor (left right : Expr n)
  deriving DecidableEq,Repr

def Expr.eval {n} : Expr n → (Fin n → Bool) → Bool
  | .const b,_ => b
  | .var q,f => f q
  | .and a b,f => a.eval f && b.eval f
  | .xor a b,f => a.eval f ^^ b.eval f

def Expr.interpret {n} (e : Expr n) (f : Nat → Bool) : Bool := e.eval (fun q => f q.val)

def RawExpr.eval : RawExpr → (Nat → Bool) → Bool
  | .const b,_ => b
  | .var q,f => f q
  | .and a b,f => a.eval f && b.eval f
  | .xor a b,f => a.eval f ^^ b.eval f

def RawExpr.WellTyped (n : Nat) : RawExpr → Prop
  | .const _ => True
  | .var q => q < n
  | .and a b | .xor a b => a.WellTyped n ∧ b.WellTyped n

def RawExpr.check (n : Nat) : RawExpr → Option (Expr n)
  | .const b => some (.const b)
  | .var q => if h : q < n then some (.var ⟨q,h⟩) else none
  | .and a b => do return .and (←a.check n) (←b.check n)
  | .xor a b => do return .xor (←a.check n) (←b.check n)

def Expr.erase {n} : Expr n → RawExpr
  | .const b => .const b
  | .var q => .var q.val
  | .and a b => .and a.erase b.erase
  | .xor a b => .xor a.erase b.erase

@[simp] theorem Expr.check_erase {n} (e : Expr n) : e.erase.check n = some e := by
  induction e with
  | const => rfl
  | var q => simp [erase,RawExpr.check,q.isLt]
  | and a b ih jh => simp [erase,RawExpr.check,ih,jh]
  | xor a b ih jh => simp [erase,RawExpr.check,ih,jh]

@[simp] theorem RawExpr.check_isSome_iff (n : Nat) (e : RawExpr) :
    (e.check n).isSome = true ↔ e.WellTyped n := by
  induction e with
  | const => simp [check,WellTyped]
  | var q => simp [check,WellTyped]
  | and a b ih jh | xor a b ih jh =>
    cases ha : a.check n <;> cases hb : b.check n <;> simp_all [check,WellTyped]

theorem RawExpr.erase_of_check {n} {e : RawExpr} {typed : Expr n}
    (h : e.check n = some typed) : typed.erase = e := by
  induction e generalizing typed with
  | const b => simp [check] at h; subst typed; rfl
  | var q =>
    simp only [check] at h
    split at h
    next => cases h; rfl
    next => cases h
  | and a b ih jh | xor a b ih jh =>
    cases ha : a.check n <;> cases hb : b.check n <;> simp [check,ha,hb] at h
    next a' b' => subst typed; simp [Expr.erase,ih ha,jh hb]

theorem Expr.interpret_erase {n} (e : Expr n) (f : Nat → Bool) :
    e.erase.eval f = e.interpret f := by
  induction e <;> simp_all [erase,RawExpr.eval,interpret,eval]

/-- Exact minimal prefix of variables needed by an unbounded Boolean expression. -/
def RawExpr.numInputs : RawExpr → Nat
  | .const _ => 0
  | .var q => q+1
  | .and a b | .xor a b => max a.numInputs b.numInputs

def RawExpr.noVars : RawExpr → Bool
  | .const _ => true
  | .var _ => false
  | .and a b | .xor a b => a.noVars && b.noVars

def RawExpr.maxVar : RawExpr → Nat → Nat
  | .const _,seed => seed
  | .var q,seed => max seed q
  | .and a b,seed | .xor a b,seed => max (a.maxVar seed) (b.maxVar seed)

@[simp] theorem RawExpr.noVars_iff_numInputs_zero (e : RawExpr) :
    e.noVars = true ↔ e.numInputs = 0 := by
  induction e <;> simp_all [noVars,numInputs]

/-- The linear recursive minimum agrees with the source's seeded maximum-variable scan. -/
theorem RawExpr.maxVar_add_one (e : RawExpr) (seed : Nat) :
    e.maxVar seed+1 = max (seed+1) e.numInputs := by
  induction e with
  | const => simp [maxVar,numInputs]
  | var q => simp only [maxVar,numInputs]; omega
  | and a b ih jh | xor a b ih jh =>
    simp only [maxVar,numInputs]
    omega

theorem RawExpr.numInputs_eq_source (e : RawExpr) :
    e.numInputs = if e.noVars then 0 else e.maxVar 0+1 := by
  split
  · next h => exact (e.noVars_iff_numInputs_zero).mp h
  · next h =>
      have hn : e.numInputs ≠ 0 := by
        intro hn
        exact h ((e.noVars_iff_numInputs_zero).mpr hn)
      have hm := e.maxVar_add_one 0
      omega

theorem RawExpr.wellTyped_iff_numInputs_le (n : Nat) (e : RawExpr) :
    e.WellTyped n ↔ e.numInputs ≤ n := by
  induction e with
  | const => simp [WellTyped,numInputs]
  | var q => simp [WellTyped,numInputs]
  | and a b ih jh | xor a b ih jh => simp [WellTyped,numInputs,ih,jh]

theorem RawExpr.numInputs_wellTyped (e : RawExpr) : e.WellTyped e.numInputs :=
  (e.wellTyped_iff_numInputs_le _).mpr (Nat.le_refl _)

theorem RawExpr.wellTyped_mono {m n} (e : RawExpr) (hmn : m ≤ n) (h : e.WellTyped m) :
    e.WellTyped n := (e.wellTyped_iff_numInputs_le n).mpr
      (((e.wellTyped_iff_numInputs_le m).mp h).trans hmn)

def Expr.ancillae {n} : Expr n → Nat
  | .const _ | .var _ => 0
  | .and a b => 2 + max a.ancillae b.ancillae
  | .xor a b => max a.ancillae b.ancillae

def RawExpr.ancillae : RawExpr → Nat
  | .const _ | .var _ => 0
  | .and a b => 2 + max a.ancillae b.ancillae
  | .xor a b => max a.ancillae b.ancillae

@[simp] theorem Expr.ancillae_erase {n} (e : Expr n) : e.erase.ancillae = e.ancillae := by
  induction e <;> simp_all [erase,RawExpr.ancillae,ancillae]

/-- Primitive reversible instructions retain explicit numerical operand indices. -/
inductive Instruction where
  | x (target : Nat)
  | cx (control target : Nat)
  | ccx (first second target : Nat)
  deriving DecidableEq,Repr

def Instruction.eval : Instruction → (Nat → Bool) → (Nat → Bool)
  | .x t,f => Function.update f t (f t ^^ true)
  | .cx c t,f => Function.update f t (f t ^^ f c)
  | .ccx a b t,f => Function.update f t (f t ^^ (f a && f b))

def run : List Instruction → (Nat → Bool) → (Nat → Bool)
  | [],f => f
  | g :: tail,f => run tail (g.eval f)

@[simp] theorem run_append (a b : List Instruction) (f : Nat → Bool) :
    run (a ++ b) f = run b (run a f) := by induction a generalizing f <;> simp_all [run]

def Instruction.WellTyped (dim : Nat) : Instruction → Prop
  | .x t => t < dim
  | .cx c t => c < dim ∧ t < dim ∧ c ≠ t
  | .ccx a b t => a < dim ∧ b < dim ∧ t < dim ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t

def InstructionsWellTyped (dim : Nat) (p : List Instruction) : Prop :=
  ∀ g ∈ p,g.WellTyped dim

/-- The source eager compute/Toffoli/uncompute circuit, with shared child workspace. -/
def compileInstructions {n} : Expr n → Nat → Nat → List Instruction
  | .const false,_,_ => []
  | .const true,i,_ => [.x i]
  | .var q,i,_ => [.cx q.val i]
  | .xor a b,i,j => compileInstructions a i j ++ compileInstructions b i j
  | .and a b,i,j => compileInstructions a j (j+2) ++ compileInstructions b (j+1) (j+2) ++
      [.ccx j (j+1) i] ++ compileInstructions b (j+1) (j+2) ++ compileInstructions a j (j+2)

/-- Instructions generated by compilation stay inside its declared eager workspace. -/
theorem compileInstructions_wellTyped {n dim} (e : Expr n) (i j : Nat)
    (hni : n ≤ i) (hij : i < j) (hj : j + e.ancillae ≤ dim) :
    InstructionsWellTyped dim (compileInstructions e i j) := by
  induction e generalizing i j with
  | const b => cases b <;> simp_all [compileInstructions,InstructionsWellTyped,Instruction.WellTyped,
      Expr.ancillae]; omega
  | var q =>
    simp only [compileInstructions,InstructionsWellTyped,List.mem_singleton,forall_eq,
      Instruction.WellTyped]
    have hq := q.isLt
    simp only [Expr.ancillae] at hj
    omega
  | xor a b ih jh =>
    simp only [compileInstructions,InstructionsWellTyped,List.mem_append,or_imp,forall_and]
    simp only [Expr.ancillae] at hj
    exact ⟨ih i j hni hij (by omega),jh i j hni hij (by omega)⟩
  | and a b ih jh =>
    simp only [compileInstructions,InstructionsWellTyped,List.mem_append,or_imp,forall_and,
      List.mem_singleton,forall_eq,Instruction.WellTyped]
    simp only [Expr.ancillae] at hj
    exact ⟨⟨⟨⟨ih j (j+2) (by omega) (by omega) (by omega),
      jh (j+1) (j+2) (by omega) (by omega) (by omega)⟩,
      by omega⟩,jh (j+1) (j+2) (by omega) (by omega) (by omega)⟩,
      ih j (j+2) (by omega) (by omega) (by omega)⟩

end VOQC.BooleanCompilation
