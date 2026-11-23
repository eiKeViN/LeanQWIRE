/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.BooleanCompilation.Native

/-! # Complete eager Boolean-oracle compilation interface

The total unbounded-source wrapper computes its exact input prefix and eager workspace size.
The checked wrapper rejects variables outside a caller-supplied prefix. All outputs are actual
indexed SQIR H/X/CNOT/rational-phase circuits, with CCX expanded to fifteen native gates.
-/

@[expose] public section
namespace VOQC.BooleanCompilation
open SQIR
set_option backward.isDefEq.respectTransparency false

def Expr.dimension {n} (e : Expr n) : Nat := n+1+e.ancillae

def Expr.instructions {n} (e : Expr n) : List Instruction := compileInstructions e n (n+1)

def Expr.compile {n} (e : Expr n) : Circuit e.dimension :=
  compileAt e n (n+1) (Nat.le_refl _) (Nat.lt_succ_self _) (by simp [dimension])

/-- Oracle semantics allows an arbitrary original target value; every other bit is unchanged. -/
theorem Expr.compile_column {n} (e : Expr n) (f : Nat → Bool) (hc : CleanFrom (n+1) f)
    (out : Register e.dimension) :
    e.compile.matrix.val out (restrict e.dimension f) =
      if out = restrict e.dimension (Function.update f n (f n ^^ e.interpret f)) then 1 else 0 :=
  compileAt_column e n (n+1) _ _ _ f hc out

/-- Default compilation has exactly its source-declared eager register width. -/
theorem Expr.compile_width {n} (e : Expr n) : e.dimension = n+1+e.ancillae := rfl

/-- All generated primitives are inside the exact computed register width. -/
theorem Expr.instructions_wellTyped {n} (e : Expr n) :
    InstructionsWellTyped e.dimension e.instructions :=
  compileInstructions_wellTyped e n (n+1) (Nat.le_refl _) (Nat.lt_succ_self _) (by simp [dimension])

def Expr.permutation {n} (e : Expr n) : Equiv.Perm (Register e.dimension) :=
  BooleanCompilation.permutation e.instructions e.instructions_wellTyped

/-- The full native matrix is a permutation on all states, including dirty-workspace inputs. -/
theorem Expr.compile_matrix {n} (e : Expr n) :
    e.compile.matrix = Matrix.unitaryPerm e.permutation :=
  toCircuit_matrix _ _

/-- Off-diagonal coherences transform by the same exact register permutation. -/
theorem Expr.compile_channel_apply {n} (e : Expr n)
    (ρ : Matrix (Register e.dimension) (Register e.dimension) ℂ)
    (a b : Register e.dimension) :
    e.compile.channel ρ a b = ρ (e.permutation.symm a) (e.permutation.symm b) :=
  toCircuit_channel_apply _ _ ρ a b

/-- Total typed source elaboration at the minimum valid input prefix. -/
def RawExpr.typed (e : RawExpr) : Expr e.numInputs :=
  (e.check e.numInputs).get ((e.check_isSome_iff _).mpr e.numInputs_wellTyped)

@[simp] theorem RawExpr.typed_erase (e : RawExpr) : e.typed.erase = e :=
  erase_of_check (Option.some_get _).symm

def RawExpr.dimension (e : RawExpr) : Nat := e.typed.dimension

theorem RawExpr.dimension_eq (e : RawExpr) : e.dimension = e.numInputs+1+e.ancillae := by
  change e.numInputs+1+e.typed.ancillae = _
  rw [←Expr.ancillae_erase,e.typed_erase]

def RawExpr.compile (e : RawExpr) : Circuit e.dimension := e.typed.compile

/-- Source-level default correctness, using the original unbounded Boolean interpretation. -/
theorem RawExpr.compile_column (e : RawExpr) (f : Nat → Bool)
    (hc : CleanFrom (e.numInputs+1) f) (out : Register e.dimension) :
    e.compile.matrix.val out (restrict e.dimension f) =
      if out = restrict e.dimension (Function.update f e.numInputs (f e.numInputs ^^ e.eval f)) then
        1 else 0 := by
  have hi : e.typed.interpret f = e.eval f := by
    rw [←Expr.interpret_erase,e.typed_erase]
  simpa only [RawExpr.compile,RawExpr.dimension,hi] using e.typed.compile_column f hc out

/-- Caller-sized raw compilation refuses ill-typed variables before producing a native circuit. -/
def RawExpr.checkCompile (n : Nat) (e : RawExpr) :
    Option (Σ typed : Expr n,Circuit typed.dimension) :=
  (e.check n).map (fun typed => ⟨typed,typed.compile⟩)

theorem RawExpr.checkCompile_isSome_iff (n : Nat) (e : RawExpr) :
    (e.checkCompile n).isSome = true ↔ e.WellTyped n := by simp [checkCompile]

/-- Encode the logical inputs and an arbitrary target, with clean scratch and spectators above it. -/
def initial {n} (input : Fin n → Bool) (target : Bool) : Nat → Bool :=
  fun k => if h : k < n then input ⟨k,h⟩ else if k=n then target else false

theorem initial_clean {n} (input : Fin n → Bool) (target : Bool) :
    CleanFrom (n+1) (initial input target) := by
  intro k hk
  have hn : ¬k < n := by omega
  have hne : k ≠ n := by omega
  simp [initial,hn,hne]

@[simp] theorem initial_target {n} (input : Fin n → Bool) (target : Bool) :
    initial input target n = target := by simp [initial]

@[simp] theorem Expr.interpret_initial {n} (e : Expr n) (input : Fin n → Bool) (target : Bool) :
    e.interpret (initial input target) = e.eval input := by
  have h : (fun q : Fin n => initial input target q.val) = input := by
    funext q
    simp [initial,q.isLt]
  exact congrArg e.eval h

/-- Fully prepared clean-workspace native-oracle contract, with a target that need not start false. -/
theorem Expr.compile_initial_column {n} (e : Expr n) (input : Fin n → Bool) (target : Bool)
    (out : Register e.dimension) :
    e.compile.matrix.val out (restrict e.dimension (initial input target)) =
      if out = restrict e.dimension
        (Function.update (initial input target) n (target ^^ e.eval input)) then 1 else 0 := by
  rw [compile_column e _ (initial_clean input target),initial_target,interpret_initial]

/-- Primitive cost is explicit: actual CCX decomposition expands to fifteen native gates. -/
def Instruction.nativeCost : Instruction → Nat
  | .x _ | .cx _ _ => 1
  | .ccx _ _ _ => 15

theorem Instruction.toCircuit_length {dim} (g : Instruction) (h : g.WellTyped dim) :
    (g.toCircuit h).length = g.nativeCost := by cases g <;> simp [toCircuit,nativeCost]

theorem toCircuit_length {dim} (p : List Instruction) (h : InstructionsWellTyped dim p) :
    (toCircuit p h).length = (p.map Instruction.nativeCost).sum := by
  induction p with
  | nil => rfl
  | cons g tail ih => simp only [toCircuit,List.length_append,Instruction.toCircuit_length,
      List.map_cons,List.sum_cons,ih]

def Expr.nativeCount {n} : Expr n → Nat
  | .const false => 0
  | .const true | .var _ => 1
  | .xor a b => a.nativeCount+b.nativeCount
  | .and a b => a.nativeCount+b.nativeCount+15+b.nativeCount+a.nativeCount

theorem compileInstructions_nativeCount {n} (e : Expr n) (i j : Nat) :
    ((compileInstructions e i j).map Instruction.nativeCost).sum = e.nativeCount := by
  induction e generalizing i j with
  | const b => cases b <;> rfl
  | var q => rfl
  | xor a b ih jh => simp [compileInstructions,Expr.nativeCount,ih,jh]
  | and a b ih jh =>
    simp [compileInstructions,Expr.nativeCount,ih,jh,Instruction.nativeCost,Nat.add_assoc]

theorem Expr.compile_length {n} (e : Expr n) : e.compile.length = e.nativeCount := by
  rw [compile,compileAt,toCircuit_length,compileInstructions_nativeCount]

end VOQC.BooleanCompilation
