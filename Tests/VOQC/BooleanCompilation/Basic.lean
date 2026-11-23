/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.BooleanCompilation.Basic

/-! # Boolean compiler checks

These checks exercise source syntax, minimum input sizing, eager shared workspace, raw rejection,
actual emitted native gate counts, concrete reversible execution, and the general exact quantum
contract. All finite checks run in the kernel.
-/

@[expose] public section
namespace VOQCTests.BooleanCompilation
open VOQC.BooleanCompilation SQIR
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def xor2 : Expr 2 := .xor (.var 0) (.var 1)
def innerLeft : Expr 4 := .and (.var 0) (.var 1)
def innerRight : Expr 4 := .and (.var 2) (.var 3)
def shared : Expr 4 := .and innerLeft innerRight

def carry : RawExpr := .xor (.and (.var 3) (.xor (.var 2) (.var 1)))
  (.and (.var 2) (.var 1))
def sum : RawExpr := .xor (.var 2) (.xor (.var 1) (.var 0))

/-- The eager AND recurrence reuses its children's scratch: four, rather than six, ancillas. -/
theorem shared_workspace : shared.ancillae = 4 ∧ shared.dimension = 9 := by decide +kernel

theorem min_inputs : carry.numInputs = 4 ∧ sum.numInputs = 3 ∧
    (RawExpr.xor (.const true) (.const false)).numInputs = 0 ∧
    (RawExpr.var 7).numInputs = 8 := by decide +kernel

theorem source_max_scan : carry.numInputs =
    (if carry.noVars then 0 else carry.maxVar 0+1) := carry.numInputs_eq_source

/-- A variable exactly at the caller's input bound is rejected, even when it cancels logically. -/
theorem rejects_bad_raw : (RawExpr.var 2).check 2 = none ∧
    (RawExpr.xor (.var 2) (.var 2)).check 2 = none ∧
    (RawExpr.var 7).checkCompile 7 = none := by decide +kernel

theorem accepts_bounded_raw : ((RawExpr.var 7).checkCompile 8).isSome = true := by decide +kernel

theorem default_raw_size : carry.dimension = 7 ∧ sum.dimension = 4 := by decide +kernel

theorem actual_native_sizes : xor2.compile.length = 2 ∧
    shared.compile.length = 91 ∧ carry.compile.length = 40 ∧ sum.compile.length = 3 ∧
    (Expr.const true : Expr 0).compile.length = 1 ∧
    (Expr.const false : Expr 0).compile.length = 0 := by decide +kernel

/-- Operand checks cover the complete generated word, including every eager uncomputation. -/
theorem shared_all_operands_valid : InstructionsWellTyped shared.dimension shared.instructions :=
  shared.instructions_wellTyped

theorem xor_literal : xor2.instructions = [.cx 0 2,.cx 1 2] := by decide +kernel

theorem shared_primitive_cost : shared.instructions.length = 21 := by decide +kernel

def oneFalse : Fin 4 → Bool := ![true,true,true,false]
def allTrue : Fin 4 → Bool := fun _ => true

def snapshot (dim : Nat) (f : Nat → Bool) : List Bool := (List.range dim).map f

/-- False AND output leaves a true target true and resets every shared workspace bit. -/
theorem concrete_false_branch :
    snapshot 9 (run shared.instructions (initial oneFalse true)) =
      [true,true,true,false,true,false,false,false,false] := by decide +kernel

/-- True AND output flips a true target to false; input and scratch values are preserved. -/
theorem concrete_true_branch :
    snapshot 9 (run shared.instructions (initial allTrue true)) =
      [true,true,true,true,false,false,false,false,false] := by decide +kernel

/-- The generic compiler permits spectator bits between the target and clean scratch. -/
theorem spectator_gap (f : Nat → Bool) (hc : CleanFrom 7 f) :
    run (compileInstructions xor2 4 7) f = Function.update f 4 (f 4 ^^ xor2.interpret f) :=
  compileInstructions_correct xor2 f 4 7 (by decide) (by decide) hc

/-- Every other bit, including all reused scratch and spectators, is restored. -/
theorem arbitrary_cleanup {n} (e : Expr n) (input : Fin n → Bool) (target : Bool)
    (k : Nat) (hk : k ≠ n) :
    run e.instructions (initial input target) k = initial input target k :=
  compileInstructions_other e _ n (n+1) k (Nat.le_refl _) (Nat.lt_succ_self _)
    (initial_clean input target) hk

/-- Universal exact native-matrix test, not an evaluation-only Boolean simulation. -/
theorem native_matrix_contract {n} (e : Expr n) (input : Fin n → Bool) (target : Bool)
    (out : Register e.dimension) :
    e.compile.matrix.val out (restrict e.dimension (initial input target)) =
      if out = restrict e.dimension
        (Function.update (initial input target) n (target ^^ e.eval input)) then 1 else 0 :=
  e.compile_initial_column input target out

theorem coherent_channel_contract {n} (e : Expr n)
    (ρ : Matrix (Register e.dimension) (Register e.dimension) ℂ) (a b : Register e.dimension) :
    e.compile.channel ρ a b = ρ (e.permutation.symm a) (e.permutation.symm b) :=
  e.compile_channel_apply ρ a b

/-- Total unbounded sources are automatically allocated at their proven minimum input size. -/
theorem raw_quantum_contract (f : Nat → Bool) (hc : CleanFrom (carry.numInputs+1) f)
    (out : Register carry.dimension) :
    carry.compile.matrix.val out (restrict carry.dimension f) =
      if out = restrict carry.dimension
        (Function.update f carry.numInputs (f carry.numInputs ^^ carry.eval f)) then 1 else 0 :=
  carry.compile_column f hc out

end VOQCTests.BooleanCompilation
