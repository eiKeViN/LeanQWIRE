/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Boolean
public import LeanQWIRE.Oracle.Network

/-! # Recursive compute–uncompute Boolean oracle compiler

Conjunction computes both operands into separate clean ancillas, applies Toffoli to the result
target, and uncomputes both operands. XOR shares the result target, while retaining disjoint
child workspaces. Every leaf is a NOT, CNOT or Toffoli permutation embedded in an unchanged
context. Compilation is executable and does not enumerate a truth table.
-/

@[expose] public section

namespace LeanQWIRE.Oracle

/-- Scratch space required by the recursive compiler. -/
@[reducible] def BoolExpr.work {n : ℕ} : BoolExpr n → Wire
  | .const _ | .var _ => .unit
  | .not e => e.work
  | .xor e f => .tensor e.work f.work
  | .and e f => .tensor (.tensor .qubit e.work) (.tensor .qubit f.work)

theorem BoolExpr.work_isQuantum {n : ℕ} (e : BoolExpr n) : e.work.IsQuantum := by
  induction e with
  | const _ | var _ => trivial
  | not e ih => exact ih
  | xor e f ih jh => exact ⟨ih, jh⟩
  | and e f ih jh => exact ⟨⟨trivial, ih⟩, ⟨trivial, jh⟩⟩

/-- All compiler scratch wires begin and end in this basis state. -/
def BoolExpr.clean {n : ℕ} : (e : BoolExpr n) → e.work.Basis
  | .const _ | .var _ => ()
  | .not e => e.clean
  | .xor e f => (e.clean, f.clean)
  | .and e f => ((false, e.clean), (false, f.clean))

abbrev BoolExpr.State {n : ℕ} (e : BoolExpr n) := (Assignment n × Bool) × e.work.Basis

/-- Toggle the target while retaining both the input assignment and the workspace. -/
def targetXor {A S : Type} (f : A × S → Bool) : Equiv.Perm ((A × Bool) × S) where
  toFun s := ((s.1.1, s.1.2 ^^ f (s.1.1, s.2)), s.2)
  invFun s := ((s.1.1, s.1.2 ^^ f (s.1.1, s.2)), s.2)
  left_inv s := by rcases s with ⟨⟨x, t⟩, w⟩; simp
  right_inv s := by rcases s with ⟨⟨x, t⟩, w⟩; simp

@[simp] theorem targetXor_apply {A S : Type} (f : A × S → Bool) (x : A) (t : Bool) (s : S) :
    targetXor f ((x, t), s) = ((x, t ^^ f (x, s)), s) := rfl

def xorLeft {n : ℕ} (e f : BoolExpr n) :
    (BoolExpr.xor e f).State ≃ e.State × f.work.Basis where
  toFun s := ((s.1, s.2.1), s.2.2)
  invFun s := (s.1.1, (s.1.2, s.2))
  left_inv _ := rfl
  right_inv _ := rfl

def xorRight {n : ℕ} (e f : BoolExpr n) :
    (BoolExpr.xor e f).State ≃ f.State × e.work.Basis where
  toFun s := ((s.1, s.2.2), s.2.1)
  invFun s := (s.1.1, (s.2, s.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def andLeft {n : ℕ} (e f : BoolExpr n) :
    (BoolExpr.and e f).State ≃ e.State × (Bool × (Bool × f.work.Basis)) where
  toFun s := (((s.1.1, s.2.1.1), s.2.1.2), (s.1.2, s.2.2))
  invFun s := ((s.1.1.1, s.2.1), ((s.1.1.2, s.1.2), s.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def andRight {n : ℕ} (e f : BoolExpr n) :
    (BoolExpr.and e f).State ≃ f.State × (Bool × (Bool × e.work.Basis)) where
  toFun s := (((s.1.1, s.2.2.1), s.2.2.2), (s.1.2, s.2.1))
  invFun s := ((s.1.1.1, s.2.1), (s.2.2, (s.1.1.2, s.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem run_xorLeft {n : ℕ} (e f : BoolExpr n) (p : Network e.State)
    (x : Assignment n) (t : Bool) (a : e.work.Basis) (b : f.work.Basis) :
    Network.run (Network.lift (xorLeft e f) p) ((x, t), (a, b)) =
      ((Network.run p ((x, t), a)).1, ((Network.run p ((x, t), a)).2, b)) := by
  rw [Network.run_lift]
  rfl

theorem run_xorRight {n : ℕ} (e f : BoolExpr n) (p : Network f.State)
    (x : Assignment n) (t : Bool) (a : e.work.Basis) (b : f.work.Basis) :
    Network.run (Network.lift (xorRight e f) p) ((x, t), (a, b)) =
      ((Network.run p ((x, t), b)).1, (a, (Network.run p ((x, t), b)).2)) := by
  rw [Network.run_lift]
  rfl

theorem run_andLeft {n : ℕ} (e f : BoolExpr n) (p : Network e.State)
    (x : Assignment n) (t u v : Bool) (a : e.work.Basis) (b : f.work.Basis) :
    Network.run (Network.lift (andLeft e f) p) ((x, t), ((u, a), (v, b))) =
      (((Network.run p ((x, u), a)).1.1, t),
        (((Network.run p ((x, u), a)).1.2, (Network.run p ((x, u), a)).2), (v, b))) := by
  rw [Network.run_lift]
  rfl

theorem run_andRight {n : ℕ} (e f : BoolExpr n) (p : Network f.State)
    (x : Assignment n) (t u v : Bool) (a : e.work.Basis) (b : f.work.Basis) :
    Network.run (Network.lift (andRight e f) p) ((x, t), ((u, a), (v, b))) =
      (((Network.run p ((x, v), b)).1.1, t),
        ((u, a), ((Network.run p ((x, v), b)).1.2, (Network.run p ((x, v), b)).2))) := by
  rw [Network.run_lift]
  rfl

/-- An executable source-recursive reversible network, retaining explicit uncomputation. -/
def BoolExpr.compile {n : ℕ} : (e : BoolExpr n) → Network e.State
  | .const false => []
  | .const true => [targetXor (fun _ => true)]
  | .var i => [targetXor (fun s => s.1 i)]
  | .not e => e.compile ++ [targetXor (fun _ => true)]
  | .xor e f => Network.lift (xorLeft e f) e.compile ++
      Network.lift (xorRight e f) f.compile
  | .and e f =>
      Network.lift (andLeft e f) e.compile ++
      Network.lift (andRight e f) f.compile ++
      [targetXor (fun s => s.2.1.1 && s.2.2.1)] ++
      Network.lift (andRight e f) (Network.inverse f.compile) ++
      Network.lift (andLeft e f) (Network.inverse e.compile)

theorem inverse_target {A S : Type} (p : Network ((A × Bool) × S))
    (x : A) (s : S) (b : Bool)
    (h : ∀ t, Network.run p ((x, t), s) = ((x, t ^^ b), s)) (t : Bool) :
    Network.run (Network.inverse p) ((x, t), s) = ((x, t ^^ b), s) := by
  apply Network.run_inverse_eq p
  simpa using h (t ^^ b)

/-- Correct target update, unchanged source, and complete restoration of every scratch bit. -/
theorem BoolExpr.compile_correct {n : ℕ} (e : BoolExpr n) (x : Assignment n) (t : Bool) :
    Network.run e.compile ((x, t), e.clean) = ((x, t ^^ e.eval x), e.clean) := by
  induction e generalizing t with
  | const b => cases b <;> simp [compile, clean, eval, Network.run, targetXor]
  | var i => simp [compile, clean, eval, Network.run, targetXor]
  | not e ih =>
    change Network.run (e.compile ++ [targetXor (fun _ => true)]) ((x, t), e.clean) =
      ((x, t ^^ !(e.eval x)), e.clean)
    rw [Network.run_append, ih]
    simp [Network.run, targetXor]
  | xor e f ih jh =>
    change Network.run (Network.lift (xorLeft e f) e.compile ++
      Network.lift (xorRight e f) f.compile) ((x, t), (e.clean, f.clean)) = _
    rw [Network.run_append, run_xorLeft, ih]
    dsimp only
    rw [run_xorRight, jh]
    simp only [BoolExpr.eval, BoolExpr.clean, Bool.xor_assoc]
  | and e f ih jh =>
    have ie := inverse_target e.compile x e.clean (e.eval x) ih
    have jf := inverse_target f.compile x f.clean (f.eval x) jh
    change Network.run (Network.lift (andLeft e f) e.compile ++
      Network.lift (andRight e f) f.compile ++
      [targetXor (fun s => s.2.1.1 && s.2.2.1)] ++
      Network.lift (andRight e f) (Network.inverse f.compile) ++
      Network.lift (andLeft e f) (Network.inverse e.compile))
        ((x, t), ((false, e.clean), (false, f.clean))) = _
    simp only [Network.run_append]
    rw [run_andLeft e f e.compile, ih]
    dsimp only
    rw [run_andRight e f f.compile, jh]
    dsimp only
    simp only [Bool.false_xor, Network.run_cons, targetXor_apply, Network.run_nil]
    rw [run_andRight e f (Network.inverse f.compile), jf]
    dsimp only
    rw [run_andLeft e f (Network.inverse e.compile), ie]
    simp only [Bool.xor_self, BoolExpr.eval, BoolExpr.clean]

/-- The inverse compiler also implements the same target XOR on a clean workspace. -/
theorem BoolExpr.inverse_compile_correct {n : ℕ} (e : BoolExpr n) (x : Assignment n) (t : Bool) :
    Network.run (Network.inverse e.compile) ((x, t), e.clean) =
      ((x, t ^^ e.eval x), e.clean) :=
  inverse_target e.compile x e.clean (e.eval x) (e.compile_correct x) t

/-- Exact reversible-gate cost of this compute–uncompute strategy. -/
def BoolExpr.gateCount {n : ℕ} : BoolExpr n → ℕ
  | .const false => 0
  | .const true | .var _ => 1
  | .not e => e.gateCount + 1
  | .xor e f => e.gateCount + f.gateCount
  | .and e f => e.gateCount + f.gateCount + 1 + f.gateCount + e.gateCount

theorem BoolExpr.compile_length {n : ℕ} (e : BoolExpr n) : e.compile.length = e.gateCount := by
  induction e with
  | const b => cases b <;> rfl
  | var _ => rfl
  | not e ih => simp [compile, gateCount, ih]
  | xor e f ih jh => simp [compile, gateCount, Network.lift, ih, jh]
  | and e f ih jh =>
    simp [compile, gateCount, Network.lift, ih, jh, Nat.add_comm, Nat.add_left_comm]

/-- Circuit wire shape: source register, result target, and recursive scratch. -/
@[reducible] def BoolExpr.compiledWire {n : ℕ} (e : BoolExpr n) : Wire :=
  .tensor (.tensor (register n) .qubit) e.work

@[reducible] def BoolExpr.stateEquiv {n : ℕ} (e : BoolExpr n) : e.compiledWire.Basis ≃ e.State :=
  Equiv.prodCongr (Equiv.prodCongr (registerEquiv n) (Equiv.refl Bool))
    (Equiv.refl e.work.Basis)

/-- A typed QWIRE circuit containing the compiler's explicit reversible gate sequence. -/
def BoolExpr.circuit {n : ℕ} (e : BoolExpr n) : Circuit e.compiledWire e.compiledWire :=
  Network.toCircuit ⟨⟨register_isQuantum n, trivial⟩, e.work_isQuantum⟩ e.stateEquiv e.compile

theorem BoolExpr.circuit_assertionFree {n : ℕ} (e : BoolExpr n) : e.circuit.AssertionFree :=
  Network.toCircuit_assertionFree _ _ _

/-- Denotation on arbitrary matrices, stronger than correctness on classical inputs alone. -/
theorem BoolExpr.circuit_denote {n : ℕ} (e : BoolExpr n) (mode : Mode) :
    e.circuit.denote mode =
      MatrixMap.submatrix ℂ (Network.onWire e.stateEquiv (Network.run e.compile)).symm :=
  Network.toCircuit_denote _ _ _ _

end LeanQWIRE.Oracle
