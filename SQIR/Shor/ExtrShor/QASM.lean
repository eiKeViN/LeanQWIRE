/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ExtrShor.SymbolicNative
public import SQIR.Shor.Registers
public import QWIRE.QASM.Expression

/-! # Exact-angle assembly using the existing QWIRE OpenQASM syntax

The typed surface encoder has a checked inverse on every emitted gate. The
existing printer is reused. Text parsing and the external backend remain an
execution boundary, rather than being identified with Lean matrix semantics.
-/

@[expose] public section
namespace SQIR.Shor.Assembly
open QWIRE.QASM
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

def angleExpr (a : ℚ) : Syntax.Expr := .binary .mul (.rational a) .pi

@[simp] theorem angleExpr_eval (a : ℚ) (env : String → ℝ) :
    (angleExpr a).eval env = SymbolicNative.angle a := rfl

def decodeAngle : Syntax.Expr → Option ℚ
  | .binary .mul (.rational a) .pi => some a
  | _ => none

def wire {n : Nat} (q : Fin n) : Syntax.Argument := .indexed "q" q.val

def decodeWire {n : Nat} : Syntax.Argument → Option (Fin n)
  | .indexed name k => if name = "q" then if hk : k < n then some ⟨k,hk⟩ else none else none
  | _ => none

def encodeGate {n : Nat} : SymbolicNative.Gate n → Syntax.UnitaryOp
  | .single q a b c => .u (angleExpr a) (angleExpr b) (angleExpr c) (wire q)
  | .cnot c t _ => .cx (wire c) (wire t)

def decodeGate {n : Nat} : Syntax.UnitaryOp → Option (SymbolicNative.Gate n)
  | .u a b c q => do
      let q ← decodeWire q
      let a ← decodeAngle a
      let b ← decodeAngle b
      let c ← decodeAngle c
      return .single q a b c
  | .cx c t => do
      let c ← decodeWire c
      let t ← decodeWire t
      if h : c ≠ t then return .cnot c t h else none
  | _ => none

/-- Typed assembly retains exact angles and physical operands, including signs. -/
@[simp] theorem decode_encode_gate {n : Nat} (g : SymbolicNative.Gate n) :
    decodeGate (encodeGate g) = some g := by
  cases g with
  | single q a b c => simp [decodeGate, encodeGate, decodeWire, decodeAngle, angleExpr, wire, q.isLt]
  | cnot c t h => simp [decodeGate, encodeGate, decodeWire, wire, c.isLt, t.isLt, h]

def encodeCircuit {n : Nat} (c : SymbolicNative.Circuit n) : List Syntax.UnitaryOp :=
  List.map encodeGate c

@[simp] theorem decode_encode_circuit {n : Nat} (c : SymbolicNative.Circuit n) :
    (encodeCircuit c).mapM (decodeGate (n := n)) = some c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    change List.mapM decodeGate (encodeGate g :: encodeCircuit c) = _
    simp only [List.mapM_cons, decode_encode_gate, ih]
    rfl

/-- Classical register bit zero is least significant; estimator wire zero is most significant. -/
def measurementOps (m : Nat) : List Syntax.Statement :=
  (List.finRange m).map (fun q => .quantum
    (.measure (.indexed "q" q.val) (.indexed "c" q.rev.val)))

/-- The exported classical integer is exactly the postprocessor's big-endian value. -/
theorem measurement_value {m : Nat} (x : Register m) :
    (∑ q : Fin m, if x q.rev then 2^q.val else 0) = Examples.QFT.value x := by
  simpa only [Examples.QFT.reverseValue_sum, Examples.QFT.reverseBits] using
    (Examples.QFT.reverseValue_reverse x)

/-- Unit-only built-ins need no qelib include. Estimators are measured; scratch is not postselected. -/
def program {n : Nat} (m : Nat) (_hm : m ≤ n) (c : SymbolicNative.Circuit n) : Syntax.Program where
  includes := []
  statements := [.declaration (.qreg "q" n)] ++
    (if m = 0 then [] else [.declaration (.creg "c" m)]) ++
    (encodeCircuit c).map (fun op => .quantum (.unitary op)) ++ measurementOps m

def render {n : Nat} (m : Nat) (hm : m ≤ n) (c : SymbolicNative.Circuit n) :
    Except Syntax.RenderError String := (program m hm c).renderString

end SQIR.Shor.Assembly
