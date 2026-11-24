/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Arithmetic
public import VQO.RZArith.Correspondence
public import VQO.RZArith.Checked

/-! # Arithmetic correctness of the actual OQIMP Fourier unary selector

These theorems start with the executable compiler's output and its checked
elaboration. They derive arithmetic and exact native-vector results, rather
than assuming correctness of the selected circuit. Other compiler operations
retain their separately stated source and validation contracts.
-/

@[expose] public section
namespace VQO.OQIMP
open OQASM RZArith
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

/-- The quantum/classical operand split preserves both source stores except
for pushing the actual selected circuit into the inverse history. -/
theorem comUnary_quantum_constant_compile (op : QOp) (size : Nat)
    (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat) (env : BEnv) (flag : Flag)
    (constants : CStore) (temp stack sn : Nat) (history : EStore)
    (x y : CFac) (targetBase argumentBase : BType) (key : QVar × Nat)
    (arg : Bits) (previous : List RawExpr) (raw : RawExpr)
    (hx : typeFactor env x = some (.q, targetBase))
    (hy : typeFactor env y = some (.c, argumentBase))
    (hkey : parFindVarCheck smap env size constants x = some (.value key))
    (harg : parEvalCFacCheck smap env size constants y = some (.value arg))
    (hhistory : FMap.find key history = some previous)
    (hselect : unaryCircuitLeft op targetBase size flag vmap key arg stack temp sn = some raw) :
    comUnary op size smap vmap env flag constants temp stack sn history x y =
      some (.value (some raw, sn, constants, FMap.add key (raw :: previous) history)) := by
  simp [comUnary, hx, hy, hkey, harg, hhistory, hselect, withValue]

theorem comUnary_quantum_quantum_compile (op : QOp) (size : Nat)
    (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat) (env : BEnv) (flag : Flag)
    (constants : CStore) (temp stack sn : Nat) (history : EStore)
    (x y : CFac) (targetBase argumentBase : BType) (left right : QVar × Nat)
    (previous : List RawExpr) (raw : RawExpr)
    (hx : typeFactor env x = some (.q, targetBase))
    (hy : typeFactor env y = some (.q, argumentBase))
    (hleft : parFindVarCheck smap env size constants x = some (.value left))
    (hright : parFindVarCheck smap env size constants y = some (.value right))
    (hneq : left ≠ right) (hhistory : FMap.find left history = some previous)
    (hselect : unaryCircuitTwo op targetBase size flag vmap left right stack sn = some raw) :
    comUnary op size smap vmap env flag constants temp stack sn history x y =
      some (.value (some raw, sn, constants, FMap.add left (raw :: previous) history)) := by
  simp [comUnary, hx, hy, hleft, hright, hneq, hhistory, hselect, withValue]

@[simp] theorem unaryCircuitLeft_qfta_fixed_add (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn size : Nat) :
    unaryCircuitLeft .fadd .fixedP size .qfta vmap key arg stack temp sn =
      unaryCircuitLeft .nadd .nat size .qfta vmap key arg stack temp sn := rfl

@[simp] theorem unaryCircuitLeft_qfta_fixed_sub (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn size : Nat) :
    unaryCircuitLeft .fsub .fixedP size .qfta vmap key arg stack temp sn =
      unaryCircuitLeft .nsub .nat size .qfta vmap key arg stack temp sn := rfl

@[simp] theorem unaryCircuitTwo_qfta_fixed_add (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn size : Nat) :
    unaryCircuitTwo .fadd .fixedP size .qfta vmap left right stack sn =
      unaryCircuitTwo .nadd .nat size .qfta vmap left right stack sn := rfl

@[simp] theorem unaryCircuitTwo_qfta_fixed_sub (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn size : Nat) :
    unaryCircuitTwo .fsub .fixedP size .qfta vmap left right stack sn =
      unaryCircuitTwo .nsub .nat size .qfta vmap left right stack sn := rfl

/-- Successful partial evaluation selects the real circuit and pushes exactly
that circuit into the target's inverse history. The constant store is retained. -/
theorem comUnary_qfta_constant_compile (sub : Bool) (size : Nat)
    (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat) (env : BEnv)
    (constants : CStore) (temp stack sn : Nat) (history : EStore)
    (x y : CFac) (key : QVar × Nat) (arg : Bits) (previous : List RawExpr)
    (hx : typeFactor env x = some (.q, .nat))
    (hy : typeFactor env y = some (.c, .nat))
    (hkey : parFindVarCheck smap env size constants x = some (.value key))
    (harg : parEvalCFacCheck smap env size constants y = some (.value arg))
    (hhistory : FMap.find key history = some previous) :
    let raw := if sub then RZArith.Raw.rz_sub_right (vmap key) size arg
      else RZArith.Raw.rz_adder_form (vmap key) size arg
    comUnary (if sub then .nsub else .nadd) size smap vmap env .qfta constants
      temp stack sn history x y =
        some (.value (some raw, sn, constants, FMap.add key (raw :: previous) history)) := by
  cases sub <;> simp [comUnary, hx, hy, hkey, harg, hhistory, withValue, unaryCircuitLeft]

theorem unaryCircuitLeft_qfta_addSub (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn size : Nat) :
    unaryCircuitLeft (if sub then .nsub else .nadd) .nat size .qfta
      vmap key arg stack temp sn = some
        (if sub then RZArith.Raw.rz_sub_right (vmap key) size arg
         else RZArith.Raw.rz_adder_form (vmap key) size arg) := by
  cases sub <;> rfl

/-- Complete-state arithmetic for any accepted actual constant-add/sub output. -/
theorem unaryCircuitLeft_qfta_sem (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn : Nat) (x : Fin r)
    (hwire : vmap key = x.val) (hx : 0 < sizes x)
    (raw : RZArith.Raw.Expr) (e : OQASM.Expr sizes)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat (sizes x) .qfta
      vmap key arg stack temp sn = some raw)
    (helab : raw.elaborate sizes = some e)
    (s : State k sizes) (w : BitVec (sizes x)) (hk : sizes x < k) :
    e.eval (putNormalLE s x w) = putNormalLE s x
      (if sub then w - constantWord (sizes x) arg else w + constantWord (sizes x) arg) := by
  rw [unaryCircuitLeft_qfta_addSub, hwire] at hcompile
  cases sub
  · cases Option.some.inj hcompile
    exact RZArith.Raw.rz_adder_form_sem x arg helab hx s w hk
  · cases Option.some.inj hcompile
    exact RZArith.Raw.rz_sub_right_sem x arg helab hx s w hk

/-- The same actual compiler output has the exact arithmetic native action,
including complete local scalar phases and every spectator. -/
theorem unaryCircuitLeft_qfta_native (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn : Nat) (x : Fin r)
    (hwire : vmap key = x.val) (hx : 0 < sizes x)
    (raw : RZArith.Raw.Expr)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat (sizes x) .qfta
      vmap key arg stack temp sn = some raw)
    (env : ModeEnv r) (cert : RZArith.Raw.Checked sizes env raw)
    (hprec : cert.expr.Precise k) (henv : env.WellFormed k sizes)
    (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : NormalWordLE s x w) (hk : sizes x < k)
    (layout : Layout sizes) :
    (cert.compile layout).gates.realize.matrix.val.mulVec (State.denote layout s) =
      State.denote (cert.compile layout).layoutOut (putNormalLE s x
        (if sub then w - constantWord (sizes x) arg else w + constantWord (sizes x) arg)) := by
  rw [cert.compile_sound hprec henv s hs layout]
  congr 1
  have h := unaryCircuitLeft_qfta_sem sub vmap key arg stack temp sn x hwire hx
    raw cert.expr hcompile cert.elaborated s w hk
  rw [putNormalLE_eq_self hw] at h
  exact h

theorem unaryCircuitTwo_qfta_addSub (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn size : Nat) :
    unaryCircuitTwo (if sub then .nsub else .nadd) .nat size .qfta
      vmap left right stack sn = some
        (if sub then RZArith.Raw.rz_full_sub_form (vmap left) size (vmap right)
         else RZArith.Raw.rz_full_adder_form (vmap left) size (vmap right)) := by
  cases sub <;> rfl

/-- Variable controls retain their independent little-endian interpretation. -/
theorem unaryCircuitTwo_qfta_sem (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn : Nat) (x y : Fin r)
    (hleft : vmap left = x.val) (hright : vmap right = y.val)
    (hx : 0 < sizes x) (hy : sizes x ≤ sizes y) (hxy : x ≠ y)
    (raw : RZArith.Raw.Expr) (e : OQASM.Expr sizes)
    (hcompile : unaryCircuitTwo (if sub then .nsub else .nadd) .nat (sizes x) .qfta
      vmap left right stack sn = some raw)
    (helab : raw.elaborate sizes = some e)
    (s : State k sizes) (w : BitVec (sizes x)) (hk : sizes x < k) :
    e.eval (putNormalLE s x w) = putNormalLE s x
      (if sub then w - BitVec.ofNat (sizes x) (normalWordLE s y).toNat
       else w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  rw [unaryCircuitTwo_qfta_addSub, hleft, hright] at hcompile
  cases sub
  · cases Option.some.inj hcompile
    exact RZArith.Raw.rz_full_adder_form_sem x y helab hx hy hxy s w hk
  · cases Option.some.inj hcompile
    exact RZArith.Raw.rz_full_sub_form_sem x y helab hx hy hxy s w hk

theorem unaryCircuitTwo_qfta_native (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn : Nat) (x y : Fin r)
    (hleft : vmap left = x.val) (hright : vmap right = y.val)
    (hx : 0 < sizes x) (hy : sizes x ≤ sizes y) (hxy : x ≠ y)
    (raw : RZArith.Raw.Expr)
    (hcompile : unaryCircuitTwo (if sub then .nsub else .nadd) .nat (sizes x) .qfta
      vmap left right stack sn = some raw)
    (env : ModeEnv r) (cert : RZArith.Raw.Checked sizes env raw)
    (hprec : cert.expr.Precise k) (henv : env.WellFormed k sizes)
    (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : NormalWordLE s x w) (hk : sizes x < k)
    (layout : Layout sizes) :
    (cert.compile layout).gates.realize.matrix.val.mulVec (State.denote layout s) =
      State.denote (cert.compile layout).layoutOut (putNormalLE s x
        (if sub then w - BitVec.ofNat (sizes x) (normalWordLE s y).toNat
         else w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat)) := by
  rw [cert.compile_sound hprec henv s hs layout]
  congr 1
  have h := unaryCircuitTwo_qfta_sem sub vmap left right stack sn x y hleft hright
    hx hy hxy raw cert.expr hcompile cert.elaborated s w hk
  rw [putNormalLE_eq_self hw] at h
  exact h

end VQO.OQIMP
