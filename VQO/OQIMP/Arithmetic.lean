/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.PartialEvaluation
public import VQO.OQIMP.Typing
public import VQO.OQIMP.RawClassical
public import VQO.RZArith.Products
public import VQO.RZArith.Division

/-! # Literal OQIMP arithmetic compiler

Source `OQIMP.v` 5031–5645 and 6775–6855, at e57d3fc. Outputs retain natural
coordinates and require the separate raw OQASM bounds/mode checker. `none` is
source compilation failure; `some .error` preserves a detected runtime error.

The literal all-quantum multiplication argument permutation and the mixed
quantum-target/classical-dividend division initialization are retained. Neither
recipe is advertised as an arithmetic correctness theorem. The classical
backend is the actual MAJ/UMA source circuit, not an abstract arithmetic node.
-/

@[expose] public section
namespace VQO.OQIMP

abbrev RawExpr := VQO.RZArith.Raw.Expr
abbrev EStore := FMap (QVar × Nat) (List RawExpr)
abbrev CompileResult := Option (Value (Option RawExpr × Nat × CStore × EStore))
abbrev initV := Classical.initV

/-- Bind source checked values, retaining both failure channels. -/
def withValue (v : Option (Value α)) (f : α → Option (Value β)) : Option (Value β) :=
  match v with
  | none => none
  | some .error => some .error
  | some (.value x) => f x

def combineC (e₁ e₂ : Option RawExpr) : Option RawExpr :=
  match e₁, e₂ with
  | none, e => e
  | e, none => e
  | some a, some b => some (.seq a b)

abbrev combineSeq := combineC

/-- Source `deal_result`: retain the current classical store when omitted. -/
def dealResult (r : CStore) (result : Option (Option RawExpr × Nat × Option CStore)) :
    Option (Option RawExpr × Nat × CStore) := do
  let (cir, next, replacement) ← result
  pure (cir, next, replacement.getD r)

/-- Push exactly the circuit returned by an arithmetic compilation. -/
def recordCircuit (r : CStore) (sn : Nat) (es : EStore) (x : QVar × Nat)
    (cir : RawExpr) : CompileResult := do
  let previous ← FMap.find x es
  pure (.value (some cir, sn, r, FMap.add x (cir :: previous) es))

def unaryCircuitLeftCoreCl (op : QOp) (size x y : Nat)
    (c : VQO.RZArith.Raw.Position) : RawExpr :=
  match op with
  | .nadd | .fadd => Classical.adder01 size x y c
  | .nsub | .fsub => Classical.subtractor01 size x y c
  | _ => .skip

def unaryCircuitLeft (op : QOp) (t : BType) (size : Nat) (f : Flag)
    (vmap : (QVar × Nat) → Nat) (x : QVar × Nat) (y : Bits)
    (stack temp sn : Nat) : Option RawExpr :=
  if op = .qxor then some (initV (getSize size t) (vmap x) y)
  else if f = .classic then
    let pre := initV size temp y
    some (VQO.RZArith.Raw.sequence [pre,
      unaryCircuitLeftCoreCl op size temp (vmap x) (stack,sn), pre.inverse])
  else match op with
  | .nadd | .fadd => some (VQO.RZArith.Raw.rz_adder_form (vmap x) size y)
  | .nsub | .fsub => some (VQO.RZArith.Raw.rz_sub_right (vmap x) size y)
  | _ => none

def unaryCircuitTwo (op : QOp) (t : BType) (size : Nat) (f : Flag)
    (vmap : (QVar × Nat) → Nat) (x y : QVar × Nat) (stack sn : Nat) : Option RawExpr :=
  if op = .qxor then some (VQO.RZArith.Raw.copyto (vmap y) (vmap x) (getSize size t))
  else if f = .classic then match op with
    | .nadd | .fadd => some (Classical.adder01 size (vmap y) (vmap x) (stack,sn))
    | .nsub | .fsub => some (Classical.subtractor01 size (vmap y) (vmap x) (stack,sn))
    | _ => none
  else match op with
    | .nadd | .fadd => some (VQO.RZArith.Raw.rz_full_adder_form (vmap x) size (vmap y))
    | .nsub | .fsub => some (VQO.RZArith.Raw.rz_full_sub_form (vmap x) size (vmap y))
    | _ => none

def unaryCValue (op : QOp) (t : BType) (size : Nat) (x y : Bits) : Option Bits :=
  match op with
  | .nadd | .fadd => some (cut (sumBits false y x) size)
  | .nsub | .fsub => some (cut (sumBits true (negateBits size y) x) size)
  | .qxor => some (binXor x y (getSize size t))
  | .nfac => some (natToBits ((bitsToNat y size).factorial % 2^size))
  | .fdiv => some (natToBits (bitsToNat x size / bitsToNat y size))
  | _ => none

def comUnary (op : QOp) (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (temp stack sn : Nat) (es : EStore) (x y : CFac) : CompileResult := do
  let t₁ ← typeFactor bv x
  let t₂ ← typeFactor bv y
  withValue (parFindVarCheck smap bv size r x) fun vx =>
    if t₁.1 = .q ∧ t₂.1 = .c then
      withValue (parEvalCFacCheck smap bv size r y) fun vy => do
        let previous ← FMap.find vx es
        let cir ← unaryCircuitLeft op t₁.2 size f vmap vx vy stack temp sn
        pure (.value (some cir, sn, r, FMap.add vx (cir :: previous) es))
    else if t₁.1 = .q ∧ t₂.1 = .q then
      withValue (parFindVarCheck smap bv size r y) fun vy =>
        if vx = vy then some .error else do
          let previous ← FMap.find vx es
          let cir ← unaryCircuitTwo op t₁.2 size f vmap vx vy stack sn
          pure (.value (some cir, sn, r, FMap.add vx (cir :: previous) es))
    else withValue (parEvalCFacCheck smap bv size r y) fun vy => do
      let vxVal ← FMap.find vx r
      let newVal ← unaryCValue op t₁.2 size vxVal vy
      pure (.value (none, sn, FMap.add vx newVal r, es))

/-- Source legacy helper: source target/addend order, with carry at `sn+1`. -/
def naddCircuitTwo (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) : RawExpr :=
  if f = .classic then Classical.adder01 size (vmap x) (vmap y) (stack,sn+1)
  else VQO.RZArith.Raw.rz_full_adder_form (vmap x) size (vmap y)

def nsubCircuitTwo (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) : RawExpr :=
  if f = .classic then Classical.subtractor01 size (vmap x) (vmap y) (stack,sn+1)
  else VQO.RZArith.Raw.rz_full_sub_form (vmap x) size (vmap y)

def naddCircuitLeft (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (y : Bits) (stack temp sn : Nat) : RawExpr :=
  if f = .classic then VQO.RZArith.Raw.sequence [initV size temp y,
    Classical.adder01 size (vmap x) temp (stack,sn+1), initV size temp y]
  else VQO.RZArith.Raw.rz_adder_form (vmap x) size y

def nsubCircuitLeft (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (y : Bits) (stack temp sn : Nat) : RawExpr :=
  if f = .classic then VQO.RZArith.Raw.sequence [initV size temp y,
    Classical.subtractor01 size (vmap x) temp (stack,sn+1), initV size temp y]
  else VQO.RZArith.Raw.rz_sub_right (vmap x) size y

def faddCircuitTwo (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) : RawExpr :=
  let pre : RawExpr := .seq (.rev (vmap x)) (.rev (vmap y))
  VQO.RZArith.Raw.sequence [pre, naddCircuitTwo size f vmap x y stack sn, pre.inverse]

def fsubCircuitTwo (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (stack sn : Nat) : RawExpr :=
  let pre : RawExpr := .seq (.rev (vmap x)) (.rev (vmap y))
  VQO.RZArith.Raw.sequence [pre, nsubCircuitTwo size f vmap x y stack sn, pre.inverse]

def faddCircuitLeft (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (y : Bits) (stack temp sn : Nat) : RawExpr :=
  if f = .classic then
    let pre : RawExpr := .seq (.rev (vmap x)) (.rev temp)
    VQO.RZArith.Raw.sequence [initV size temp y, pre,
      Classical.adder01 size (vmap x) temp (stack,sn+1), pre.inverse, initV size temp y]
  else VQO.RZArith.Raw.sequence [.rev (vmap x),
    VQO.RZArith.Raw.rz_adder_form (vmap x) size (reverseBits size y), .rev (vmap x)]

def fsubCircuitLeft (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x : QVar × Nat) (y : Bits) (stack temp sn : Nat) : RawExpr :=
  if f = .classic then
    let pre : RawExpr := .seq (.rev (vmap x)) (.rev temp)
    VQO.RZArith.Raw.sequence [initV size temp y, pre,
      Classical.subtractor01 size (vmap x) temp (stack,sn+1), pre.inverse, initV size temp y]
  else VQO.RZArith.Raw.sequence [.rev (vmap x),
    VQO.RZArith.Raw.rz_sub_right (vmap x) size (reverseBits size y), .rev (vmap x)]

/-- Source legacy Q-only additive operations, distinct from `comUnary`. -/
def legacyAddC (fixed subtract : Bool) (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (temp stack sn : Nat) (es : EStore) (x y : CFac) : CompileResult := do
  let tx ← typeFactor bv x
  let ty ← typeFactor bv y
  withValue (parFindVarCheck smap bv size r x) fun vx =>
    if tx.1 = .q ∧ ty.1 = .c then
      withValue (parEvalCFacCheck smap bv size r y) fun vy =>
        recordCircuit r sn es vx
          (if fixed then
            if subtract then fsubCircuitLeft size f vmap vx vy stack temp sn
            else faddCircuitLeft size f vmap vx vy stack temp sn
          else if subtract then nsubCircuitLeft size f vmap vx vy stack temp sn
            else naddCircuitLeft size f vmap vx vy stack temp sn)
    else if tx.1 = .q ∧ ty.1 = .q then
      withValue (parFindVarCheck smap bv size r y) fun vy =>
        recordCircuit r sn es vx
          (if fixed then
            if subtract then fsubCircuitTwo size f vmap vx vy stack sn
            else faddCircuitTwo size f vmap vx vy stack sn
          else if subtract then nsubCircuitTwo size f vmap vx vy stack sn
            else naddCircuitTwo size f vmap vx vy stack sn)
    else none

abbrev naddC := legacyAddC false false
abbrev nsubC := legacyAddC false true
abbrev faddC := legacyAddC true false
abbrev fsubC := legacyAddC true true

def nmulCircuitTwo (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y z : QVar × Nat) (stack sn : Nat) : RawExpr :=
  if f = .classic then Classical.clFullMult size (vmap y) (vmap z) (vmap x) (stack,sn)
  else VQO.RZArith.Raw.nat_full_mult size (vmap y) (vmap z) (vmap x)

def nmulCircuitOne (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (z : Bits) (stack sn : Nat) : RawExpr :=
  if f = .classic then Classical.clNatMult size (vmap y) (vmap x) (stack,sn) z
  else VQO.RZArith.Raw.nat_mult size (vmap y) (vmap x) z

def fmulCircuitTwo (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y z : QVar × Nat) (temp stack sn : Nat) : RawExpr :=
  let pre := VQO.RZArith.Raw.sequence [.rev (vmap y), .rev (vmap z), .rev (vmap x)]
  let body := if f = .classic then
      Classical.clfFullMult size (vmap y) (vmap z) (vmap x) temp (stack,sn)
    else VQO.RZArith.Raw.flt_full_mult size (vmap y) (vmap z) (vmap x) temp
  VQO.RZArith.Raw.sequence [pre, body, pre.inverse]

def fmulCircuitOne (size : Nat) (f : Flag) (vmap : (QVar × Nat) → Nat)
    (x y : QVar × Nat) (z : Bits) (stack temp sn : Nat) : RawExpr :=
  if f = .classic then Classical.clFltMult size (vmap y) (vmap x) temp (stack,sn) z
  else VQO.RZArith.Raw.flt_mult size (vmap y) (vmap x) z

/-- Shared source multiplication case split. `fixed` selects source `fmul_c`.
The all-quantum case deliberately calls the constructor with `vy,vz,vx`. -/
def mulC (fixed : Bool) (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (temp stack sn : Nat) (es : EStore) (x y z : CFac) : CompileResult := do
  let _ ← typeFactor bv x
  let ty ← typeFactor bv y
  let tz ← typeFactor bv z
  let vx ← parFindVar bv size r x
  if ty.1 = .q ∧ tz.1 = .q then
    withValue (parFindVarCheck smap bv size r y) fun vy =>
    withValue (parFindVarCheck smap bv size r z) fun vz =>
      recordCircuit r sn es vx (if fixed then fmulCircuitTwo size f vmap vy vz vx temp stack sn
        else nmulCircuitTwo size f vmap vy vz vx stack sn)
  else if ty.1 = .q ∧ tz.1 = .c then
    withValue (parFindVarCheck smap bv size r y) fun vy =>
    withValue (parEvalCFacCheck smap bv size r z) fun vz =>
      recordCircuit r sn es vx (if fixed then fmulCircuitOne size f vmap vx vy vz stack temp sn
        else nmulCircuitOne size f vmap vx vy vz stack sn)
  else if ty.1 = .c ∧ tz.1 = .q then
    withValue (parFindVarCheck smap bv size r z) fun vz =>
    withValue (parEvalCFacCheck smap bv size r y) fun vy =>
      recordCircuit r sn es vx (if fixed then fmulCircuitOne size f vmap vx vz vy stack temp sn
        else nmulCircuitOne size f vmap vx vz vy stack sn)
  else withValue (parEvalCFacCheck smap bv size r y) fun vy =>
    withValue (parEvalCFacCheck smap bv size r z) fun vz =>
      recordCircuit r sn es vx
        (initV size (vmap vx) (natToBits ((bitsToNat vy size * bitsToNat vz size) % 2^size)))

abbrev nqmulC := mulC false
abbrev fmulC := mulC true

def binXorQ : Nat → Nat → Nat → RawExpr
  | 0, _, _ => .skip
  | n+1, x, y => .seq (VQO.RZArith.Raw.cnot (x,n) (y,n)) (binXorQ n x y)

/-- Source `qxor_c` and `init_c` share the quantum branch. -/
def initC (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (r : CStore) (sn : Nat) (es : EStore) (x y : CFac) : CompileResult :=
  withValue (parFindVarCheck smap bv size r x) fun vx => do
    let t ← FMap.find vx.1 bv
    if isQ t then do
      let ty ← typeFactor bv y
      if ty.1 = .q then
        withValue (parFindVarCheck smap bv size r y) fun vy =>
          recordCircuit r sn es vx (binXorQ (getSize size (getCT t)) (vmap vy) (vmap vx))
      else withValue (parEvalCFacCheck smap bv size r y) fun vy =>
        recordCircuit r sn es vx (initV (getSize size (getCT t)) (vmap vx) vy)
    else none

def qxorC (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (r : CStore) (sn : Nat) (es : EStore) (x y : CFac) : CompileResult :=
  withValue (parFindVarCheck smap bv size r x) fun vx => do
    let t ← FMap.find vx.1 bv
    if isQ t then initC size smap vmap bv r sn es x y
    else withValue (parEvalCFacCheck smap bv size r x) fun vxVal =>
      withValue (parEvalCFacCheck smap bv size r y) fun vy =>
        some (.value (none, sn, FMap.add vx (binXor vxVal vy (getSize size (getCT t))) r, es))

/-- `modulus=true` selects the source remainder circuit. -/
def divModC (modulus : Bool) (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (fl : Flag) (r : CStore)
    (temp temp1 stack sn : Nat) (es : EStore) (x y : CFac) (z : Bits) : CompileResult :=
  withValue (parFindVarCheck smap bv size r x) fun vx => do
    let t ← FMap.find vx.1 bv
    if isQ t then do
      let ty ← typeFactor bv y
      if ty.1 = .q then
        withValue (parFindVarCheck smap bv size r y) fun vy =>
          let M := bitsToNat z size
          let cir := if fl = .qfta then
              if modulus then VQO.RZArith.Raw.rz_moder size (vmap vy) (vmap vx) temp M
              else VQO.RZArith.Raw.rz_div size (vmap vy) (vmap vx) temp M
            else if modulus then Classical.clModer size (vmap vy) (vmap vx) temp temp1 (stack,sn) M
              else Classical.clDiv size (vmap vy) (vmap vx) temp temp1 (stack,sn) M
          recordCircuit r sn es vx cir
      else withValue (parEvalCFacCheck smap bv size r y) fun vy =>
        recordCircuit r sn es vx (initV (getSize size (getCT t)) (vmap vx) vy)
    else withValue (parEvalCFacCheck smap bv size r y) fun vy =>
      let n := if modulus then bitsToNat vy size % bitsToNat z size
        else bitsToNat vy size / bitsToNat z size
      some (.value (none, sn, FMap.add vx (natToBits n) r, es))

abbrev divC := divModC false
abbrev modC := divModC true

def lrotC (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (r : CStore) (sn : Nat) (es : EStore) (x : CFac) : CompileResult :=
  withValue (parFindVarCheck smap bv size r x) fun vx => do
    let t ← FMap.find vx.1 bv
    if isQ t then recordCircuit r sn es vx (.rshift (vmap vx))
    else do
      let value ← FMap.find vx r
      pure (.value (none, sn, FMap.add vx (lRotate value (getSize size (getCT t))) r, es))

def comBin (op : QOp) (size : Nat) (smap : QVar → Nat)
    (vmap : (QVar × Nat) → Nat) (bv : BEnv) (f : Flag) (r : CStore)
    (temp temp1 stack sn : Nat) (es : EStore) (x y z : CFac) : CompileResult :=
  match op with
  | .nmul | .fmul => withValue (qvarEq smap bv size r x y) fun b =>
      if b then some .error else withValue (qvarEq smap bv size r x z) fun c =>
        if c then some .error else mulC (op = .fmul) size smap vmap bv f r temp stack sn es x y z
  | .ndiv | .nmod => withValue (qvarEq smap bv size r x y) fun b =>
      if b then some .error else withValue (parEvalCFacCheck smap bv size r z) fun vz =>
        divModC (op = .nmod) size smap vmap bv f r temp temp1 stack sn es x y vz
  | .nadd | .nsub | .fadd | .fsub | .fndiv =>
      withValue (parEvalCFacCheck smap bv size r y) fun vy =>
      withValue (parEvalCFacCheck smap bv size r z) fun vz =>
      withValue (parFindVarCheck smap bv size r x) fun vx =>
        let yv := bitsToNat vy size
        let zv := bitsToNat vz size
        let result := match op with
          | .nadd => natToBits ((yv + zv) % 2^size)
          | .nsub => natToBits ((yv - zv) % 2^size)
          | .fadd => reverseBits size (natToBits
              ((bitsToNat (reverseBits size vy) size + bitsToNat (reverseBits size vz) size) % 2^size))
          | .fsub => reverseBits size (natToBits
              ((bitsToNat (reverseBits size vy) size - bitsToNat (reverseBits size vz) size) % 2^size))
          | .fndiv => reverseBits size (natToBits (((yv * 2^size) / zv) % 2^size))
          | _ => natToBits 0
        some (.value (none, sn, FMap.add vx result r, es))
  | _ => none

end VQO.OQIMP
