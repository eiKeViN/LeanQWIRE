/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Arithmetic

/-! # Literal OQIMP condition compiler

Source `OQIMP.v` 1148–1289 and 1350–1376. Both backend flags use the actual
classical comparator. Comparison allocates one result bit, reserving the next
bit as carry. Classical conditions produce a Boolean and no circuit. The source
`qvar_eq` precheck is retained, including `none` for numeric operands.
-/

@[expose] public section
namespace VQO.OQIMP

abbrev ConditionResult := Option (Value (Option RawExpr × Nat × Option Bool))

def cltCircuitTwo (size : Nat) (_f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x y : QVar × Nat) (stack sn : Nat) : RawExpr :=
  Classical.comparator01 (getSize size b) (vmap y) (vmap x) (stack,sn+1) (stack,sn)

def cltCircuitLeft (size : Nat) (_f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x : QVar × Nat) (y : Bits)
    (stack temp sn : Nat) : RawExpr :=
  let pre := initV (getSize size b) temp y
  VQO.RZArith.Raw.sequence [pre,
    Classical.comparator01 (getSize size b) temp (vmap x) (stack,sn+1) (stack,sn), pre.inverse]

def cltCircuitRight (size : Nat) (_f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x : Bits) (y : QVar × Nat)
    (stack temp sn : Nat) : RawExpr :=
  let pre := initV (getSize size b) temp x
  VQO.RZArith.Raw.sequence [pre,
    Classical.comparator01 (getSize size b) (vmap y) temp (stack,sn+1) (stack,sn), pre.inverse]

def ceqCircuitTwo (size : Nat) (_f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x y : QVar × Nat) (stack sn : Nat) : RawExpr :=
  VQO.RZArith.Raw.sequence [
    Classical.comparator01 (getSize size b) (vmap y) (vmap x) (stack,sn+1) (stack,sn),
    Classical.comparator01 (getSize size b) (vmap x) (vmap y) (stack,sn+1) (stack,sn), .x (stack,sn)]

def ceqCircuitLeft (size : Nat) (_f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x : QVar × Nat) (y : Bits)
    (stack temp sn : Nat) : RawExpr :=
  let pre := initV (getSize size b) temp y
  VQO.RZArith.Raw.sequence [pre,
    Classical.comparator01 (getSize size b) (vmap x) temp (stack,sn+1) (stack,sn),
    Classical.comparator01 (getSize size b) temp (vmap x) (stack,sn+1) (stack,sn),
    .x (stack,sn), pre.inverse]

def ceqCircuitRight (size : Nat) (_f : Flag) (b : BType)
    (vmap : (QVar × Nat) → Nat) (x : Bits) (y : QVar × Nat)
    (stack temp sn : Nat) : RawExpr :=
  let pre := initV (getSize size b) temp x
  VQO.RZArith.Raw.sequence [pre,
    Classical.comparator01 (getSize size b) temp (vmap y) (stack,sn+1) (stack,sn),
    Classical.comparator01 (getSize size b) (vmap y) temp (stack,sn+1) (stack,sn),
    .x (stack,sn), pre.inverse]

/-- Shared literal four-way C/Q split for `gen_clt_c` and `gen_ceq_c`. -/
def genCompareC (equal : Bool) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (size : Nat) (f : Flag) (r : CStore) (stack temp sn : Nat)
    (x y : CFac) : ConditionResult := do
  let t₁ ← typeFactor bv x
  let t₂ ← typeFactor bv y
  if t₁.1 = .q ∧ t₂.1 = .c then
    withValue (parFindVarCheck smap bv size r x) fun vx =>
    withValue (parEvalCFacCheck smap bv size r y) fun vy =>
      some (.value (some (if equal then ceqCircuitLeft size f t₁.2 vmap vx vy stack temp sn
        else cltCircuitLeft size f t₁.2 vmap vx vy stack temp sn), sn+1, none))
  else if t₁.1 = .q ∧ t₂.1 = .q then
    withValue (parFindVarCheck smap bv size r x) fun vx =>
    withValue (parFindVarCheck smap bv size r y) fun vy =>
      some (.value (some (if equal then ceqCircuitTwo size f t₁.2 vmap vx vy stack sn
        else cltCircuitTwo size f t₁.2 vmap vx vy stack sn), sn+1, none))
  else if t₁.1 = .c ∧ t₂.1 = .q then
    withValue (parFindVarCheck smap bv size r y) fun vy =>
    withValue (parEvalCFacCheck smap bv size r x) fun vx =>
      some (.value (some (if equal then ceqCircuitRight size f t₁.2 vmap vx vy stack temp sn
        else cltCircuitRight size f t₁.2 vmap vx vy stack temp sn), sn+1, none))
  else withValue (parEvalCFacCheck smap bv size r x) fun vx =>
    withValue (parEvalCFacCheck smap bv size r y) fun vy =>
      let n := getSize size t₁.2
      let m := if equal then n else getSize size t₂.2
      some (.value (none, sn, some (if equal then bitsToNat vx n = bitsToNat vy m
        else bitsToNat vx n < bitsToNat vy m)))

abbrev genCltC := genCompareC false
abbrev genCeqC := genCompareC true

def compileCExp (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (f : Flag) (r : CStore) (stack temp sn : Nat) (e : CExp) : ConditionResult :=
  match e with
  | .lt x y => withValue (qvarEq smap bv size r x y) fun same =>
      if same then some (.value (none, sn, some false))
      else genCltC smap vmap bv size f r stack temp sn x y
  | .eq x y => withValue (qvarEq smap bv size r x y) fun same =>
      if same then some (.value (none, sn, some true))
      else genCeqC smap vmap bv size f r stack temp sn x y
  | .isEven x => do
      let t ← typeFactor bv x
      if t.1 = .q then none
      else withValue (parEvalCFacCheck smap bv size r x) fun value =>
        some (.value (none, sn, some (bitsToNat value size % 2 = 0)))

end VQO.OQIMP
