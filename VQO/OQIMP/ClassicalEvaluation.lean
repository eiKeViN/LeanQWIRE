/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Arithmetic
public import VQO.OQIMP.Semantics

/-! # Classical unary compilation and source history evaluation

This contract concerns the actual `comUnary` classical branch, for every
supported classical unary operator. It connects its classical-store update to
the independent source history rule; it makes no circuit arithmetic claim.
-/

@[expose] public section
namespace VQO.OQIMP

theorem unaryCValue_eq_applyUnary (op : QOp) (t : BType) (size : Nat) (old arg result : Bits)
    (h : unaryCValue op t size old arg = some result) : result = applyUnary op size t arg old := by
  cases op <;> simp_all [unaryCValue, applyUnary, getSize]

/-- A constant argument normalizes identically in the compiler and source semantics. -/
theorem comUnary_classical_constant_source
    (op : QOp) (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (f : Flag) (r : CStore) (s : Store) (fv : FEnv)
    (temp stack sn : Nat) (es : EStore) (x : QVar) (t b : BType)
    (literal arg old result : Bits) (vs : List Bits)
    (ht : FMap.find x bv = some (.nor .c t))
    (hm : ClassicalAgreement bv r s)
    (hs : FMap.find (x, 0) s = some (old :: vs))
    (ha : makeValue size b (some literal) = some arg)
    (hu : unaryCValue op t size old arg = some result) :
    comUnary op size smap vmap bv f r temp stack sn es (.nor (.var x)) (.nor (.num b literal)) =
      some (.value (none, sn, FMap.add (x, 0) result r, es)) ∧
    SourceSemQExp smap fv bv size s (.unary (.nor (.var x)) op (.nor (.num b literal)))
      (.value (FMap.add (x, 0) (result :: old :: vs) s)) := by
  have hr : FMap.find (x, 0) r = some old := by
    simpa [hs] using (hm x (.nor .c t) 0 ht rfl).symm
  have htx : typeFactor bv (.nor (.var x)) = some (.c, t) := by
    simp [typeFactor, typFactor, ht]
  constructor
  · simp [comUnary, typeFactor, typFactor, ht, parFindVarCheck, withValue,
      parEvalCFacCheck, parEvalFC, ha, hr, hu]
  · rw [unaryCValue_eq_applyUnary op t size old arg result hu]
    apply SemQExp.unarySome (literalBinary := true) (r := s) (x := .nor (.var x))
      (op := op) (y := .nor (.num b literal)) (t := (.c, t))
      (xn := (x, 0)) (v := old) (vs := vs) (val := arg)
    · intro q hq
      rw [htx] at hq
      cases hq
    · rfl
    · exact hs
    · exact htx
    · simp [semCFac, semFactor, ha]

end VQO.OQIMP
