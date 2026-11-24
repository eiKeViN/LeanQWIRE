/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.VerifiedConditions
public import VQO.OQIMP.ClassicalEvaluation

/-! # Source correctness of general classical unary compilation

Every classical unary operation supported by `unaryCValue` is covered, with
arbitrary scalar, array or literal arguments and scalar or array destinations.
The hypotheses describe input typing, source reads and an existing destination
history. Pointwise classical agreement supplies the compiler's partial reads;
no correctness of a compiled operation is assumed. Aliased classical operands
are allowed, as in the source rule. The result retains every older history.
-/

@[expose] public section
namespace VQO.OQIMP

/-- Typed array addresses have classical natural indices. Consequently their
partial and source address resolution agree, for either destination mode. -/
theorem parFindVarCheck_eq_evalVar_of_typed (smap : QVar → Nat) (bv : BEnv)
    (size : Nat) (r : CStore) (s : Store) (agreement : ClassicalAgreement bv r s)
    (x : CFac) (t : AType × BType) (typed : typeFactor bv x = some t) :
    parFindVarCheck smap bv size r x = evalVar smap size s x := by
  cases x with
  | nor f => cases f <;> rfl
  | index x n =>
      cases he : FMap.find x bv with
      | none => simp [typeFactor, he] at typed
      | some ty =>
          cases ty with
          | nor a b => simp [typeFactor, he] at typed
          | array a b length =>
              cases hn : typFactorFull bv .c .nat n with
              | none => simp [typeFactor, he, hn] at typed
              | some tn =>
                  have htn := (typFactorFull_eq_some_iff bv .c .nat n tn).mp hn
                  have hnf : typeFactor bv (.nor n) = some (.c, .nat) := by
                    simpa only [typeFactor, htn.2] using htn.1
                  have bridge := parEvalCFacCheck_eq_semCFac_of_classical smap bv size
                    r s agreement (.nor n) .nat hnf
                  have read : parEvalFC bv size r n = semFactor size s n := by
                    cases hp : parEvalFC bv size r n <;>
                      cases hs : semFactor size s n <;>
                      simp_all [parEvalCFacCheck, semCFac]
                  simp only [parFindVarCheck, evalVar, read]

/-- A successfully resolved destination with a nonempty history evaluates to
its head, independently of its scalar or array syntax. -/
theorem semCFac_of_evalVar_history (smap : QVar → Nat) (size : Nat) (s : Store)
    (x : CFac) (key : QVar × Nat) (old : Bits) (past : List Bits)
    (address : evalVar smap size s x = some (.value key))
    (history : FMap.find key s = some (old :: past)) :
    semCFac smap size s x = some (.value old) := by
  cases x with
  | nor f =>
      cases f with
      | num b n => simp [evalVar] at address
      | var x =>
          simp only [evalVar, Option.some.injEq, Value.value.injEq] at address
          subst key
          simp [semCFac, semFactor, history]
  | index x n =>
      cases hn : semFactor size s n with
      | none => simp [evalVar, hn] at address
      | some bits =>
          by_cases hb : bitsToNat bits size < smap x
          · simp [evalVar, hn, hb] at address
            subst key
            simp [semCFac, hn, hb, history]
          · simp [evalVar, hn, hb] at address

/-- Actual classical unary compilation agrees with the independent source
history-push rule for every successful classical scalar or array argument.
The argument may also be a literal and may alias the destination. -/
theorem comUnary_classical_source
    (op : QOp) (size : Nat) (smap : QVar → Nat) (vmap : (QVar × Nat) → Nat)
    (bv : BEnv) (flag : Flag) (r : CStore) (s : Store) (fv : FEnv)
    (temp stack sn : Nat) (es : EStore) (x y : CFac) (t b : BType)
    (key : QVar × Nat) (arg old result : Bits) (past : List Bits)
    (agreement : ClassicalAgreement bv r s)
    (targetType : typeFactor bv x = some (.c, t))
    (argType : typeFactor bv y = some (.c, b))
    (address : evalVar smap size s x = some (.value key))
    (history : FMap.find key s = some (old :: past))
    (argument : semCFac smap size s y = some (.value arg))
    (supported : unaryCValue op t size old arg = some result) :
    comUnary op size smap vmap bv flag r temp stack sn es x y =
      some (.value (none, sn, FMap.add key result r, es)) ∧
    SourceSemQExp smap fv bv size s (.unary x op y)
      (.value (FMap.add key (result :: old :: past) s)) := by
  have partialAddress : parFindVarCheck smap bv size r x = some (.value key) := by
    rw [parFindVarCheck_eq_evalVar_of_typed smap bv size r s agreement x (.c, t) targetType,
      address]
  have targetRead : semCFac smap size s x = some (.value old) :=
    semCFac_of_evalVar_history smap size s x key old past address history
  have partialTarget : parEvalCFacCheck smap bv size r x = some (.value old) := by
    rw [parEvalCFacCheck_eq_semCFac_of_classical smap bv size r s agreement x t targetType,
      targetRead]
  have partialArgument : parEvalCFacCheck smap bv size r y = some (.value arg) := by
    rw [parEvalCFacCheck_eq_semCFac_of_classical smap bv size r s agreement y b argType,
      argument]
  have classicalOld : FMap.find key r = some old :=
    parFindVarCheck_read smap bv size r x key old partialAddress partialTarget
  constructor
  · simp [comUnary, targetType, argType, partialAddress, partialArgument,
      withValue, classicalOld, supported]
  · rw [unaryCValue_eq_applyUnary op t size old arg result supported]
    apply SemQExp.unarySome (literalBinary := true) (r := s) (x := x) (op := op)
      (y := y) (t := (.c, t)) (xn := key) (v := old) (vs := past) (val := arg)
    · intro q hq
      rw [targetType] at hq
      cases hq
    · exact address
    · exact history
    · exact targetType
    · exact argument

end VQO.OQIMP
