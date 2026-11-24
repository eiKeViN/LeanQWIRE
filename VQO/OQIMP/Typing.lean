/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Store

/-! # Executable source OQIMP checker

This is the checker from `OQIMP.v`, including its observable restrictions:
`inv` is not accepted; branch mode is opposite the condition mode; and the
binary rule checks the second operand's full subtype against the destination.
These literal rules are not silently repaired into a different language.
-/

@[expose] public section
namespace VQO.OQIMP

def typFactor (env : BEnv) : Factor → Option (AType × BType)
  | .var x => do
      match ← FMap.find x env with
      | .array _ _ _ => none
      | .nor a b => some (a, b)
  | .num b _ => some (.c, b)

def typFactorFull (env : BEnv) (a : AType) (b : BType) (fc : Factor) :
    Option (AType × BType) := do
  let t ← typFactor env fc
  if a = t.1 ∧ t.2 = b then some t else none

def typeFactor (env : BEnv) : CFac → Option (AType × BType)
  | .index x i => do
      match ← FMap.find x env with
      | .array a b _ =>
          let _ ← typFactorFull env .c .nat i
          some (a, b)
      | .nor _ _ => none
  | .nor fc => typFactor env fc

def typeFactorFull (env : BEnv) (a : AType) (b : BType) (fc : CFac) :
    Option (AType × BType) := do
  let t ← typeFactor env fc
  if a = t.1 ∧ t.2 = b then some (a, b) else none

def meetAType : AType → AType → AType
  | .q, _ => .q
  | .c, a => a

def meetBType (left right : BType) : Option BType :=
  if left = right then some left else none

def meetType (left right : AType × BType) : Option (AType × BType) := do
  let b ← meetBType left.2 right.2
  some (meetAType left.1 right.1, b)

def typeCExp (env : BEnv) : CExp → Option (AType × BType)
  | .lt x y | .eq x y => do
      let tx ← typeFactor env x
      let ty ← typeFactor env y
      meetType tx ty
  | .isEven x => typeFactorFull env .c .nat x

def noZero : Ty → Bool
  | .array _ _ n => decide (n ≠ 0)
  | .nor _ _ => true

def genEnv : List (Ty × Nat) → BEnv → Option BEnv
  | [], env => some env
  | (t, x) :: xs, env => do
      let env' ← genEnv xs env
      if noZero t then some (FMap.add (.l x) t env') else none

def genEnvL : List (AType × BType × Nat) → BEnv → Option BEnv
  | [], env => some env
  | (a, b, x) :: xs, env => do
      let env' ← genEnvL xs env
      some (FMap.add (.l x) (.nor a b) env')

def genGEnv : List (Ty × Nat) → Option BEnv
  | [] => some FMap.empty
  | (t, x) :: xs => do
      let env' ← genGEnv xs
      if noZero t then some (FMap.add (.g x) t env') else none

def freshLoopCFac (x : Nat) : CFac → Bool
  | .nor (.var y) => decide (y ≠ .l x)
  | _ => true

def freshLoopC (x : Nat) : QExp → Bool
  | .skip => true
  | .init y _ | .unary y _ _ | .binary y _ _ _ | .rotate y | .inv y | .call y _ _ =>
      freshLoopCFac x y
  | .ite _ yes no | .seq yes no => freshLoopC x yes && freshLoopC x no
  | .for y n body => freshLoopCFac x n && (if x = y then true else freshLoopC x body)

def noRot : QExp → Bool
  | .rotate _ => false
  | .ite _ yes no | .seq yes no => noRot yes && noRot no
  | .for _ _ body => noRot body
  | _ => true

def isQFac (env : BEnv) : Factor → Bool
  | .var x => match FMap.find x env with | none => false | some t => isQ t
  | .num _ _ => false

def isQCFac (env : BEnv) : CFac → Bool
  | .index x _ => match FMap.find x env with | none => false | some t => isQ t
  | .nor x => isQFac env x

/-- The source combines both branches and sequence components with conjunction. -/
def hasCExp (env : BEnv) : QExp → Bool
  | .skip | .inv _ => false
  | .init y _ | .unary y _ _ | .binary y _ _ _ | .rotate y | .call y _ _ => !isQCFac env y
  | .ite _ yes no | .seq yes no => hasCExp env yes && hasCExp env no
  | .for _ _ body => hasCExp env body

def typeFactorsFull (env : BEnv) : List (AType × BType × Nat) → List CFac → Option BEnv
  | [], [] => some env
  | (a, b, _) :: xs, f :: fs => do
      let _ ← typeFactorFull env a b f
      typeFactorsFull env xs fs
  | _, _ => none

def checkFstType (op : QOp) (t : BType) : Bool :=
  match op with
  | .nadd | .nsub | .nmul | .ndiv | .nmod | .nfac => decide (.nat = t)
  | .fadd | .fsub | .fmul | .fdiv | .fndiv => decide (.fixedP = t)
  | .qxor => true

def checkSndType (op : QOp) (t : BType) : Bool :=
  match op with
  | .nadd | .nsub | .nmul | .ndiv | .nmod | .nfac | .fdiv => decide (.nat = t)
  | .fadd | .fsub | .fmul | .fndiv => decide (.fixedP = t)
  | .qxor => true

def checkTrdType (op : QOp) (t : BType) : Bool :=
  match op with
  | .nadd | .nsub | .nmul | .ndiv | .nmod | .nfac | .fdiv | .fndiv => decide (.nat = t)
  | .fadd | .fsub | .fmul => decide (.fixedP = t)
  | .qxor => true

def checkXorType (op : QOp) (left right : BType) : Bool :=
  if op = .qxor then decide (left = right) else true

def isCUnary : QOp → Bool
  | .nadd | .nsub | .qxor | .nfac | .fdiv | .fadd | .fsub => true
  | _ => false

def isQUnary : QOp → Bool
  | .nadd | .nsub | .qxor | .fadd | .fsub => true
  | _ => false

def isUnary (a : AType) (op : QOp) : Bool :=
  if a = .c then isCUnary op else isQUnary op

def isBin : QOp → Bool
  | .nadd | .nsub | .nmul | .fadd | .fsub | .fmul | .ndiv | .nmod | .fndiv => true
  | _ => false

def getUnaryType (op : QOp) (t : BType) : BType :=
  match op with | .fdiv => .nat | _ => t

def subAType (left right : AType) : Bool := if left = .c then true else decide (right = .q)

def subType (left right : AType × BType) : Bool :=
  decide (left.2 = right.2) && subAType left.1 right.1

def oppAType (a : AType) : AType := if a = .c then .q else .c

def typeQExp (functions : FEnv) (env : BEnv) (mode : AType) : QExp → Option BEnv
  | .skip => some env
  | .init x v => do
      let _ ← getVar x
      let tx ← typeFactor env x
      let tv ← typeFactor env v
      if subType tv tx && subAType mode tx.1 then some env else none
  | .rotate x => do
      let _ ← getVar x
      let _ ← typeFactor env x
      if mode = .c then some env else none
  | .unary x op y => do
      let _ ← getVar x
      let tx ← typeFactor env x
      let ty ← typeFactor env y
      if isUnary tx.1 op && checkFstType op tx.2 && checkSndType op ty.2 &&
          subAType ty.1 tx.1 && subAType mode tx.1 && checkXorType op tx.2 ty.2
      then some env else none
  | .binary x op y z => do
      let _ ← getVar x
      let tx ← typeFactor env x
      let ty ← typeFactor env y
      let tz ← typeFactor env z
      if isBin op && checkFstType op tx.2 && checkSndType op ty.2 &&
          checkTrdType op tz.2 && subType ty tx && subAType mode tx.1
      then some env else none
  | .call x f args => do
      let info ← FMap.find f functions
      let _ ← typeFactorsFull env info.args args
      let tr ← typeFactor info.env info.result
      let _ ← getVar x
      let tx ← typeFactor env x
      if subType tr tx && subAType mode tx.1 then some env else none
  | .ite ce yes no => do
      let tc ← typeCExp env ce
      let _ ← typeQExp functions env (oppAType tc.1) yes
      typeQExp functions env (oppAType tc.1) no
  | .seq first second => do
      let env' ← typeQExp functions env mode first
      typeQExp functions env' mode second
  | .for x n body => do
      match ← FMap.find (.l x) env with
      | .nor .c .nat =>
          let _ ← typeFactorFull env .c .nat n
          if freshLoopC x body then typeQExp functions env mode body else none
      | _ => none
  | .inv _ => none

def typeFuns (globalEnv : BEnv) (functions : FEnv) : List Function → Option FEnv
  | [] => some functions
  | f :: fs => do
      let env ← genEnvL f.args globalEnv
      let env ← genEnv f.locals env
      let checked ← typeQExp functions env .c f.body
      let returned ← getVar f.result
      let _ ← FMap.find returned checked
      typeFuns globalEnv (FMap.add f.name ⟨f.args, f.locals, f.body, env, f.result⟩ functions) fs

def typeProg (p : Prog) : Option FEnv := do
  let env ← genGEnv p.globals
  let functions ← typeFuns env FMap.empty p.functions
  let info ← FMap.find p.main functions
  let _ ← FMap.find (.g p.result) env
  let _ ← typeFactor info.env info.result
  some functions

@[simp] theorem meetAType_comm (a b : AType) : meetAType a b = meetAType b a := by
  cases a <;> cases b <;> rfl

@[simp] theorem oppAType_oppAType (a : AType) : oppAType (oppAType a) = a := by
  cases a <;> rfl

/-- A successful exact type test both identifies the output and witnesses inference. -/
theorem typFactorFull_eq_some_iff (env : BEnv) (a : AType) (b : BType) (f : Factor)
    (t : AType × BType) :
    typFactorFull env a b f = some t ↔ typFactor env f = some t ∧ t = (a, b) := by
  rcases t with ⟨ta, tb⟩
  unfold typFactorFull
  cases h : typFactor env f with
  | none => simp
  | some ty =>
      rcases ty with ⟨a', b'⟩
      by_cases ha : a = a' <;> by_cases hb : b' = b <;> simp_all <;> grind

theorem typeFactorFull_eq_some_iff (env : BEnv) (a : AType) (b : BType) (f : CFac)
    (t : AType × BType) :
    typeFactorFull env a b f = some t ↔ typeFactor env f = some t ∧ t = (a, b) := by
  rcases t with ⟨ta, tb⟩
  unfold typeFactorFull
  cases h : typeFactor env f with
  | none => simp
  | some ty =>
      rcases ty with ⟨a', b'⟩
      by_cases ha : a = a' <;> by_cases hb : b' = b <;> simp_all <;> grind

/-- Argument checking enforces equal arity, unlike source store initialization. -/
theorem typeFactorsFull_length (env result : BEnv) (formals : List (AType × BType × Nat))
    (actuals : List CFac) (h : typeFactorsFull env formals actuals = some result) :
    formals.length = actuals.length := by
  induction formals generalizing actuals with
  | nil => cases actuals <;> simp_all [typeFactorsFull]
  | cons formal rest ih =>
      rcases formal with ⟨a, b, x⟩
      cases actuals with
      | nil => simp [typeFactorsFull] at h
      | cons f fs =>
          simp only [typeFactorsFull] at h
          cases ht : typeFactorFull env a b f <;> simp [ht] at h
          exact congrArg Nat.succ (ih fs h)

/-- Accepted statements preserve the type environment exactly. -/
theorem typeQExp_preserves_env (functions : FEnv) (e : QExp) (env result : BEnv)
    (mode : AType) (h : typeQExp functions env mode e = some result) : result = env := by
  induction e generalizing env result mode with
  | skip => simpa [typeQExp] using h.symm
  | inv x => simp [typeQExp] at h
  | init x v | rotate x | unary x op y | binary x op y z | call x f args =>
      simp only [typeQExp, bind, Option.bind_eq_some_iff] at h
      repeat obtain ⟨_, _, h⟩ := h
      split at h <;> simp_all
  | ite ce yes no ihYes ihNo =>
      simp only [typeQExp] at h
      cases ht : typeCExp env ce with
      | none => simp [ht] at h
      | some tc =>
          cases hy : typeQExp functions env (oppAType tc.1) yes with
          | none => simp [ht, hy] at h
          | some checked => exact ihNo env result (oppAType tc.1) (by simpa [ht, hy] using h)
  | seq first second ihFirst ihSecond =>
      simp only [typeQExp] at h
      cases hf : typeQExp functions env mode first with
      | none => simp [hf] at h
      | some checked =>
          have hc := ihFirst env checked mode hf
          subst checked
          exact ihSecond env result mode (by simpa [hf] using h)
  | «for» x bound body ih =>
      simp only [typeQExp] at h
      cases hv : FMap.find (.l x) env with
      | none => simp [hv] at h
      | some t =>
          cases t with
          | array a b n => simp [hv] at h
          | nor a b =>
              cases a <;> cases b <;> simp [hv] at h
              cases hb : typeFactorFull env .c .nat bound with
              | none => simp [hb] at h
              | some tb =>
                  by_cases hf : freshLoopC x body = true
                  · exact ih env result mode (by simpa [hb, hf] using h)
                  · simp [hb, hf] at h

end VQO.OQIMP
