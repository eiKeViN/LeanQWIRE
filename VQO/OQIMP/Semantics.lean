/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Evaluation

/-! # Independent OQIMP history semantics

`SemQExp true` retains the literal upstream `sem_qexp_bin_some` rule: its
second operand premise reads `y` again, and its alias test applies to both
modes. `SemQExp false` changes just that premise to `z`. No theorem equates
these relations. `evalQExp` is an independent fuelled reference interpreter
for the latter; `evalSourceQExp` selects the literal rule. Fuel exhaustion is
`none`, never a semantic `.error`. Loops increment their local variable and
restore its history, as the source semantics specifies.
-/

@[expose] public section
namespace VQO.OQIMP

mutual
inductive SemQExp (literalBinary : Bool) : (QVar → Nat) → FEnv → BEnv →
    Nat → Store → QExp → Value Store → Prop where
  | skip (r) : SemQExp literalBinary smap fv bv size r .skip (.value r)
  | rotateError (r x) (h : evalVar smap size r x = some .error) :
      SemQExp literalBinary smap fv bv size r (.rotate x) .error
  | rotateSome (r t x xn v vs)
      (hx : evalVar smap size r x = some (.value xn))
      (hr : FMap.find xn r = some (v :: vs)) (ht : FMap.find xn.1 bv = some t) :
      SemQExp literalBinary smap fv bv size r (.rotate x)
        (.value (FMap.add xn (lRotate v (getSize size (getCT t)) :: v :: vs) r))
  | initError1 (r x y) (h : evalVar smap size r x = some .error) :
      SemQExp literalBinary smap fv bv size r (.init x y) .error
  | initError2 (r x y) (h : semCFac smap size r y = some .error) :
      SemQExp literalBinary smap fv bv size r (.init x y) .error
  | initError3 (r x y) (h : qvarEqEval smap size r x y = some .error) :
      SemQExp literalBinary smap fv bv size r (.init x y) .error
  | initError4 (r x y t) (ht : typeFactor bv x = some (.q, t))
      (h : qvarEqEval smap size r x y = some (.value true)) :
      SemQExp literalBinary smap fv bv size r (.init x y) .error
  | initSome (r t x y xn v vs val)
      (ha : ∀ t, typeFactor bv x = some (.q, t) → qvarEqEval smap size r x y = some (.value false))
      (hx : evalVar smap size r x = some (.value xn))
      (hr : FMap.find xn r = some (v :: vs)) (ht : FMap.find xn.1 bv = some t)
      (hy : semCFac smap size r y = some (.value val)) :
      SemQExp literalBinary smap fv bv size r (.init x y)
        (.value (FMap.add xn (binXor v val (getSize size (getCT t)) :: v :: vs) r))
  | unaryError1 (r x op y) (h : evalVar smap size r x = some .error) :
      SemQExp literalBinary smap fv bv size r (.unary x op y) .error
  | unaryError2 (r x op y) (h : semCFac smap size r y = some .error) :
      SemQExp literalBinary smap fv bv size r (.unary x op y) .error
  | unaryError3 (r x op y) (h : qvarEqEval smap size r x y = some .error) :
      SemQExp literalBinary smap fv bv size r (.unary x op y) .error
  | unaryError4 (r x op y t) (ht : typeFactor bv x = some (.q, t))
      (h : qvarEqEval smap size r x y = some (.value true)) :
      SemQExp literalBinary smap fv bv size r (.unary x op y) .error
  | unarySome (r x op y t xn v vs val)
      (ha : ∀ t, typeFactor bv x = some (.q, t) → qvarEqEval smap size r x y = some (.value false))
      (hx : evalVar smap size r x = some (.value xn))
      (hr : FMap.find xn r = some (v :: vs)) (ht : typeFactor bv x = some t)
      (hy : semCFac smap size r y = some (.value val)) :
      SemQExp literalBinary smap fv bv size r (.unary x op y)
        (.value (FMap.add xn (applyUnary op size t.2 val v :: v :: vs) r))
  | binaryError1 (r x op y z) (h : evalVar smap size r x = some .error) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binaryError2 (r x op y z) (h : semCFac smap size r y = some .error) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binaryError3 (r x op y z) (h : semCFac smap size r z = some .error) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binaryError4 (r x op y z) (h : qvarEqEval smap size r x y = some .error) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binaryError5 (r x op y z) (h : qvarEqEval smap size r x z = some .error) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binaryError6 (r x op y z t) (ht : typeFactor bv x = some (.q, t))
      (h : qvarEqEval smap size r x y = some (.value true)) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binaryError7 (r x op y z t) (ht : typeFactor bv x = some (.q, t))
      (h : qvarEqEval smap size r x z = some (.value true)) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z) .error
  | binarySome (r x op y z t xn v vs yv zv)
      (ha : ∀ t, typeFactor bv x = some t →
        qvarEqEval smap size r x y = some (.value false) ∧
        qvarEqEval smap size r x z = some (.value false))
      (hx : evalVar smap size r x = some (.value xn))
      (hr : FMap.find xn r = some (v :: vs)) (ht : typeFactor bv x = some t)
      (hy : semCFac smap size r y = some (.value yv))
      (hz : semCFac smap size r (if literalBinary then y else z) = some (.value zv)) :
      SemQExp literalBinary smap fv bv size r (.binary x op y z)
        (.value (FMap.add xn (applyBin op size t.2 v yv zv :: v :: vs) r))
  | invError (r x) (h : evalVar smap size r x = some .error) :
      SemQExp literalBinary smap fv bv size r (.inv x) .error
  | invSome (r x xn v vs) (hx : evalVar smap size r x = some (.value xn))
      (hr : FMap.find xn r = some (v :: vs)) :
      SemQExp literalBinary smap fv bv size r (.inv x) (.value (FMap.add xn vs r))
  | ifError (r c e₁ e₂) (h : semCExp smap bv size r c = some .error) :
      SemQExp literalBinary smap fv bv size r (.ite c e₁ e₂) .error
  | ifTrue (r c e₁ e₂ out) (h : semCExp smap bv size r c = some (.value true))
      (he : SemQExp literalBinary smap fv bv size r e₁ out) :
      SemQExp literalBinary smap fv bv size r (.ite c e₁ e₂) out
  | ifFalse (r c e₁ e₂ out) (h : semCExp smap bv size r c = some (.value false))
      (he : SemQExp literalBinary smap fv bv size r e₂ out) :
      SemQExp literalBinary smap fv bv size r (.ite c e₁ e₂) out
  | callError1 (r x f args info) (hf : FMap.find f fv = some info)
      (ha : semCFacs smap size r args = some .error) :
      SemQExp literalBinary smap fv bv size r (.call x f args) .error
  | callError2 (r x f args info vals r₁ r₂ r₃)
      (hf : FMap.find f fv = some info) (ha : semCFacs smap size r args = some (.value vals))
      (h₁ : initStoreArgs r info.args vals = some r₁) (h₂ : initStore r₁ info.locals = some r₂)
      (he : SemQExp literalBinary (genSMapL info.locals (genSMapArgs info.args smap)) fv info.env size r₂ info.body (.value r₃))
      (hr : evalVar (genSMapL info.locals (genSMapArgs info.args smap)) size r₃ info.result = some .error) :
      SemQExp literalBinary smap fv bv size r (.call x f args) .error
  | callError3 (r x f args) (hx : evalVar smap size r x = some .error) :
      SemQExp literalBinary smap fv bv size r (.call x f args) .error
  | callError4 (r x f args info vals r₁ r₂)
      (hf : FMap.find f fv = some info) (ha : semCFacs smap size r args = some (.value vals))
      (h₁ : initStoreArgs r info.args vals = some r₁) (h₂ : initStore r₁ info.locals = some r₂)
      (he : SemQExp literalBinary (genSMapL info.locals (genSMapArgs info.args smap)) fv info.env size r₂ info.body .error) :
      SemQExp literalBinary smap fv bv size r (.call x f args) .error
  | callSome (r x f args info vals r₁ r₂ r₃ xn rv vs)
      (hf : FMap.find f fv = some info) (ha : semCFacs smap size r args = some (.value vals))
      (h₁ : initStoreArgs r info.args vals = some r₁) (h₂ : initStore r₁ info.locals = some r₂)
      (hx : evalVar smap size r x = some (.value xn))
      (he : SemQExp literalBinary (genSMapL info.locals (genSMapArgs info.args smap)) fv info.env size r₂ info.body (.value r₃))
      (hr : semCFac (genSMapL info.locals (genSMapArgs info.args smap)) size r₃ info.result = some (.value rv))
      (hs : FMap.find xn r = some vs) :
      SemQExp literalBinary smap fv bv size r (.call x f args) (.value (FMap.add xn (rv :: vs) r))
  | seqError (r e₁ e₂) (h : SemQExp literalBinary smap fv bv size r e₁ .error) :
      SemQExp literalBinary smap fv bv size r (.seq e₁ e₂) .error
  | seqSome (r e₁ e₂ r' out) (h₁ : SemQExp literalBinary smap fv bv size r e₁ (.value r'))
      (h₂ : SemQExp literalBinary smap fv bv size r' e₂ out) :
      SemQExp literalBinary smap fv bv size r (.seq e₁ e₂) out
  | forError1 (r x n e) (hn : semCFac smap size r n = some .error) :
      SemQExp literalBinary smap fv bv size r (.for x n e) .error
  | forError2 (r x n e nv vs) (hn : semCFac smap size r n = some (.value nv))
      (hx : FMap.find (.l x, 0) r = some vs)
      (he : SemFor literalBinary smap fv bv size (FMap.add (.l x, 0) (natToBits 0 :: vs) r) e x (bitsToNat nv size) .error) :
      SemQExp literalBinary smap fv bv size r (.for x n e) .error
  | forSome (r x n e nv vs r' v' vs') (hn : semCFac smap size r n = some (.value nv))
      (hx : FMap.find (.l x, 0) r = some vs)
      (he : SemFor literalBinary smap fv bv size (FMap.add (.l x, 0) (natToBits 0 :: vs) r) e x (bitsToNat nv size) (.value r'))
      (hr : FMap.find (.l x, 0) r' = some (v' :: vs')) :
      SemQExp literalBinary smap fv bv size r (.for x n e) (.value (FMap.add (.l x, 0) vs' r'))

inductive SemFor (literalBinary : Bool) : (QVar → Nat) → FEnv → BEnv →
    Nat → Store → QExp → Nat → Nat → Value Store → Prop where
  | empty (r x e) : SemFor literalBinary smap fv bv size r e x 0 (.value r)
  | error1 (r x n e) (h : SemQExp literalBinary smap fv bv size r e .error) :
      SemFor literalBinary smap fv bv size r e x (n + 1) .error
  | error2 (r x n e r' v vs) (he : SemQExp literalBinary smap fv bv size r e (.value r'))
      (hx : FMap.find (.l x, 0) r' = some (v :: vs))
      (hr : SemFor literalBinary smap fv bv size
        (FMap.add (.l x, 0) (natToBits (bitsToNat v size + 1) :: vs) r') e x n .error) :
      SemFor literalBinary smap fv bv size r e x (n + 1) .error
  | some (r x n e r' v vs r'') (he : SemQExp literalBinary smap fv bv size r e (.value r'))
      (hx : FMap.find (.l x, 0) r' = some (v :: vs))
      (hr : SemFor literalBinary smap fv bv size
        (FMap.add (.l x, 0) (natToBits (bitsToNat v size + 1) :: vs) r') e x n (.value r'')) :
      SemFor literalBinary smap fv bv size r e x (n + 1) (.value r'')
end

abbrev SourceSemQExp := SemQExp true
abbrev ReferenceSemQExp := SemQExp false

/-- Bind a semantic result while preserving the outer lookup/fuel failure. -/
def bindResult (r : Option (Value α)) (f : α → Option (Value β)) : Option (Value β) := do
  let v ← r
  match v with
  | .error => pure .error
  | .value a => f a

theorem bindResult_eq_some {r : Option (Value α)} {f : α → Option (Value β)} {out : Value β} :
    bindResult r f = some out ↔
      (r = some .error ∧ out = .error) ∨ ∃ a, r = some (.value a) ∧ f a = some out := by
  cases r with
  | none => simp [bindResult]
  | some v => cases v <;> simp [bindResult, eq_comm]

/-- The source checks aliasing in Q mode for unary updates, in both modes for binary updates. -/
def aliasGuard (quantumOnly : Bool) (smap : QVar → Nat) (bv : BEnv) (size : Nat)
    (r : Store) (x y : CFac) : Option (Value Unit) := do
  let t ← typeFactor bv x
  if quantumOnly ∧ t.1 = .c then pure (.value ()) else
    bindResult (qvarEqEval smap size r x y) fun same =>
      if same then (if t.1 = .q then pure .error else none) else pure (.value ())

theorem aliasGuard_quantum_success
    (h : aliasGuard true smap bv size r x y = some (.value ())) :
    ∀ t, typeFactor bv x = some (.q, t) → qvarEqEval smap size r x y = some (.value false) := by
  intro t ht
  simp [aliasGuard, ht, bindResult] at h
  cases e : qvarEqEval smap size r x y with
  | none => simp [e] at h
  | some v => cases v with
    | error => simp [e] at h
    | value b => cases b <;> simp_all

theorem aliasGuard_binary_success
    (h : aliasGuard false smap bv size r x y = some (.value ())) :
    qvarEqEval smap size r x y = some (.value false) := by
  cases ht : typeFactor bv x with
  | none => simp [aliasGuard, ht] at h
  | some t =>
    cases e : qvarEqEval smap size r x y with
    | none => simp [aliasGuard, ht, bindResult, e] at h
    | some v => cases v with
      | error => simp [aliasGuard, ht, bindResult, e] at h
      | value b =>
        cases b
        · rfl
        · simp [aliasGuard, ht, bindResult, e] at h

theorem aliasGuard_error
    (h : aliasGuard quantumOnly smap bv size r x y = some .error) :
    qvarEqEval smap size r x y = some .error ∨
      ∃ t, typeFactor bv x = some (.q, t) ∧ qvarEqEval smap size r x y = some (.value true) := by
  cases ht : typeFactor bv x with
  | none => simp [aliasGuard, ht] at h
  | some t =>
    obtain ⟨a, b⟩ := t
    cases a <;> cases quantumOnly <;>
      cases he : qvarEqEval smap size r x y with
    | none => simp [aliasGuard, ht, bindResult, he] at h
    | some v => cases v with
      | error => exact Or.inl rfl
      | value c => cases c <;> simp_all [aliasGuard, bindResult]

/-- Evaluate an atomic statement; compound statements have no atomic result. -/
def evalAtomic (literalBinary : Bool) (smap : QVar → Nat) (_fv : FEnv) (bv : BEnv)
    (size : Nat) (r : Store) (e : QExp) : Option (Value Store) :=
  match e with
  | .skip => some (.value r)
  | .inv x => bindResult (evalVar smap size r x) fun xn => do
      let hist ← FMap.find xn r
      match hist with
      | [] => none
      | _ :: vs => pure (.value (FMap.add xn vs r))
  | .rotate x => bindResult (evalVar smap size r x) fun xn => do
      let hist ← FMap.find xn r
      let t ← FMap.find xn.1 bv
      match hist with
      | [] => none
      | v :: vs => pure (.value (FMap.add xn (lRotate v (getSize size (getCT t)) :: v :: vs) r))
  | .init x y => bindResult (evalVar smap size r x) fun xn =>
      bindResult (semCFac smap size r y) fun val =>
        bindResult (aliasGuard true smap bv size r x y) fun _ => do
          let hist ← FMap.find xn r
          let t ← FMap.find xn.1 bv
          match hist with
          | [] => none
          | v :: vs => pure (.value (FMap.add xn (binXor v val (getSize size (getCT t)) :: v :: vs) r))
  | .unary x op y => bindResult (evalVar smap size r x) fun xn =>
      bindResult (semCFac smap size r y) fun val =>
        bindResult (aliasGuard true smap bv size r x y) fun _ => do
          let hist ← FMap.find xn r
          let t ← typeFactor bv x
          match hist with
          | [] => none
          | v :: vs => pure (.value (FMap.add xn (applyUnary op size t.2 val v :: v :: vs) r))
  | .binary x op y z => bindResult (evalVar smap size r x) fun xn =>
      bindResult (semCFac smap size r y) fun yv =>
        bindResult (semCFac smap size r (if literalBinary then y else z)) fun zv =>
          bindResult (aliasGuard false smap bv size r x y) fun _ =>
            bindResult (aliasGuard false smap bv size r x z) fun _ => do
              let hist ← FMap.find xn r
              let t ← typeFactor bv x
              match hist with
              | [] => none
              | v :: vs => pure (.value (FMap.add xn (applyBin op size t.2 v yv zv :: v :: vs) r))
  | _ => none

/-- The executable atomic evaluator derives the corresponding literal/reference rules. -/
theorem evalAtomic_sound {lit : Bool} {smap : QVar → Nat} {fv : FEnv} {bv : BEnv}
    {size : Nat} {r : Store} {e : QExp} {out : Value Store}
    (h : evalAtomic lit smap fv bv size r e = some out) :
    SemQExp lit smap fv bv size r e out := by
  cases e with
  | skip => simp [evalAtomic] at h; cases h; exact .skip r
  | inv x =>
    rcases bindResult_eq_some.mp h with ⟨hx, rfl⟩ | ⟨xn, hx, h⟩
    · exact .invError r x hx
    · cases hr : FMap.find xn r with
      | none => simp [hr] at h
      | some hist => cases hist with
        | nil => simp [hr] at h
        | cons v vs =>
          simp [hr] at h; cases h
          exact .invSome r x xn v vs hx hr
  | rotate x =>
    rcases bindResult_eq_some.mp h with ⟨hx, rfl⟩ | ⟨xn, hx, h⟩
    · exact .rotateError r x hx
    · cases hr : FMap.find xn r with
      | none => simp [hr] at h
      | some hist =>
        cases ht : FMap.find xn.1 bv with
        | none => simp [hr, ht] at h
        | some t => cases hist with
          | nil => simp [hr, ht] at h
          | cons v vs =>
            simp [hr, ht] at h; cases h
            exact .rotateSome r t x xn v vs hx hr ht
  | init x y =>
    rcases bindResult_eq_some.mp h with ⟨hx, rfl⟩ | ⟨xn, hx, h⟩
    · exact .initError1 r x y hx
    · rcases bindResult_eq_some.mp h with ⟨hy, rfl⟩ | ⟨val, hy, h⟩
      · exact .initError2 r x y hy
      · rcases bindResult_eq_some.mp h with ⟨ha, rfl⟩ | ⟨u, ha, h⟩
        · rcases aliasGuard_error ha with he | ⟨t, ht, he⟩
          · exact .initError3 r x y he
          · exact .initError4 r x y t ht he
        · cases u
          cases hr : FMap.find xn r with
          | none => simp [hr] at h
          | some hist =>
            cases ht : FMap.find xn.1 bv with
            | none => simp [hr, ht] at h
            | some t => cases hist with
              | nil => simp [hr, ht] at h
              | cons v vs =>
                simp [hr, ht] at h; cases h
                exact .initSome r t x y xn v vs val (aliasGuard_quantum_success ha) hx hr ht hy
  | unary x op y =>
    rcases bindResult_eq_some.mp h with ⟨hx, rfl⟩ | ⟨xn, hx, h⟩
    · exact .unaryError1 r x op y hx
    · rcases bindResult_eq_some.mp h with ⟨hy, rfl⟩ | ⟨val, hy, h⟩
      · exact .unaryError2 r x op y hy
      · rcases bindResult_eq_some.mp h with ⟨ha, rfl⟩ | ⟨u, ha, h⟩
        · rcases aliasGuard_error ha with he | ⟨t, ht, he⟩
          · exact .unaryError3 r x op y he
          · exact .unaryError4 r x op y t ht he
        · cases u
          cases hr : FMap.find xn r with
          | none => simp [hr] at h
          | some hist =>
            cases ht : typeFactor bv x with
            | none => simp [hr, ht] at h
            | some t => cases hist with
              | nil => simp [hr, ht] at h
              | cons v vs =>
                simp [hr, ht] at h; cases h
                exact .unarySome r x op y t xn v vs val (aliasGuard_quantum_success ha) hx hr ht hy
  | binary x op y z =>
    rcases bindResult_eq_some.mp h with ⟨hx, rfl⟩ | ⟨xn, hx, h⟩
    · exact .binaryError1 r x op y z hx
    · rcases bindResult_eq_some.mp h with ⟨hy, rfl⟩ | ⟨yv, hy, h⟩
      · exact .binaryError2 r x op y z hy
      · rcases bindResult_eq_some.mp h with ⟨hz, rfl⟩ | ⟨zv, hz, h⟩
        · cases lit
          · exact .binaryError3 r x op y z hz
          · exact .binaryError2 r x op y z hz
        · rcases bindResult_eq_some.mp h with ⟨ha, rfl⟩ | ⟨u, ha, h⟩
          · rcases aliasGuard_error ha with he | ⟨t, ht, he⟩
            · exact .binaryError4 r x op y z he
            · exact .binaryError6 r x op y z t ht he
          · cases u
            rcases bindResult_eq_some.mp h with ⟨hb, rfl⟩ | ⟨u, hb, h⟩
            · rcases aliasGuard_error hb with he | ⟨t, ht, he⟩
              · exact .binaryError5 r x op y z he
              · exact .binaryError7 r x op y z t ht he
            · cases u
              cases hr : FMap.find xn r with
              | none => simp [hr] at h
              | some hist =>
                cases ht : typeFactor bv x with
                | none => simp [hr, ht] at h
                | some t => cases hist with
                  | nil => simp [hr, ht] at h
                  | cons v vs =>
                    simp [hr, ht] at h; cases h
                    exact .binarySome r x op y z t xn v vs yv zv
                      (fun _ _ => ⟨aliasGuard_binary_success ha, aliasGuard_binary_success hb⟩) hx hr ht hy hz
  | call x f args => simp [evalAtomic] at h
  | ite c yes no => simp [evalAtomic] at h
  | «for» x n body => simp [evalAtomic] at h
  | seq first second => simp [evalAtomic] at h

mutual
/-- Each recursive statement/loop step consumes fuel. No fuel limit is a language error. -/
def evalQExpWith (literalBinary : Bool) : Nat → (QVar → Nat) → FEnv → BEnv → Nat → Store → QExp → Option (Value Store)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, smap, fv, bv, size, r, e =>
    match e with
    | .seq e₁ e₂ => bindResult (evalQExpWith literalBinary fuel smap fv bv size r e₁)
        fun r' => evalQExpWith literalBinary fuel smap fv bv size r' e₂
    | .ite c yes no => bindResult (semCExp smap bv size r c)
        fun b => evalQExpWith literalBinary fuel smap fv bv size r (if b then yes else no)
    | .for x n body => bindResult (semCFac smap size r n) fun nv => do
        let vs ← FMap.find (.l x, 0) r
        bindResult (evalForWith literalBinary fuel smap fv bv size
          (FMap.add (.l x, 0) (natToBits 0 :: vs) r) body x (bitsToNat nv size)) fun r' => do
            let hist ← FMap.find (.l x, 0) r'
            match hist with
            | [] => none
            | _ :: vs' => pure (.value (FMap.add (.l x, 0) vs' r'))
    | .call x f args => bindResult (evalVar smap size r x) fun xn => do
        let info ← FMap.find f fv
        bindResult (semCFacs smap size r args) fun vals => do
          let r₁ ← initStoreArgs r info.args vals
          let r₂ ← initStore r₁ info.locals
          let smap' := genSMapL info.locals (genSMapArgs info.args smap)
          bindResult (evalQExpWith literalBinary fuel smap' fv info.env size r₂ info.body) fun r₃ =>
            bindResult (evalVar smap' size r₃ info.result) fun _ =>
              bindResult (semCFac smap' size r₃ info.result) fun rv => do
                let vs ← FMap.find xn r
                pure (.value (FMap.add xn (rv :: vs) r))
    | e => evalAtomic literalBinary smap fv bv size r e

def evalForWith (literalBinary : Bool) : Nat → (QVar → Nat) → FEnv → BEnv → Nat → Store → QExp → Nat → Nat → Option (Value Store)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, smap, fv, bv, size, r, e, x, count =>
      match count with
      | 0 => some (.value r)
      | n + 1 => bindResult (evalQExpWith literalBinary fuel smap fv bv size r e) fun r' => do
          let hist ← FMap.find (.l x, 0) r'
          match hist with
          | [] => none
          | v :: vs =>
              evalForWith literalBinary fuel smap fv bv size
                (FMap.add (.l x, 0) (natToBits (bitsToNat v size + 1) :: vs) r') e x n
end

theorem evalQExpWith_evalForWith_sound (lit : Bool) (fuel : Nat) :
    (∀ smap fv bv size r e out,
      evalQExpWith lit fuel smap fv bv size r e = some out → SemQExp lit smap fv bv size r e out) ∧
    (∀ smap fv bv size r e x count out,
      evalForWith lit fuel smap fv bv size r e x count = some out → SemFor lit smap fv bv size r e x count out) := by
  induction fuel with
  | zero => constructor <;> intros <;> simp [evalQExpWith, evalForWith] at *
  | succ fuel ih =>
    constructor
    · intro smap fv bv size r e out h
      cases e with
      | seq first second =>
        rcases bindResult_eq_some.mp h with ⟨he, rfl⟩ | ⟨r', he, h⟩
        · exact .seqError r first second (ih.1 smap fv bv size r first .error he)
        · exact .seqSome r first second r' out (ih.1 smap fv bv size r first (.value r') he)
            (ih.1 smap fv bv size r' second out h)
      | ite c yes no =>
        rcases bindResult_eq_some.mp h with ⟨hc, rfl⟩ | ⟨b, hc, h⟩
        · exact .ifError r c yes no hc
        · cases b
          · exact .ifFalse r c yes no out hc (ih.1 smap fv bv size r no out h)
          · exact .ifTrue r c yes no out hc (ih.1 smap fv bv size r yes out h)
      | «for» x n body =>
        rcases bindResult_eq_some.mp h with ⟨hn, rfl⟩ | ⟨nv, hn, h⟩
        · exact .forError1 r x n body hn
        · cases hx : FMap.find (.l x, 0) r with
          | none => simp [hx] at h
          | some vs =>
            simp only [hx] at h
            rcases bindResult_eq_some.mp h with ⟨he, rfl⟩ | ⟨r', he, h⟩
            · exact .forError2 r x n body nv vs hn hx
                (ih.2 smap fv bv size _ body x _ .error he)
            · cases hr : FMap.find (.l x, 0) r' with
              | none => simp [hr] at h
              | some hist => cases hist with
                | nil => simp [hr] at h
                | cons v' vs' =>
                  simp [hr] at h; cases h
                  exact .forSome r x n body nv vs r' v' vs' hn hx
                    (ih.2 smap fv bv size _ body x _ (.value r') he) hr
      | call x f args =>
        rcases bindResult_eq_some.mp h with ⟨hx, rfl⟩ | ⟨xn, hx, h⟩
        · exact .callError3 r x f args hx
        · cases hf : FMap.find f fv with
          | none => simp [hf] at h
          | some info =>
            simp only [hf] at h
            rcases bindResult_eq_some.mp h with ⟨ha, rfl⟩ | ⟨vals, ha, h⟩
            · exact .callError1 r x f args info hf ha
            · cases h₁ : initStoreArgs r info.args vals with
              | none => simp [h₁] at h
              | some r₁ =>
                cases h₂ : initStore r₁ info.locals with
                | none => simp [h₁, h₂] at h
                | some r₂ =>
                  simp [h₁, h₂] at h
                  rcases bindResult_eq_some.mp h with ⟨he, rfl⟩ | ⟨r₃, he, h⟩
                  · exact .callError4 r x f args info vals r₁ r₂ hf ha h₁ h₂
                      (ih.1 _ fv info.env size r₂ info.body .error he)
                  · rcases bindResult_eq_some.mp h with ⟨hr, rfl⟩ | ⟨rxn, hr, h⟩
                    · exact .callError2 r x f args info vals r₁ r₂ r₃ hf ha h₁ h₂
                        (ih.1 _ fv info.env size r₂ info.body (.value r₃) he) hr
                    · rcases bindResult_eq_some.mp h with ⟨hv, rfl⟩ | ⟨rv, hv, h⟩
                      · have bad := semCFac_error_evalVar _ size r₃ info.result hv
                        rw [hr] at bad
                        cases bad
                      · cases hs : FMap.find xn r with
                        | none => simp [hs] at h
                        | some vs =>
                          simp [hs] at h; cases h
                          exact .callSome r x f args info vals r₁ r₂ r₃ xn rv vs hf ha h₁ h₂ hx
                            (ih.1 _ fv info.env size r₂ info.body (.value r₃) he) hv hs
      | inv x => exact evalAtomic_sound h
      | skip => exact evalAtomic_sound h
      | init x y => exact evalAtomic_sound h
      | rotate x => exact evalAtomic_sound h
      | unary x op y => exact evalAtomic_sound h
      | binary x op y z => exact evalAtomic_sound h
    · intro smap fv bv size r e x count out h
      cases count with
      | zero => simp [evalForWith] at h; cases h; exact .empty r x e
      | succ n =>
        rcases bindResult_eq_some.mp h with ⟨he, rfl⟩ | ⟨r', he, h⟩
        · exact .error1 r x n e (ih.1 smap fv bv size r e .error he)
        · cases hx : FMap.find (.l x, 0) r' with
          | none => simp [hx] at h
          | some hist => cases hist with
            | nil => simp [hx] at h
            | cons v vs =>
              simp only [hx] at h
              cases out with
              | error =>
                  exact .error2 r x n e r' v vs (ih.1 smap fv bv size r e (.value r') he) hx
                    (ih.2 smap fv bv size _ e x n .error h)
              | value r'' =>
                  exact .some r x n e r' v vs r'' (ih.1 smap fv bv size r e (.value r') he) hx
                    (ih.2 smap fv bv size _ e x n (.value r'') h)

/-- Every completed reference execution has a derivation in the corrected relation. -/
theorem evalQExpWith_sound (lit : Bool) (fuel : Nat)
    (h : evalQExpWith lit fuel smap fv bv size r e = some out) :
    SemQExp lit smap fv bv size r e out :=
  (evalQExpWith_evalForWith_sound lit fuel).1 smap fv bv size r e out h

def evalQExp := evalQExpWith false
def evalSourceQExp := evalQExpWith true

theorem evalQExp_sound (fuel : Nat)
    (h : evalQExp fuel smap fv bv size r e = some out) :
    ReferenceSemQExp smap fv bv size r e out := evalQExpWith_sound false fuel h

theorem evalSourceQExp_sound (fuel : Nat)
    (h : evalSourceQExp fuel smap fv bv size r e = some out) :
    SourceSemQExp smap fv bv size r e out := evalQExpWith_sound true fuel h

/-- Literal `sem_prog`: declarations called global are nevertheless initialized with local tags upstream. -/
inductive SemProg (fv : FEnv) : Prog → Value Bits → Prop where
  | error1 (p info r r') (hf : FMap.find p.main fv = some info) (ha : info.args = [])
      (hi : initStore [] p.globals = some r) (hl : initStore r info.locals = some r')
      (he : SourceSemQExp (genSMapL info.locals (genSMapL p.globals (fun _ => 0)))
        fv info.env p.size r' info.body .error) : SemProg fv p .error
  | error2 (p info r r' r'') (hf : FMap.find p.main fv = some info) (ha : info.args = [])
      (hi : initStore [] p.globals = some r) (hl : initStore r info.locals = some r')
      (he : SourceSemQExp (genSMapL info.locals (genSMapL p.globals (fun _ => 0)))
        fv info.env p.size r' info.body (.value r''))
      (hr : evalVar (genSMapL info.locals (genSMapL p.globals (fun _ => 0)))
        p.size r'' info.result = some .error) : SemProg fv p .error
  | some (p info r r' r'' xn v vs) (hf : FMap.find p.main fv = some info) (ha : info.args = [])
      (hi : initStore [] p.globals = some r) (hl : initStore r info.locals = some r')
      (he : SourceSemQExp (genSMapL info.locals (genSMapL p.globals (fun _ => 0)))
        fv info.env p.size r' info.body (.value r''))
      (hr : evalVar (genSMapL info.locals (genSMapL p.globals (fun _ => 0)))
        p.size r'' info.result = some (.value xn)) (hs : FMap.find xn r'' = some (v :: vs)) :
      SemProg fv p (.value v)

/-- Literal source program setup, including the source's local tags for globals. -/
def evalProgWith (literalBinary : Bool) (fuel : Nat) (fv : FEnv) (p : Prog) : Option (Value Bits) := do
  let info ← FMap.find p.main fv
  if !info.args.isEmpty then none else do
    let r ← initStore [] p.globals
    let r' ← initStore r info.locals
    let smap := genSMapL info.locals (genSMapL p.globals (fun _ => 0))
    bindResult (evalQExpWith literalBinary fuel smap fv info.env p.size r' info.body) fun r'' =>
      bindResult (evalVar smap p.size r'' info.result) fun xn => do
        let hist ← FMap.find xn r''
        let v ← hist.head?
        pure (.value v)

def evalProg := evalProgWith false
def evalSourceProg := evalProgWith true

theorem evalSourceProg_sound (fuel : Nat) (fv : FEnv) (p : Prog) (out : Value Bits)
    (h : evalSourceProg fuel fv p = some out) : SemProg fv p out := by
  cases hf : FMap.find p.main fv with
  | none => simp [evalSourceProg, evalProgWith, hf] at h
  | some info =>
    cases ha : info.args with
    | cons a args => simp [evalSourceProg, evalProgWith, hf, ha] at h
    | nil =>
      cases hi : initStore [] p.globals with
      | none => simp [evalSourceProg, evalProgWith, hf, hi] at h
      | some r =>
        cases hl : initStore r info.locals with
        | none => simp [evalSourceProg, evalProgWith, hf, ha, hi, hl] at h
        | some r' =>
          simp [evalSourceProg, evalProgWith, hf, ha, hi, hl] at h
          rcases bindResult_eq_some.mp h with ⟨he, rfl⟩ | ⟨r'', he, h⟩
          · exact .error1 p info r r' hf ha hi hl (evalQExpWith_sound true fuel he)
          · rcases bindResult_eq_some.mp h with ⟨hr, rfl⟩ | ⟨xn, hr, h⟩
            · exact .error2 p info r r' r'' hf ha hi hl (evalQExpWith_sound true fuel he) hr
            · cases hs : FMap.find xn r'' with
              | none => simp [hs] at h
              | some hist => cases hist with
                | nil => simp [hs] at h
                | cons v vs =>
                  simp [hs] at h; cases h
                  exact .some p info r r' r'' xn v vs hf ha hi hl (evalQExpWith_sound true fuel he) hr hs

@[simp] theorem evalQExp_zero (smap : QVar → Nat) (fv : FEnv) (bv : BEnv) (size : Nat)
    (r : Store) (e : QExp) : evalQExp 0 smap fv bv size r e = none := rfl

@[simp] theorem evalQExp_skip (fuel : Nat) (smap : QVar → Nat) (fv : FEnv) (bv : BEnv)
    (size : Nat) (r : Store) : evalQExp (fuel + 1) smap fv bv size r .skip = some (.value r) := rfl

/-- Popping a pushed history restores every old entry, including its head. -/
theorem pop_push_history (r : Store) (x : QVar) (new old : Bits) (vs : List Bits) :
    evalAtomic lit smap fv bv size (FMap.add (x, 0) (new :: old :: vs) r)
      (.inv (.nor (.var x))) =
      some (.value (FMap.add (x, 0) (old :: vs) (FMap.add (x, 0) (new :: old :: vs) r))) := by
  simp [evalAtomic, bindResult, evalVar]

theorem pop_push_restores_lookup (r : Store) (x : QVar) (new old : Bits) (vs : List Bits) :
    FMap.find (x, 0)
      (FMap.add (x, 0) (old :: vs) (FMap.add (x, 0) (new :: old :: vs) r)) = some (old :: vs) := by
  simp

/-- Pushing and popping leave all observable histories unchanged. -/
theorem pop_push_restores_store (r : Store) (x : QVar) (new old : Bits) (vs : List Bits)
    (hr : FMap.find (x, 0) r = some (old :: vs)) (key : QVar × Nat) :
    FMap.find key (FMap.add (x, 0) (old :: vs) (FMap.add (x, 0) (new :: old :: vs) r)) =
      FMap.find key r := by
  by_cases hk : key = (x, 0)
  · simp [hk, hr]
  · simp [FMap.find_add_of_ne _ _ _ _ hk]

end VQO.OQIMP
