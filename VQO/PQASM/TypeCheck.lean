/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Typing
public import VQO.OQASM.TypeCheck

/-! # Complete executable inference for literal PQASM source typing -/

@[expose] public section
namespace VQO.PQASM
set_option backward.isDefEq.respectTransparency false
namespace OQExpr
variable {r : Nat} {sizes : Fin r → Nat}

/-- Infer the complete output mode environment, rejecting an invalid source rule. -/
def inferMode (env : ModeEnv r) : OQASM.Expr sizes → Option (ModeEnv r)
  | .skip => some env
  | .x p | .rz _ p | .rrz _ p =>
    if env p.1 = .nor then some env else none
  | .lshift reg | .rshift reg | .rev reg =>
    if env reg = .nor then some env else none
  | .sr q reg | .srr q reg =>
    match env reg with
    | .nor | .had _ => none
    | .phi b => if q < b then some env else none
  | .qft reg b =>
    if env reg = .nor ∧ b ≤ sizes reg then some (Function.update env reg (.phi b)) else none
  | .rqft reg b =>
    if env reg = .phi b ∧ b ≤ sizes reg then some (Function.update env reg .nor) else none
  | .cu p body =>
    if env p.1 = .nor ∧ p ∉ body.support ∧ body.Neutral then
      match inferMode env body with
      | none => none
      | some final => if final = env then some env else none
    else none
  | .seq first second =>
    match inferMode env first with
    | none => none
    | some middle => inferMode middle second

/-- Every successful executable inference supplies the actual source typing proof. -/
theorem inferMode_sound {env out : ModeEnv r} {e : OQASM.Expr sizes}
    (h : inferMode env e = some out) : OQTyped sizes env e out := by
  induction e generalizing env out with
  | skip =>
    simp only [inferMode, Option.some.injEq] at h
    subst out
    exact .skip env
  | x p =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .x ‹_›
  | rz q p =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .rz ‹_›
  | rrz q p =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .rrz ‹_›
  | lshift x =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .lshift ‹_›
  | rshift x =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .rshift ‹_›
  | rev x =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .rev ‹_›
  | sr q x =>
    cases hm : env x with
    | nor => simp [inferMode, hm] at h
    | had b => simp [inferMode, hm] at h
    | phi b =>
      simp only [inferMode, hm] at h
      split at h <;> cases h
      exact .sr hm ‹_›
  | srr q x =>
    cases hm : env x with
    | nor => simp [inferMode, hm] at h
    | had b => simp [inferMode, hm] at h
    | phi b =>
      simp only [inferMode, hm] at h
      split at h <;> cases h
      exact .srr hm ‹_›
  | qft x b =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .qft ‹_ ∧ _›.1 ‹_ ∧ _›.2
  | rqft x b =>
    simp only [inferMode] at h
    split at h <;> cases h
    exact .rqft ‹_ ∧ _›.1 ‹_ ∧ _›.2
  | cu p body ih =>
    simp only [inferMode] at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i final hi
        split at h
        · rename_i he
          cases h
          subst final
          exact .cu hc.1 hc.2.1 hc.2.2 (ih hi)
        · cases h
    · cases h
  | seq first second ihFirst ihSecond =>
    simp only [inferMode] at h
    split at h
    · cases h
    · rename_i middle hi
      exact .seq (ihFirst hi) (ihSecond h)

/-- The executable checker accepts every derivation of the source typing rules. -/
theorem inferMode_complete {env out : ModeEnv r} {e : OQASM.Expr sizes}
    (h : OQTyped sizes env e out) : inferMode env e = some out := by
  induction h with
  | skip => rfl
  | x hm | rz hm | rrz hm | lshift hm | rshift hm | rev hm => simp [inferMode, hm]
  | sr hm hb | srr hm hb => simp [inferMode, hm, hb]
  | qft hm hb | rqft hm hb => simp [inferMode, hm, hb]
  | cu hm hf hn _ ih => simp [inferMode, hm, hf, hn, ih]
  | seq _ _ ihFirst ihSecond => simp [inferMode, ihFirst, ihSecond]

theorem inferMode_eq_some_iff {env out : ModeEnv r} {e : OQASM.Expr sizes} :
    inferMode env e = some out ↔ OQTyped sizes env e out :=
  ⟨inferMode_sound, inferMode_complete⟩

/-- Rejection rules out every possible output typing environment. -/
theorem inferMode_eq_none_iff {env : ModeEnv r} {e : OQASM.Expr sizes} :
    inferMode env e = none ↔ ¬ ∃ out, OQTyped sizes env e out := by
  constructor
  · intro hn ⟨out, ht⟩
    have hsome := inferMode_complete ht
    rw [hn] at hsome
    cases hsome
  · intro h
    cases he : inferMode env e with
    | none => rfl
    | some out => exact False.elim (h ⟨out, inferMode_sound he⟩)

end OQExpr

namespace Expr
variable {r : Nat} {sizes : Fin r → Nat}

/-- Literal source inference. Special Had rotations are standalone PQASM nodes. -/
def inferMode (env : ModeEnv r) : Expr sizes → Option (ModeEnv r)
  | .oqasm e =>
    match e with
    | .rz _ p | .rrz _ p =>
      match env p.1 with
      | .had _ => some env
      | _ => OQExpr.inferMode env e
    | _ => OQExpr.inferMode env e
  | .h p =>
    match env p.1 with
    | .nor => if p.2.val = 0 then some (Function.update env p.1 (.had 0)) else none
    | .had b => if p.2.val = b + 1 then
        some (Function.update env p.1 (.had (b + 1))) else none
    | .phi _ => none
  | .seq a b => (inferMode env a).bind fun middle => inferMode middle b

theorem inferMode_sound {env out : ModeEnv r} {e : Expr sizes}
    (h : inferMode env e = some out) : Typed sizes env e out := by
  induction e generalizing env out with
  | oqasm e =>
    cases e <;> try exact .oqasm (OQExpr.inferMode_sound h)
    case rz q p =>
      cases hm : env p.1 with
      | nor => exact .oqasm (OQExpr.inferMode_sound (by simpa [inferMode, hm] using h))
      | phi b => exact .oqasm (OQExpr.inferMode_sound (by simpa [inferMode, hm] using h))
      | had b =>
        simp only [inferMode, hm, Option.some.injEq] at h
        subst out
        exact .rz_had hm
    case rrz q p =>
      cases hm : env p.1 with
      | nor => exact .oqasm (OQExpr.inferMode_sound (by simpa [inferMode, hm] using h))
      | phi b => exact .oqasm (OQExpr.inferMode_sound (by simpa [inferMode, hm] using h))
      | had b =>
        simp only [inferMode, hm, Option.some.injEq] at h
        subst out
        exact .rrz_had hm
  | h p =>
    cases hm : env p.1 with
    | nor =>
      simp only [inferMode, hm] at h
      split at h <;> cases h
      exact .h_nor hm ‹_›
    | phi b => simp [inferMode, hm] at h
    | had b =>
      simp only [inferMode, hm] at h
      split at h <;> cases h
      exact .h_had hm ‹_›
  | seq a b iha ihb =>
    simp only [inferMode] at h
    cases hi : inferMode env a with
    | none => simp [hi] at h
    | some middle =>
      simp only [hi, Option.bind_some] at h
      exact .seq (iha hi) (ihb h)

theorem inferMode_oqasm {env out : ModeEnv r} {e : OQASM.Expr sizes}
    (h : OQTyped sizes env e out) : inferMode env (.oqasm e) = some out := by
  have hi := OQExpr.inferMode_complete h
  cases e <;> try exact hi
  case rz q p =>
    cases h with | rz hm => simp [inferMode, OQExpr.inferMode, hm]
  case rrz q p =>
    cases h with | rrz hm => simp [inferMode, OQExpr.inferMode, hm]

theorem inferMode_complete {env out : ModeEnv r} {e : Expr sizes}
    (h : Typed sizes env e out) : inferMode env e = some out := by
  induction h with
  | oqasm h => exact inferMode_oqasm h
  | rz_had hm | rrz_had hm => simp [inferMode, hm]
  | h_nor hm hi => simp [inferMode, hm, hi]
  | h_had hm hi => simp [inferMode, hm, hi]
  | seq _ _ iha ihb => simp [inferMode, iha, ihb]

theorem inferMode_eq_some_iff {env out : ModeEnv r} {e : Expr sizes} :
    inferMode env e = some out ↔ Typed sizes env e out :=
  ⟨inferMode_sound, inferMode_complete⟩

theorem inferMode_eq_none_iff {env : ModeEnv r} {e : Expr sizes} :
    inferMode env e = none ↔ ¬ ∃ out, Typed sizes env e out := by
  constructor
  · intro hn ⟨out, ht⟩
    have hh := inferMode_complete ht
    rw [hn] at hh
    cases hh
  · intro hn
    cases hh : inferMode env e with
    | none => rfl
    | some out => exact False.elim (hn ⟨out, inferMode_sound hh⟩)

instance wellFormedDecidable : (e : Expr sizes) → Decidable e.WellFormed
  | .oqasm e => inferInstanceAs (Decidable e.WellFormed)
  | .h _ => isTrue trivial
  | .seq a b =>
    haveI := wellFormedDecidable a
    haveI := wellFormedDecidable b
    inferInstanceAs (Decidable (a.WellFormed ∧ b.WellFormed))

instance preciseDecidable (k : Nat) : (e : Expr sizes) → Decidable (e.Precise k)
  | .oqasm e => inferInstanceAs (Decidable (e.Precise k))
  | .h _ => inferInstanceAs (Decidable (0 < k))
  | .seq a b =>
    haveI := preciseDecidable k a
    haveI := preciseDecidable k b
    inferInstanceAs (Decidable (a.Precise k ∧ b.Precise k))

end Expr
end VQO.PQASM
