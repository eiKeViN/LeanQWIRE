/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Typing

/-! # Executable inference of source register modes

The mode checker validates every premise of `Typed`, including fresh normal
controls, exact permutation neutrality and restoration of the body's modes.
Bounds on bounded operands are intrinsic; `WellFormed` and `Precise` remain
separate executable contracts for the compiler's soundness interface.
-/

@[expose] public section
namespace VQO.OQASM.Expr
set_option backward.isDefEq.respectTransparency false

variable {r : Nat} {sizes : Fin r → Nat}

instance neutralDecidable (e : Expr sizes) : Decidable e.Neutral :=
  inferInstanceAs (Decidable (e.positionPerm = Equiv.refl _))

instance wellFormedDecidable : (e : Expr sizes) → Decidable e.WellFormed
  | .cu _ body => wellFormedDecidable body
  | .seq a b =>
    haveI := wellFormedDecidable a
    haveI := wellFormedDecidable b
    inferInstanceAs (Decidable (a.WellFormed ∧ b.WellFormed))
  | .skip | .x _ | .rz _ _ | .rrz _ _ => isTrue trivial
  | .sr q reg | .srr q reg => inferInstanceAs (Decidable (q < sizes reg))
  | .lshift reg | .rshift reg | .rev reg => inferInstanceAs (Decidable (0 < sizes reg))
  | .qft reg b | .rqft reg b =>
    inferInstanceAs (Decidable (b ≤ sizes reg ∧ 0 < sizes reg))

instance preciseDecidable (k : Nat) : (e : Expr sizes) → Decidable (e.Precise k)
  | .cu _ body => preciseDecidable k body
  | .seq a b =>
    haveI := preciseDecidable k a
    haveI := preciseDecidable k b
    inferInstanceAs (Decidable (a.Precise k ∧ b.Precise k))
  | .skip | .x _ | .lshift _ | .rshift _ | .rev _ => isTrue trivial
  | .rz q _ | .rrz q _ => inferInstanceAs (Decidable (q < k))
  | .sr q _ | .srr q _ => inferInstanceAs (Decidable (q + 1 < k))
  | .qft _ b | .rqft _ b => inferInstanceAs (Decidable (b < k))

/-- Infer the complete output mode environment, rejecting an invalid source rule. -/
def inferMode (env : ModeEnv r) : Expr sizes → Option (ModeEnv r)
  | .skip => some env
  | .x p | .rz _ p | .rrz _ p =>
    if env p.1 = .nor then some env else none
  | .lshift reg | .rshift reg | .rev reg =>
    if env reg = .nor then some env else none
  | .sr q reg | .srr q reg =>
    match env reg with
    | .nor => none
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
theorem inferMode_sound {env out : ModeEnv r} {e : Expr sizes}
    (h : inferMode env e = some out) : Typed sizes env e out := by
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
    | phi b =>
      simp only [inferMode, hm] at h
      split at h <;> cases h
      exact .sr hm ‹_›
  | srr q x =>
    cases hm : env x with
    | nor => simp [inferMode, hm] at h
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
theorem inferMode_complete {env out : ModeEnv r} {e : Expr sizes}
    (h : Typed sizes env e out) : inferMode env e = some out := by
  induction h with
  | skip => rfl
  | x hm | rz hm | rrz hm | lshift hm | rshift hm | rev hm => simp [inferMode, hm]
  | sr hm hb | srr hm hb => simp [inferMode, hm, hb]
  | qft hm hb | rqft hm hb => simp [inferMode, hm, hb]
  | cu hm hf hn _ ih => simp [inferMode, hm, hf, hn, ih]
  | seq _ _ ihFirst ihSecond => simp [inferMode, ihFirst, ihSecond]

theorem inferMode_eq_some_iff {env out : ModeEnv r} {e : Expr sizes} :
    inferMode env e = some out ↔ Typed sizes env e out :=
  ⟨inferMode_sound, inferMode_complete⟩

/-- Rejection rules out every possible output typing environment. -/
theorem inferMode_eq_none_iff {env : ModeEnv r} {e : Expr sizes} :
    inferMode env e = none ↔ ¬ ∃ out, Typed sizes env e out := by
  constructor
  · intro hn ⟨out, ht⟩
    have hsome := inferMode_complete ht
    rw [hn] at hsome
    cases hsome
  · intro h
    cases he : inferMode env e with
    | none => rfl
    | some out => exact False.elim (h ⟨out, inferMode_sound he⟩)

end VQO.OQASM.Expr
