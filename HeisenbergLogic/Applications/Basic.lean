/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Generators

/-! # Computed generator client bridges

Finite phase/word codes support checked client computations without reducing derived equality
on function-valued words. The bridge recovers equality of the actual optional row outputs.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open Stabilizer

/-- Kernel-evaluable proof view of the actual optimized symbolic transformer. -/
abbrev forwardReference := @Symbolic.forwardReference

/-- The proof view computes precisely the existing executable symbolic semantics. -/
theorem forward_eq_reference {n : Nat} (c : SQIR.Circuit n) (a : Symbolic.Assertion n) :
    Symbolic.forward c a = forwardReference c a := Symbolic.forward_eq_reference c a

/-- Independent single-generator symbolic certificates combine into an actual row-list run.
This proof keeps each kernel computation local instead of reevaluating a full row list. -/
theorem forwardRows_eq_of_forall₂ {c : SQIR.Circuit n} {rs ss : List (PhasedPauli n)}
    (h : List.Forall₂ (fun r s => Symbolic.forward c r.toAssertion = some s.toAssertion) rs ss) :
    Automation.forwardRows c rs = some ss := by
  induction h with
  | nil => rfl
  | cons h hs ih =>
    simp only [Automation.forwardRows, h, bind, Option.bind, PhasedPauli.ofAssertion?_toAssertion,
      ih, pure]

/-- Equality of finite codes determines an optional actual row list exactly. -/
theorem optionRows_eq_of_codes {a b : Option (List (PhasedPauli n))}
    (h : a.map (List.map PhasedPauli.code) = b.map (List.map PhasedPauli.code)) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some ss => simp at h
  | some rs =>
    cases b with
    | none => simp at h
    | some ss =>
      exact congrArg some (PhasedPauli.rows_eq_of_codes_eq (Option.some.inj h))

end HeisenbergLogic.Applications
