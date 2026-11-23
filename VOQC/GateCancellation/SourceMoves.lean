/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.UnitaryListRepresentation.Matching

/-! # The complete named GateCancellation propagation rule families

Each constructor records the literal source responsibility and all first-reference gap guards.
The fourth CNOT rule returns its final skipped pre to the unprocessed suffix, as upstream.
-/

@[expose] public section
namespace VOQC
open SQIR

/-- A source propagation step moves one gate to the right of a nonempty certified block. -/
inductive SourceMove {n} : Gate n → Circuit n → Circuit n → Circuit n → Prop
  | phaseH (a : ℚ) (c t : Fin n) (hct : c ≠ t) (l₁ l₃ l₅ tail : Circuit n)
      (h₁ : NoRef t l₁) (h₃ : NoRef t l₃) (h₅ : NoRef t l₅) :
      SourceMove (.phase a t)
        (l₁ ++ [.h t] ++ l₃ ++ [.cx c t hct] ++ l₅ ++ [.h t] ++ tail)
        (l₁ ++ [.h t] ++ l₃ ++ [.cx c t hct] ++ l₅ ++ [.h t]) tail
  | phaseC (a b : ℚ) (c t : Fin n) (hct : c ≠ t) (l₁ l₃ l₅ tail : Circuit n)
      (h₁ : NoRef t l₁) (h₃ : NoRef t l₃) (h₅ : NoRef t l₅)
      (hc₃ : NoRef c l₃) (hc₅ : NoRef c l₅) :
      SourceMove (.phase a t)
        (l₁ ++ [.cx c t hct] ++ l₃ ++ [.phase b t] ++ l₅ ++ [.cx c t hct] ++ tail)
        (l₁ ++ [.cx c t hct] ++ l₃ ++ [.phase b t] ++ l₅ ++ [.cx c t hct]) tail
  | phaseControl (a : ℚ) (c t : Fin n) (hct : c ≠ t) (l tail : Circuit n)
      (hl : NoRef c l) :
      SourceMove (.phase a c) (l ++ [.cx c t hct] ++ tail) (l ++ [.cx c t hct]) tail
  | xTarget (c t : Fin n) (hct : c ≠ t) (l tail : Circuit n) (hl : NoRef t l) :
      SourceMove (.x t) (l ++ [.cx c t hct] ++ tail) (l ++ [.cx c t hct]) tail
  | cnotPhase (a : ℚ) (c t : Fin n) (hct : c ≠ t) (l tail : Circuit n)
      (hl : NoRef c l) :
      SourceMove (.cx c t hct) (l ++ [.phase a c] ++ tail) [.phase a c] (l ++ tail)
  | cnotTarget (c d t : Fin n) (hct : c ≠ t) (hdt : d ≠ t) (l tail : Circuit n)
      (hl : NoRef t l) (hc : NoRef c l) :
      SourceMove (.cx c t hct) (l ++ [.cx d t hdt] ++ tail) (l ++ [.cx d t hdt]) tail
  | cnotControl (c t u : Fin n) (hct : c ≠ t) (hcu : c ≠ u) (l tail : Circuit n)
      (hl : NoRef c l) (ht : NoRef t l) :
      SourceMove (.cx c t hct) (l ++ [.cx c u hcu] ++ tail) (l ++ [.cx c u hcu]) tail
  | cnotH (c t u : Fin n) (hct : c ≠ t) (htu : t ≠ u) (hcu : c ≠ u)
      (l₁ l₃ l₅ tail : Circuit n)
      (h₁ : NoRef t l₁) (h₃ : NoRef t l₃) (h₅ : NoRef t l₅)
      (hc₁ : NoRef c l₁) (hc₃ : NoRef c l₃) :
      SourceMove (.cx c t hct)
        (l₁ ++ [.h t] ++ l₃ ++ [.cx t u htu] ++ l₅ ++ [.h t] ++ tail)
        (l₁ ++ [.h t] ++ l₃ ++ [.cx t u htu] ++ [.h t]) (l₅ ++ tail)
  | cnotSwap (a b : ℚ) (c t : Fin n) (hct : c ≠ t) (l₁ l₃ l₅ tail : Circuit n)
      (h₁ : NoRef t l₁) (h₃ : NoRef t l₃) (h₅ : NoRef t l₅)
      (hc₁ : NoRef c l₁) (hc₃ : NoRef c l₃) :
      SourceMove (.cx c t hct)
        (l₁ ++ [.phase a t] ++ l₃ ++ [.cx c t hct] ++ l₅ ++ [.phase b t] ++ tail)
        (l₁ ++ [.phase b t] ++ l₃ ++ [.cx c t hct] ++ [.phase a t]) (l₅ ++ tail)

structure MoveResult {n} (g : Gate n) (input : Circuit n) where
  before : Circuit n
  rest : Circuit n
  certificate : SourceMove g input before rest

/-- A source move preserves the total number of instructions. -/
theorem SourceMove.length {n} {g : Gate n} {input pre rest : Circuit n}
    (h : SourceMove g input pre rest) : pre.length + rest.length = input.length := by
  cases h <;> simp <;> omega

/-- Every source-family propagation consumes a nonempty part of the unprocessed list. -/
theorem SourceMove.progress {n} {g : Gate n} {input pre rest : Circuit n}
    (h : SourceMove g input pre rest) : rest.length < input.length := by
  cases h <;> simp <;> omega

end VOQC
