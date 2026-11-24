/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQIMP.VerifiedClassicalUnary

/-! # General classical unary source/compiler regressions -/

namespace Tests.VQO.OQIMPClassicalUnary
open VQO.OQIMP

private def env : BEnv := [(.g 0, .array .c .nat 2)]
private def constants (old arg : Bits) : CStore :=
  [((.g 0, 0), old), ((.g 0, 1), arg)]
private def history (old arg : Bits) (past : List Bits) : Store :=
  [((.g 0, 0), old :: past), ((.g 0, 1), arg :: past)]
private def smap : QVar → Nat := fun _ => 2
private def vmap : (QVar × Nat) → Nat := fun _ => 8
private def first : CFac := .index (.g 0) (.num .nat (natToBits 0))
private def second : CFac := .index (.g 0) (.num .nat (natToBits 1))

private theorem agreement (old arg : Bits) (past : List Bits) :
    ClassicalAgreement env (constants old arg) (history old arg past) := by
  intro x t i typed _
  by_cases hx : x = .g 0
  · subst x
    by_cases hzero : i = 0
    · subst i; simp [constants, history, FMap.find]
    · by_cases hone : i = 1
      · subst i; simp [constants, history, FMap.find]
      · simp [constants, history, FMap.find, hzero, hone]
  · simp [env, FMap.find, hx] at typed

-- Every supported operation has the actual compiler update and independent
-- source history push, with arbitrary values, old histories and backend flag.
example (old arg result : Bits) (past : List Bits) (op : QOp) (flag : Flag)
    (functions : FEnv) (circuits : EStore) (sn : Nat)
    (supported : unaryCValue op .nat 3 old arg = some result) :
    comUnary op 3 smap vmap env flag (constants old arg) 4 5 sn circuits first second =
      some (.value (none, sn, FMap.add (.g 0, 0) result (constants old arg), circuits)) ∧
    SourceSemQExp smap functions env 3 (history old arg past) (.unary first op second)
      (.value (FMap.add (.g 0, 0) (result :: old :: past) (history old arg past))) := by
  apply comUnary_classical_source op 3 smap vmap env flag (constants old arg)
    (history old arg past) functions 4 5 sn circuits first second .nat .nat
    (.g 0, 0) arg old result past
  · exact agreement old arg past
  all_goals first | exact supported | rfl

-- Aliasing classical operands is legal and reads the original head exactly once.
example (old arg result : Bits) (past : List Bits) (op : QOp) (flag : Flag)
    (functions : FEnv) (sn : Nat)
    (supported : unaryCValue op .nat 3 old old = some result) :
    comUnary op 3 smap vmap env flag (constants old arg) 4 5 sn [] first first =
      some (.value (none, sn, FMap.add (.g 0, 0) result (constants old arg), [])) ∧
    SourceSemQExp smap functions env 3 (history old arg past) (.unary first op first)
      (.value (FMap.add (.g 0, 0) (result :: old :: past) (history old arg past))) := by
  apply comUnary_classical_source op 3 smap vmap env flag (constants old arg)
    (history old arg past) functions 4 5 sn [] first first .nat .nat
    (.g 0, 0) old old result past
  · exact agreement old arg past
  all_goals first | exact supported | rfl

-- Literal source transformations also remain covered with an array destination.
example (old arg result : Bits) (past : List Bits) (flag : Flag) (functions : FEnv)
    (normalized : makeValue 3 .fixedP (some arg) = some result) :
    SourceSemQExp smap functions env 3 (history old old past)
      (.unary first .nadd (.nor (.num .fixedP arg)))
      (.value (FMap.add (.g 0, 0) (cut (sumBits false result old) 3 :: old :: past)
        (history old old past))) := by
  exact (comUnary_classical_source .nadd 3 smap vmap env flag (constants old old)
    (history old old past) functions 4 5 6 [] first (.nor (.num .fixedP arg)) .nat .fixedP
    (.g 0, 0) result old _ past (agreement old old past) rfl rfl rfl rfl
    (by simp [semCFac, semFactor, normalized]) rfl).2

end Tests.VQO.OQIMPClassicalUnary
