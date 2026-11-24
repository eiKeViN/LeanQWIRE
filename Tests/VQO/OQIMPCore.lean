/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VQO.OQIMP.Typing

/-! # Source OQIMP syntax, finite stores and checker regressions -/

namespace Tests.VQO.OQIMPCore
open VQO.OQIMP

private def env : BEnv :=
  FMap.add (.l 0) (.nor .c .nat) <|
  FMap.add (.g 0) (.nor .q .nat) <|
  FMap.add (.g 1) (.nor .c .bl) <|
  FMap.add (.g 2) (.array .q .nat 2) <|
  FMap.add (.g 3) (.nor .q .fixedP) FMap.empty

private def localNat : CFac := .nor (.var (.l 0))
private def quantumNat : CFac := .nor (.var (.g 0))
private def classicalBool : CFac := .nor (.var (.g 1))
private def naturalLiteral : CFac := .nor (.num .nat (fun _ => false))
private def booleanLiteral : CFac := .nor (.num .bl (fun _ => false))
private def fixedLiteral : CFac := .nor (.num .fixedP (fun _ => false))

-- Globals and locals with equal numbers remain distinct.
example : FMap.find (.g 0) env = some (.nor .q .nat) := by decide
example : FMap.find (.l 0) env = some (.nor .c .nat) := by decide
example : FMap.find (.g 99) env = none := by decide
example : FMap.find (.g 0) (FMap.add (.g 0) (.nor .c .bl) env) =
    some (.nor .c .bl) := by simp
example : FMap.find (.l 0) (FMap.add (.g 0) (.nor .c .bl) env) =
    some (.nor .c .nat) := by decide

example : FMap.find (.g 0, 0) (FMap.empty : Store) = none := rfl
example : FMap.find (.g 0, 1) (initStoreN [] (.g 0) 2) =
    some [fun _ => false] := by simpa using initStoreN_find [] (.g 0) 2 1 (by decide)
example : FMap.find (.g 0, 2) (initStoreN [] (.g 0) 2) = none := rfl
example : initStore [] [(.array .c .nat 0, 0)] = none := rfl
-- The source store initializer accepts surplus actual values; checker arity does not.
example : initStoreArgs [] [] [fun _ => true] = some [] := rfl
example : initStoreArgs [] [(.c, .nat, 0)] [] = none := rfl
example : typeFactorsFull env [] [naturalLiteral] = none := rfl
example : typeFactorsFull env [(.c, .nat, 0)] [] = none := rfl

example : typFactor env (.var (.g 2)) = none := rfl
example : typeFactor env (.index (.g 2) (.num .nat (fun _ => true))) =
    some (.q, .nat) := rfl
example : typeFactor env (.index (.g 2) (.var (.g 0))) = none := rfl
example : typeFactor env (.index (.g 2) (.num .bl (fun _ => false))) = none := rfl
example : typeFactorFull env .q .nat quantumNat = some (.q, .nat) := rfl
example : typeFactorFull env .c .nat quantumNat = none := rfl

example : typeQExp [] env .c (.init quantumNat naturalLiteral) = some env := rfl
example : typeQExp [] env .q (.init localNat naturalLiteral) = none := rfl
example : typeQExp [] env .c (.init naturalLiteral naturalLiteral) = none := rfl
example : typeQExp [] env .c (.init quantumNat booleanLiteral) = none := rfl
example : typeQExp [] env .c (.inv quantumNat) = none := rfl
example : typeQExp [] env .c (.rotate quantumNat) = some env := rfl
example : typeQExp [] env .q (.rotate quantumNat) = none := rfl

example : typeQExp [] env .c (.unary quantumNat .nadd naturalLiteral) = some env := rfl
example : typeQExp [] env .c (.unary quantumNat .nfac naturalLiteral) = none := rfl
example : typeQExp [] env .c (.unary localNat .nfac naturalLiteral) = some env := rfl
example : typeQExp [] env .c (.unary classicalBool .qxor booleanLiteral) = some env := rfl
example : typeQExp [] env .c (.unary classicalBool .qxor naturalLiteral) = none := rfl
example : typeQExp [] env .c (.binary quantumNat .nmul naturalLiteral naturalLiteral) =
    some env := rfl
-- The literal source binary subtype rule requires a FixedP numerator for fndiv.
example : typeQExp [] env .c (.binary (.nor (.var (.g 3))) .fndiv
    fixedLiteral naturalLiteral) = some env := rfl
example : typeQExp [] env .c (.binary (.nor (.var (.g 3))) .fndiv
    naturalLiteral naturalLiteral) = none := rfl

example : typeQExp [] env .c (.ite (.eq quantumNat naturalLiteral)
    (.init localNat naturalLiteral) .skip) = some env := rfl
example : typeQExp [] env .c (.ite (.eq localNat naturalLiteral)
    (.init localNat naturalLiteral) .skip) = none := rfl
example : typeCExp env (.isEven quantumNat) = none := rfl
example : typeCExp env (.isEven localNat) = some (.c, .nat) := rfl
example : typeQExp [] env .c (.for 0 naturalLiteral (.init localNat naturalLiteral)) = none := rfl
example : typeQExp [] env .c (.for 0 naturalLiteral (.unary quantumNat .nadd localNat)) =
    some env := rfl

-- Structural source tests retain their literal conjunction and binding behavior.
example : hasCExp env (.seq (.init localNat naturalLiteral) .skip) = false := rfl
example : noRot (.ite (.isEven localNat) .skip (.rotate quantumNat)) = false := rfl
example : freshLoopC 0 (.for 0 naturalLiteral (.init localNat naturalLiteral)) = true := rfl
example : freshLoopCFac 0 (.index (.l 0) (.num .nat (fun _ => false))) = true := rfl

private def identity : Function :=
  ⟨0, [], [], .skip, .nor (.var (.g 0))⟩
private def program : Prog := ⟨8, [(.nor .q .nat, 0)], [identity], 0, 0⟩

example : (typeProg program).isSome = true := rfl
example : (typeProg { program with main := 7 }).isSome = false := rfl
example : (typeProg { program with result := 7 }).isSome = false := rfl
example : (typeProg { program with globals := [(.array .q .nat 0, 0)] }).isSome = false := rfl
example : (typeFuns [] [] [⟨0, [], [], .call quantumNat 0 [], quantumNat⟩]).isSome =
    false := rfl

end Tests.VQO.OQIMPCore
