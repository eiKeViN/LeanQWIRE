/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Syntax
public import VQO.OQASM.Typing

/-! # Literal PQASM source typing

`Had last` classifies an inclusive Phi prefix, with Nor values after it. The
embedded OQASM rules are lifted literally: Had registers may be spectators,
but are neither normal controls nor normal rotation targets. Only the separate
PQASM RZ/RRZ rules admit a Had register. No rule turns Had back into Nor.
-/

@[expose] public section
namespace VQO.PQASM
set_option backward.isDefEq.respectTransparency false

inductive Mode where
  | nor
  | phi (bound : Nat)
  | had (last : Nat)
  deriving DecidableEq, Repr

abbrev ModeEnv (r : Nat) := Fin r → Mode

namespace Mode

def isNorAt : Mode → Nat → Bool
  | .nor, _ => true
  | .phi _, _ => false
  | .had b, i => decide (b < i)

end Mode

namespace ModeEnv

def WellFormed {r : Nat} (env : ModeEnv r) (k : Nat) (sizes : Fin r → Nat) : Prop :=
  (∀ x b, env x = .phi b → b ≤ sizes x ∧ b < k) ∧
  (∀ x b, env x = .had b → b < sizes x)

end ModeEnv

namespace State

def RightMode {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : Prop :=
  ∀ p, (s p).isNor = (env p.1).isNorAt p.2.val

def FourierConsistent {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : Prop :=
  ∀ x b, env x = .phi b → ∃ bits : Fin (sizes x) → Bool,
    ∀ i, (s ⟨x, i⟩).relative = OQASM.qftPhase b bits i

def Invariant {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : Prop := RightMode env s ∧ FourierConsistent env s

theorem rightMode_nor {k r : Nat} {sizes : Fin r → Nat} {env : ModeEnv r}
    {s : State k sizes} (h : RightMode env s) (p : Pos sizes)
    (hm : (env p.1).isNorAt p.2.val = true) : ∃ bit phase, s p = .nor bit phase := by
  have hp := (h p).trans hm
  cases hv : s p <;> simp_all [OQASM.Val.isNor]

theorem rightMode_phi {k r : Nat} {sizes : Fin r → Nat} {env : ModeEnv r}
    {s : State k sizes} (h : RightMode env s) (p : Pos sizes)
    (hm : (env p.1).isNorAt p.2.val = false) : ∃ phase relative, s p = .phi phase relative := by
  have hp := (h p).trans hm
  cases hv : s p <;> simp_all [OQASM.Val.isNor]

end State

/-- Exactly the old OQASM source rules, with the extended environment type. -/
inductive OQTyped {r : Nat} (sizes : Fin r → Nat) :
    ModeEnv r → OQASM.Expr sizes → ModeEnv r → Prop where
  | skip (env) : OQTyped sizes env .skip env
  | x {env p} (mode : env p.1 = .nor) : OQTyped sizes env (.x p) env
  | rz {env q p} (mode : env p.1 = .nor) : OQTyped sizes env (.rz q p) env
  | rrz {env q p} (mode : env p.1 = .nor) : OQTyped sizes env (.rrz q p) env
  | sr {env q x b} (mode : env x = .phi b) (bound : q < b) :
      OQTyped sizes env (.sr q x) env
  | srr {env q x b} (mode : env x = .phi b) (bound : q < b) :
      OQTyped sizes env (.srr q x) env
  | lshift {env x} (mode : env x = .nor) : OQTyped sizes env (.lshift x) env
  | rshift {env x} (mode : env x = .nor) : OQTyped sizes env (.rshift x) env
  | rev {env x} (mode : env x = .nor) : OQTyped sizes env (.rev x) env
  | qft {env x b} (mode : env x = .nor) (bound : b ≤ sizes x) :
      OQTyped sizes env (.qft x b) (Function.update env x (.phi b))
  | rqft {env x b} (mode : env x = .phi b) (bound : b ≤ sizes x) :
      OQTyped sizes env (.rqft x b) (Function.update env x .nor)
  | cu {env p body} (mode : env p.1 = .nor) (fresh : p ∉ body.support)
      (neutral : body.Neutral) (typed : OQTyped sizes env body env) :
      OQTyped sizes env (.cu p body) env
  | seq {env middle out a b} (first : OQTyped sizes env a middle)
      (second : OQTyped sizes middle b out) : OQTyped sizes env (.seq a b) out

inductive Typed {r : Nat} (sizes : Fin r → Nat) :
    ModeEnv r → Expr sizes → ModeEnv r → Prop where
  | oqasm {env out e} (typed : OQTyped sizes env e out) : Typed sizes env (.oqasm e) out
  | rz_had {env b p q} (mode : env p.1 = .had b) :
      Typed sizes env (.oqasm (.rz q p)) env
  | rrz_had {env b p q} (mode : env p.1 = .had b) :
      Typed sizes env (.oqasm (.rrz q p)) env
  | h_nor {env p} (mode : env p.1 = .nor) (index : p.2.val = 0) :
      Typed sizes env (.h p) (Function.update env p.1 (.had 0))
  | h_had {env p b} (mode : env p.1 = .had b) (index : p.2.val = b + 1) :
      Typed sizes env (.h p) (Function.update env p.1 (.had (b + 1)))
  | seq {env middle out a b} (first : Typed sizes env a middle)
      (second : Typed sizes middle b out) : Typed sizes env (.seq a b) out

end VQO.PQASM
