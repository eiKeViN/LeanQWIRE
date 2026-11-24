/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Semantics

/-! # OQASM modes and Fourier-state invariants

Modes classify entire registers. Fourier consistency is an explicit state
invariant, not an assumption that an arbitrary equatorial product can be
inverted to a Boolean word. Freshness and virtual-layout neutrality are both
required for a coherent-control body.
-/

@[expose] public section
namespace VQO.OQASM

inductive Mode where
  | nor
  | phi (bound : Nat)
  deriving DecidableEq, Repr

abbrev ModeEnv (r : Nat) := Fin r → Mode

namespace State

def RightMode {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : Prop :=
  ∀ p, match env p.1, s p with
    | .nor, .nor _ _ | .phi _, .phi _ _ => True
    | _, _ => False

/-- A Phi register is the finite binary-suffix product of some Boolean word.
This combines the source `qft_uniform` and finite-tail `qft_gt` invariants.
-/
def FourierConsistent {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : Prop :=
  ∀ x b, env x = .phi b → ∃ bits : Fin (sizes x) → Bool,
    ∀ i, (s ⟨x, i⟩).relative = qftPhase b bits i

def Invariant {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : Prop := RightMode env s ∧ FourierConsistent env s

end State

inductive Typed {r : Nat} (sizes : Fin r → Nat) :
    ModeEnv r → Expr sizes → ModeEnv r → Prop where
  | skip (env) : Typed sizes env .skip env
  | x {env p} (mode : env p.1 = .nor) : Typed sizes env (.x p) env
  | rz {env q p} (mode : env p.1 = .nor) : Typed sizes env (.rz q p) env
  | rrz {env q p} (mode : env p.1 = .nor) : Typed sizes env (.rrz q p) env
  | sr {env q x b} (mode : env x = .phi b) (bound : q < b) :
      Typed sizes env (.sr q x) env
  | srr {env q x b} (mode : env x = .phi b) (bound : q < b) :
      Typed sizes env (.srr q x) env
  | lshift {env x} (mode : env x = .nor) : Typed sizes env (.lshift x) env
  | rshift {env x} (mode : env x = .nor) : Typed sizes env (.rshift x) env
  | rev {env x} (mode : env x = .nor) : Typed sizes env (.rev x) env
  | qft {env x b} (mode : env x = .nor) (bound : b ≤ sizes x) :
      Typed sizes env (.qft x b) (Function.update env x (.phi b))
  | rqft {env x b} (mode : env x = .phi b) (bound : b ≤ sizes x) :
      Typed sizes env (.rqft x b) (Function.update env x .nor)
  | cu {env p body} (mode : env p.1 = .nor) (fresh : p ∉ body.support)
      (neutral : body.Neutral) (typed : Typed sizes env body env) :
      Typed sizes env (.cu p body) env
  | seq {env middle out a b} (first : Typed sizes env a middle)
      (second : Typed sizes middle b out) : Typed sizes env (.seq a b) out

end VQO.OQASM
