/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.InvariantPreservation
public import VQO.PQASM.Correctness

/-! # Literal source typing supplies native semantic correctness

All premises describe the source: its mode derivation, finite phases and source
state invariant. The local execution certificate is derived, including each
embedded Fourier inverse and every intermediate state.
-/

@[expose] public section
namespace VQO.PQASM
set_option backward.isDefEq.respectTransparency false

namespace OQTyped

theorem ready {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : OQASM.Expr sizes} (typed : OQTyped sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s) :
    OQASM.Ready e s := by
  induction typed generalizing s with
  | skip => exact .skip s
  | x hm => exact .x (State.rightMode_nor hs.1 _ (by simp [hm, Mode.isNorAt]))
  | rz hm => exact .rz hprec.le
  | rrz hm => exact .rrz hprec.le
  | @sr env q reg b hm hb =>
    exact .sr (by have hh := (henv.1 reg b hm).1; omega) hprec.le
  | @srr env q reg b hm hb =>
    exact .srr (by have hh := (henv.1 reg b hm).1; omega) hprec.le
  | lshift => exact .lshift _ s
  | rshift => exact .rshift _ s
  | rev => exact .rev _ s
  | qft hm hb =>
    exact .qft hb hprec (fun i => State.rightMode_nor hs.1 _ (by simp [hm, Mode.isNorAt]))
  | rqft hm hb =>
    exact .rqft hb hprec
      (fun i => State.rightMode_phi hs.1 _ (by simp [hm, Mode.isNorAt])) (hs.2 _ _ hm)
  | cu hm hf hn ht ih =>
    exact .cu (State.rightMode_nor hs.1 _ (by simp [hm, Mode.isNorAt])) hf hn
      (ih s henv hprec hs)
  | seq ha hb iha ihb =>
    exact .seq (iha s henv hprec.1 hs)
      (ihb _ (ha.output_wellFormed henv hprec.1) hprec.2 (ha.eval_invariant s henv hprec.1 hs))

end OQTyped

namespace Typed

/-- Literal source derivations establish every physical lowering premise. -/
theorem ready {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s) :
    Ready e s := by
  induction typed generalizing s with
  | oqasm ht => exact .oqasm (ht.ready s henv hprec hs)
  | rz_had hm => exact .oqasm (.rz hprec.le)
  | rrz_had hm => exact .oqasm (.rrz hprec.le)
  | h_nor hm hi =>
    exact .h hprec (State.rightMode_nor hs.1 _ (by simp [hm, Mode.isNorAt]))
  | h_had hm hi =>
    exact .h hprec (State.rightMode_nor hs.1 _ (by simp [hm, hi, Mode.isNorAt]))
  | seq ha hb iha ihb =>
    exact .seq (iha s henv hprec.1 hs)
      (ihb _ (ha.output_wellFormed henv hprec.1) hprec.2 (ha.eval_invariant s henv hprec.1 hs))

/-- The executable compiler is total on the literal typed, precise source domain. -/
theorem compile_exists {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s)
    (L : OQASM.Layout sizes) : ∃ compiled, Compiler.compile L e = some compiled :=
  (typed.ready s henv hprec hs).compile_exists L

/-- Exact source-to-native vectors, including local phases and spectator qubits. -/
theorem compile_correct {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s)
    (L : OQASM.Layout sizes) (compiled : Compiled sizes)
    (hc : Compiler.compile L e = some compiled) :
    compiled.gates.realize.matrix.val.mulVec (OQASM.State.denote L s) =
      OQASM.State.denote compiled.layoutOut (e.eval s) :=
  (typed.ready s henv hprec hs).compile_correct L compiled hc

end Typed
end VQO.PQASM
