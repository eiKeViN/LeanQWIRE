/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.Structural
public import SQIR.DensitySem.UnitaryChannel

/-! # Fixed-register programs with measurement-dependent control flow

The branches of `measure` are ordered true first, false second, as in the pinned source.
The bounded loop returns skip at fuel zero; it is finite unrolling, not an unbounded while.
-/

@[expose] public section
namespace SQIR

/-- General programs retain a fixed register throughout unitary and measurement commands. -/
inductive Program (n : Nat) where
  | skip : Program n
  | seq (first second : Program n) : Program n
  | unitary (body : UnitaryProgram n) : Program n
  | measure (q : Fin n) (whenTrue whenFalse : Program n) : Program n

/-- Unit-only programs embed directly into the general command language. -/
instance {n : Nat} : Coe (UnitaryProgram n) (Program n) := ⟨Program.unitary⟩

/-- Source X command, retaining the same exact U3 phase convention. -/
noncomputable def Program.X {n} (q : Fin n) : Program n :=
  .unitary (.single q Real.pi 0 Real.pi)

/-- Nondestructive measurement without exposing its classical outcome. -/
def Program.observe {n} (q : Fin n) : Program n := .measure q .skip .skip

/-- Reset a position to zero by flipping precisely the true measurement branch. -/
noncomputable def Program.reset0 {n} (q : Fin n) : Program n := .measure q (.X q) .skip

/-- Source's unqualified reset command means reset to zero. -/
noncomputable abbrev Program.reset {n} (q : Fin n) : Program n := reset0 q

/-- Reset a position to one by flipping precisely the false measurement branch. -/
noncomputable def Program.reset1 {n} (q : Fin n) : Program n := .measure q .skip (.X q)

noncomputable def Program.set {n} (q : Fin n) (value : Bool) : Program n :=
  if value then reset1 q else reset0 q

/-- Repeat in execution order, including zero copies at arbitrary register width. -/
def Program.repeat {n} (k : Nat) (p : Program n) : Program n :=
  match k with
  | 0 => .skip
  | k + 1 => .seq p (Program.repeat k p)

/-- Source bounded while: test, execute on true, recur; false and fuel exhaustion return skip. -/
def Program.boundedWhile {n} (fuel : Nat) (q : Fin n) (body : Program n) : Program n :=
  match fuel with
  | 0 => .skip
  | fuel + 1 => .measure q (.seq body (boundedWhile fuel q body)) .skip

@[simp] theorem Program.repeat_zero {n} (p : Program n) : Program.repeat 0 p = .skip := rfl
@[simp] theorem Program.repeat_succ {n} (k : Nat) (p : Program n) :
    Program.repeat (k+1) p = .seq p (Program.repeat k p) := rfl
@[simp] theorem Program.boundedWhile_zero {n} (q : Fin n) (body : Program n) :
    boundedWhile 0 q body = .skip := rfl
@[simp] theorem Program.boundedWhile_succ {n} (fuel : Nat) (q : Fin n) (body : Program n) :
    boundedWhile (fuel+1) q body = .measure q (.seq body (boundedWhile fuel q body)) .skip := rfl

end SQIR
