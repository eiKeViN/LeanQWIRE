/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.AdditionControl
public import VyZX.CoreData.Controlizer

/-! # Addition and the two source matrix constructions as ordinary ZX graphs

Addition normalizes the sum of two recursive controlizers and unbends its state.
Both matrix compilers below are finite base-language graphs. Exact complex values
use the existing mathematical scalar synthesis, including zero.
-/
@[expose] public section
namespace VyZX.ZX
open SQIR

/-- Source graph addition, including its explicit repeated inverse-√2 scalar. -/
noncomputable def add {n m : Nat} (d e : ZX n m) : ZX n m :=
  ((scalarInvSqrt2.nStack (n+m)).stack
    (stateToProc (n:=n) (m:=m)
      (state1.compose (sumControlizer (controlizer d) (controlizer e))))).cast
        (Nat.zero_add n) (Nat.zero_add m)

/-- Source natural-indexed sum: the singleton is the first diagram itself. -/
noncomputable def sum {n m : Nat} (f : Nat → ZX n m) : Nat → ZX n m
  | 0 => zero n m
  | 1 => f 0
  | k+2 => add (sum f (k+1)) (f (k+1))

/-- A finite ordered list of summands, retaining exact singleton syntax. -/
noncomputable def listSum {n m : Nat} : List (ZX n m) → ZX n m
  | [] => zero n m
  | [d] => d
  | d::e::ds => add d (listSum (e::ds))

/-- Sum all members of an arbitrary finite index type using an actual finite list. -/
noncomputable def finiteSum {ι : Type*} [Fintype ι] {n m : Nat}
    (f : ι → ZX n m) : ZX n m :=
  listSum ((Finset.univ : Finset ι).toList.map f)

/-- Prepare any complex vector as a finite sum of scaled computational-basis graphs. -/
noncomputable def stateOfVector {n : Nat} (v : Register n → ℂ) : ZX 0 n :=
  finiteSum (fun b => scale (v b) (basisState b))

/-- The source Choi-based matrix construction, using input-first vectorization. -/
noncomputable def ofMatrix {n m : Nat} (A : VyZX.Operator n m) : ZX n m :=
  (stateOfVector (fun b => A (Register.splitAdd n m b).2
    (Register.splitAdd n m b).1)).stateToProc

/-- The independent source construction by a double sum of rank-one basis maps. -/
noncomputable def ofMatrixDirect {n m : Nat} (A : VyZX.Operator n m) : ZX n m :=
  finiteSum (fun y : Register m => finiteSum (fun x : Register n =>
    scale (A y x) ((basisState x).transpose.compose (basisState y))))

end VyZX.ZX
