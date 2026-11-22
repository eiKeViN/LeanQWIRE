/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.LinearAlgebra.Matrix.LocalUnitary

/-! # Coordinate relabeling of local operators on finite product spaces -/

@[expose] public section
namespace Matrix

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- Moving a local operator's coordinate agrees with precomposing both register indices. -/
theorem unitaryAt_relabel_apply (e : Equiv.Perm ι) (q : ι) (U : unitaryGroup A ℂ)
    (x y : ι → A) :
    (unitaryAt (e q) U).val x y =
      (unitaryAt q U).val (fun j => x (e j)) (fun j => y (e j)) := by
  rw [unitaryAt_apply, unitaryAt_apply]
  congr 1
  have hp : ((fun j : {j : ι // j ≠ e q} => x j.val) = fun j : {j : ι // j ≠ e q} => y j.val) ↔
      ((fun j : {j : ι // j ≠ q} => x (e j.val)) = fun j : {j : ι // j ≠ q} => y (e j.val)) := by
    constructor
    · intro h
      funext j
      exact congrFun h ⟨e j, fun heq => j.property (e.injective heq)⟩
    · intro h
      funext j
      have hj : e.symm j.val ≠ q := by
        intro heq
        apply j.property
        calc
          j.val = e (e.symm j.val) := (e.apply_symm_apply j.val).symm
          _ = e q := congrArg e heq
      simpa using congrFun h ⟨e.symm j, hj⟩
  simp only [hp]

end Matrix
