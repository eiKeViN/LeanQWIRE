/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.ZX.Signature
public import TensorLean.Tensor.Monoidal
import TensorLean.Tactic

/-! # Derived examples in the source rational-phase abstract ZX presentation -/

@[expose] public section

namespace TensorLean.Examples.AbstractZX

open TensorLean

variable {A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)


include hd in
/-- Source fusion example: the matched vertices cross the original stack boundary. -/
theorem test_fuse :
    Theory.Equivalent d signature
      (.compose (.stack (z 1 2 0) (x 2 1 0)) (.stack (z 2 1 1) (.identity 1)))
      (.stack (z 1 1 1) (x 2 1 0)) := by
  tensor_rw (fuseZ_zero_left d 1 2 1 1) at lhs
  tensor_smc

def cnot : Diagram 2 2 :=
  .compose (.stack (z 1 2 0) (.identity 1)) (.stack (.identity 1) (x 2 1 0))

def zmeas (b : Bool) : Diagram 1 0 := z 1 0 (if b then 1 else 0)
def zcorr (b : Bool) : Diagram 1 1 := z 1 1 (if b then 1 else 0)
def xmeas (b : Bool) : Diagram 1 0 := x 1 0 (if b then 1 else 0)
def xcorr (b : Bool) : Diagram 1 1 := x 1 1 (if b then 1 else 0)

include hd in
/-- Move the independent preparation and measurement past the untouched wires.
The certificate is proved over an arbitrary scalar interpretation, before passing to
this presentation's quotient scalar type. -/
private theorem teleportation_shape {R : Type*} [CommSemiring R]
    (I : Generator → List A → List A → R) (q : ℚ) :
    AProp.SemanticEq d I
      (.compose (.compose (AProp.stack (n := 1) (m := 1) (p := 0) (q := 1) (.identity 1) (x 0 1 0)) cnot)
        (.stack (z 1 0 q) (z 1 1 q)))
      (.compose
        (.compose (.compose (z 1 2 0) (.stack (z 1 0 q) (.identity 1)))
          (.compose (AProp.stack (n := 1) (m := 1) (p := 0) (q := 1) (.identity 1) (x 0 1 0)) (x 2 1 0)))
        (z 1 1 q)) := by
  tensor_smc

/-- Contract the measured leg using precisely the source right-expansion rule. -/
private theorem z_measured (q : ℚ) :
    Theory.Equivalent d signature
      (.compose (z 1 2 0) (.stack (z 1 0 q) (.identity 1))) (z 1 1 q) := by
  exact ((Theory.Equivalent.refl (z 1 2 0)).compose
    ((Theory.Equivalent.refl (z 1 0 q)).stack (Z_id d).symm)).trans
      (z_split_phase d 1 0 1 q).symm

/-- Contract the prepared leg using precisely the source left-expansion rule. -/
private theorem x_prepared :
    Theory.Equivalent d signature
      (.compose (AProp.stack (n := 1) (m := 1) (p := 0) (q := 1) (.identity 1) (x 0 1 0)) (x 2 1 0)) (x 1 1 0) := by
  exact (((X_id d).symm.stack (Theory.Equivalent.refl (x 0 1 0))).compose
    (Theory.Equivalent.refl (x 2 1 0))).trans (x_split_zero d 1 0 1).symm

include hd in
/-- The abstract source teleportation example, for both classical outcomes.
The structural factorization merely slides independent operations; the two contractions
then use the declared expansion rules, and the final phases use fusion and period two. -/
theorem teleportation (b : Bool) :
    Theory.Equivalent d signature
      (.compose (.compose (AProp.stack (n := 1) (m := 1) (p := 0) (q := 1) (.identity 1) (x 0 1 0)) cnot)
        (.stack (zmeas b) (zcorr b))) (.identity 1) := by
  let q : ℚ := if b then 1 else 0
  apply Theory.Equivalent.trans
    ((Theory.equivalent_iff_semanticEq d signature _ _).mpr
      (teleportation_shape d hd (Theory.interpretation d signature) q))
  apply Theory.Equivalent.trans
    (((z_measured d q).compose (x_prepared d)).compose
      (Theory.Equivalent.refl (z 1 1 q)))
  tensor_subst (X_id d) at lhs
  cases b
  · repeat tensor_subst (Z_id d) at lhs
    tensor_smc
  · apply Theory.Equivalent.trans (s := .compose (z 1 1 1) (z 1 1 1))
    · tensor_smc
    exact (fuseZ_one_one d).trans ((z_period_zero d).symm.trans (Z_id d))

end TensorLean.Examples.AbstractZX
