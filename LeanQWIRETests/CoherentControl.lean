/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Gates.Control

/-! # Coherent bit control and dynamic branching are distinct matrix operations

QWIRE's primitive bit-controlled identity has an identity extension to every matrix, whereas
lifting a bit and recreating it dephases its off-diagonal blocks. Well-formed classical inputs
have no such blocks; this regression fixes the stronger arbitrary-matrix convention explicitly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace LeanQWIRETests
open LeanQWIRE

/-- The coherent source `bit_ctrl` primitive retains off-diagonal control entries. -/
theorem bitControl_identity_keeps_coherence (mode : Mode) :
    (Circuit.gate (.bitControl (w := .unit) trivial 1)).denote mode
      (fun _ _ : Bool × Unit => (1 : ℂ)) (false, ()) (true, ()) = 1 := by
  simp [Circuit.denote, Gate.denote, Qubit.booleanControllize_one, MatrixMap.conj]

/-- Dynamic lift followed by reconstruction drops the corresponding off-diagonal entry. -/
theorem dynamicControl_identity_dephases (mode : Mode) :
    (Gates.classicalControl (.id .unit) (.id .unit)).denote mode
      (fun _ _ : Bool × Unit => (1 : ℂ)) (false, ()) (true, ()) = 0 := by
  change ((MatrixMap.prepareBasis false).kron
      (LinearMap.id : MatrixMap Unit Unit ℂ))
        (fun _ _ : Unit × Unit => 1) (false, ()) (true, ()) +
      ((MatrixMap.prepareBasis true).kron (LinearMap.id : MatrixMap Unit Unit ℂ))
        (fun _ _ : Unit × Unit => 1) (false, ()) (true, ()) = 0
  simp [MatrixMap.kron_def]

/-- The two operations must not be interchanged on arbitrary input matrices. -/
theorem coherentControl_ne_dynamicControl (mode : Mode) :
    (Circuit.gate (.bitControl (w := .unit) trivial 1)).denote mode ≠
      (Gates.classicalControl (.id .unit) (.id .unit)).denote mode := by
  intro h
  have h' := congrArg (fun Φ : MatrixMap (Bool × Unit) (Bool × Unit) ℂ =>
    Φ (fun _ _ => 1) (false, ()) (true, ())) h
  rw [bitControl_identity_keeps_coherence, dynamicControl_identity_dephases] at h'
  exact one_ne_zero h'

end LeanQWIRETests
