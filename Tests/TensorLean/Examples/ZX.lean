/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Examples.ZX
import TensorLean.Examples.CliffordT
import TensorLean.Tactic

/-! Source abstract ZX rules remain distinct from a concrete spider interpretation. -/

namespace TensorLean.Tests.Examples.AbstractZX

open TensorLean TensorLean.Examples.AbstractZX

variable {A : Type*} [DecidableEq A] (d : Domain A) (hd : d.WellFormed)

example (n m : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (z n m q) (z n m (2 + q)) := Z_add_2 d n m q

example (n m : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (x n m q) (x n m (2 + q)) := X_add_2 d n m q

/-- Zero-connection fusion is intentionally part of this abstract source presentation. -/
example : Theory.Equivalent d signature
    (.compose (z 0 0 0) (z 0 0 0)) (z 0 0 (0 + 0)) := fuseZ d 0 0 0 0 0

example (n : ℕ) : Theory.Equivalent d signature
    (.compose (h n) (h n)) (.identity n) := h_involutive d n

example (n m : ℕ) (q : ℚ) : Theory.Equivalent d signature
    (z n m q) (.compose (.compose (h n) (x n m q)) (h m)) := colorswap d n m q

example : Theory.Equivalent d signature
    (.compose (.stack (z 1 2 0) (x 2 1 0)) (.stack (z 2 1 1) (.identity 1)))
    (.stack (z 1 1 1) (x 2 1 0)) := test_fuse d hd

example (b : Bool) : Theory.Equivalent d signature
    (.compose (.compose (.stack (.identity 1) (x 0 1 0)) cnot)
      (.stack (zmeas b) (zcorr b))) (.identity 1) := teleportation d hd b

example : Theory.Equivalent d signature
    (.compose (.compose (.stack (.identity 1) (x 0 1 0)) cnot)
      (.stack (zmeas false) (zcorr false))) (.identity 1) := teleportation d hd false

example : Theory.Equivalent d signature
    (.compose (.compose (.stack (.identity 1) (x 0 1 0)) cnot)
      (.stack (zmeas true) (zcorr true))) (.identity 1) := teleportation d hd true

include hd in
/-- Rational phase parameters remain opaque atoms; no executable phase equality is used. -/
example (p q : ℚ) : Theory.Equivalent d signature
    (.compose (.stack (z 1 1 p) (.identity 1)) (.stack (z 1 1 q) (.identity 1)))
    (.stack (z 1 1 (p + q)) (.identity 1)) := by
  tensor_rw (fuseZ d 1 1 1 p q) at lhs
  tensor_smc

end TensorLean.Tests.Examples.AbstractZX
