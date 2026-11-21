/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQWIRETests.Semantics
import Lean.Util.CollectAxioms

/-! # Check the transitive axiom dependencies of the headline results -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``LeanQWIRE.Circuit.validAncilla_of_assertionFree,
      ``LeanQWIRE.init_assert_valid, ``LeanQWIRE.unitary_inverse,
      ``LeanQWIRE.compute_uncompute_cleanup,
      ``LeanQWIRE.CircuitContext.denote_fill_congr,
      ``LeanQWIRETests.wrong_cleanup_invalid, ``LeanQWIRETests.lift_weighted] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"{n}: {axioms}"
