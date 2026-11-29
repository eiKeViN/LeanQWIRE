/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX

/-! # Fresh clients of the single public entry point -/
@[expose] public section
namespace VyZXTests
open VyZX

theorem public_rectangular_universality {n m : Nat} (A : Operator n m) :
    ∃ d : ZX n m, d.denote = A := ZX.universality A

theorem public_controlizer_decode {n m : Nat} (d : ZX n m) :
    ZX.Exact d (ZX.scale ((Real.sqrt 2 : ℂ)⁻¹^(n+m))
      ((ZX.state1.compose (ZX.controlizer d)).stateToProc)) := ZX.controlizer_decode d

theorem public_addition_with_adjoint_macro {n m : Nat} (d e : ZX n m) :
    ZX.Exact (ZX.add d e).adjoint (ZX.add e d).adjoint := by
  have h := ZX.add_comm d e
  zx_adjoint_of h

theorem public_cleanup_on_added_graph {n m : Nat} (d e : ZX n m) :
    ZX.Exact ((ZX.add d e).compose (ZX.wires m)) (ZX.add d e) := by
  zx_cleanup

theorem public_permutation_macro {n : Nat} (e : Equiv.Perm (Fin n)) :
    ZX.Exact ((ZX.ofPermutation e).compose (ZX.ofPermutation e⁻¹)) (ZX.wires n) := by
  zx_perm

theorem public_completeness_rule_in_scalar_rectangular_context {n m : Nat}
    (α β γ : ℝ) (c : ℂ) (d : ZX n m) :
    ZX.Exact ((ZX.scale c (ZX.completenessCLeft α β γ)).stack d)
      ((ZX.scale c (ZX.completenessCRight α β γ)).stack d) :=
  ((ZX.completeness_C α β γ).scale c).stack (ZX.Exact.refl d)

theorem public_euler_without_entry_nonzero_assumptions (A : QubitMatrix)
    (hA : A.conjTranspose * A = 1) :
    qubitMatrix (ZX.eulerGraph (eulerAngles A)).denote = A :=
  ZX.euler_decomposition_ZXZ A hA

end VyZXTests
