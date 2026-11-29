/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.DiagramRules.Euler

/-! # Real Euler parameters, exact global phase and degenerate unitary entries -/
@[expose] public section
namespace VyZXTests
open VyZX
open scoped Matrix

theorem euler_every_unitary_matrix (A : QubitMatrix) (hA : Aᴴ * A = 1) :
    qubitMatrix (ZX.eulerGraph (eulerAngles A)).denote = A :=
  ZX.euler_decomposition_ZXZ A hA

theorem euler_every_register_unitary (A : Operator 1 1) (hA : Aᴴ * A = 1) :
    (ZX.ofUnitaryOne A).denote = A := ZX.denote_ofUnitaryOne A hA

/-- Identity has a zero off-diagonal entry; no argument/nonzero-entry premise is needed. -/
theorem euler_identity_degeneracy :
    qubitMatrix (ZX.eulerGraph (eulerAngles (1 : QubitMatrix))).denote = 1 :=
  ZX.euler_decomposition_ZXZ 1 (by simp)

/-- Pauli X has zero diagonal entries, covering the other polar degeneracy. -/
theorem euler_antidiagonal_degeneracy :
    qubitMatrix (ZX.eulerGraph (eulerAngles Qubit.X.val)).denote = Qubit.X.val :=
  ZX.euler_decomposition_ZXZ _ (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Qubit.X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])

theorem euler_diagonal_arbitrary_phase (α : ℝ) :
    (ZX.ofUnitaryOne (ZX.zSpider 1 1 α).denote).denote =
      (ZX.zSpider 1 1 α).denote :=
  ZX.denote_ofUnitaryOne _ (ZX.zSpider_unitary α)

theorem euler_transition_all_real_angles (α β γ : ℝ) :
    ZX.Exact (ZX.xzx α β γ) (ZX.eulerGraph (ZX.eulerTransitionAngles α β γ)) :=
  ZX.xzx_to_zxz_angles α β γ

theorem euler_dual_transition_all_real_angles (α β γ : ℝ) :
    ZX.Exact (ZX.zxz α β γ) (ZX.eulerGraphX (ZX.eulerTransitionAngles α β γ)) :=
  ZX.zxz_to_xzx_angles α β γ

theorem euler_keeps_specified_global_phase (d : ZX 1 1) (hd : d.denoteᴴ * d.denote = 1) :
    let p := eulerAngles (qubitMatrix d.denote)
    ZX.ProportionalBy (phase p.delta) d (ZX.zxz p.gamma p.beta p.alpha) :=
  ZX.unitaryDiagram_euler d hd

theorem euler_phase_never_zero (A : QubitMatrix) :
    phase (eulerAngles A).delta ≠ 0 := ZX.euler_global_factor_ne_zero A

end VyZXTests
