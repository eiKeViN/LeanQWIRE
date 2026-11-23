/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.NineQubitCode.Unitary

/-! # Arbitrary-unitary Shor-code regressions -/
@[expose] public section
namespace SQIRTests.NineQubitUnitary
open SQIR SQIR.Examples.NineQubitCode SQIR.Examples.NineQubitCode.UnitaryError

/-- Every block and offset has four distinct syndrome components. -/
example (j q : Fin 3) : Function.Injective (syndromeBasis j q) := syndromeBasis_injective j q

/-- Non-Pauli H on the last physical wire has normalized coherent syndrome. -/
example : ∑ s : Register 8, Complex.normSq (syndrome 2 2 Qubit.H.val s) = 1 :=
  syndrome_normalized 2 2 Qubit.H

/-- Complete source U3 circuits retain arbitrary complex logical coherences. -/
example (j q : Fin 3) (θ φ lam : ℝ) (α β : ℂ) :
    (nativeCircuit j q θ φ lam).lower.matrix.val.mulVec (logicalInput α β) =
      logicalOutput j q (Qubit.U3 θ φ lam).val α β := native_correct j q θ φ lam α β

/-- Arbitrary unitary error leaves each logical Born weight unchanged. -/
example (U : Matrix.unitaryGroup (Fin 2) ℂ) (α β : ℂ) (b : Bool) :
    (∑ s : Register 8, Complex.normSq
      ((recoveredOperator 1 2 U.val).mulVec (logicalInput α β) (Fin.cons b s))) =
      Complex.normSq (if b then β else α) := born_weight 1 2 U α β b

end SQIRTests.NineQubitUnitary
