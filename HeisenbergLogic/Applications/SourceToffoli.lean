/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Toffoli

/-! # Exact source-order Toffoli bridge

The pinned Heisenberg source places the final control phases and CNOTs in a different order
from SQIR's native Toffoli. The actual source circuit below retains that order, including each
Z;S;T inverse-quarter alias. Exact commuting identities connect its amplitude matrix to the
existing native circuit, so its six additive assertion images reuse the certified computation.
-/

@[expose] public section

namespace HeisenbergLogic.Applications

open SQIR Symbolic

/-- The source `TOFFOLI` instruction order, with its three Z;S;T aliases retained. -/
def sourceToffoli {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Circuit n :=
  [.h t, .cx b t hbt] ++ inverseTAlias t ++
  [.cx a t hat, Gate.T t, .cx b t hbt] ++ inverseTAlias t ++
  [.cx a t hat, Gate.T b, Gate.T t, .h t, .cx a b hab, Gate.T a] ++
  inverseTAlias b ++ [.cx a b hab]

private theorem sourceTail_matrix {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Circuit.matrix [Gate.T b, Gate.T t, .h t, .cx a b hab,
      Gate.T a, .phase (-(1/4)) b, .cx a b hab] =
    Circuit.matrix [.cx a b hab, .phase (-(1/4)) b, .cx a b hab,
      Gate.T a, Gate.T b, Gate.T t, .h t] := by
  let C := (Gate.cx a b hab).matrix
  let D := (Gate.phase (-(1/4)) b).matrix
  let A := (Gate.T a).matrix
  let H := (Gate.h t).matrix
  let P := (Gate.T t).matrix
  let B := (Gate.T b).matrix
  have hAC : Commute A C := Gate.phase_control_commute (1/4) a b hab
  have hAD : Commute A D := Gate.matrix_commute _ _ (by simp [Gate.support, hab])
  have hAH : Commute A H := Gate.matrix_commute _ _ (by simp [Gate.support, hat])
  have hAP : Commute A P := Gate.matrix_commute _ _ (by simp [Gate.support, hat])
  have hAB : Commute A B := Gate.matrix_commute _ _ (by simp [Gate.support, hab])
  have hHC : Commute H C := Gate.matrix_commute _ _ (by
    simp [Gate.support, Ne.symm hat, Ne.symm hbt])
  have hHD : Commute H D := Gate.matrix_commute _ _ (by simp [Gate.support, Ne.symm hbt])
  have hPC : Commute P C := Gate.matrix_commute _ _ (by
    simp [Gate.support, Ne.symm hat, Ne.symm hbt])
  have hPD : Commute P D := Gate.matrix_commute _ _ (by simp [Gate.support, Ne.symm hbt])
  have hBK : Commute B (C * D * C) := by
    have h := phase_cpc_commute (1/4) (-(1/4)) a b hab
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] at h
    change B * (C * D * C) = (C * D * C) * B
    simpa only [B, C, D, Gate.T, mul_assoc] using h.symm
  have hKH : Commute (C * D * C) H := ((hHC.mul_right hHD).mul_right hHC).symm
  have hKP : Commute (C * D * C) P := ((hPC.mul_right hPD).mul_right hPC).symm
  have hA : Commute A (H * P * B) := (hAH.mul_right hAP).mul_right hAB
  have hK : Commute (C * D * C) (H * P * B) :=
    (hKH.mul_right hKP).mul_right hBK.symm
  have hblock : C * D * A * C = A * (C * D * C) := by
    calc
      C * D * A * C = C * (D * A) * C := by simp only [mul_assoc]
      _ = C * (A * D) * C := by rw [hAD.eq]
      _ = (C * A) * D * C := by simp only [mul_assoc]
      _ = (A * C) * D * C := by rw [hAC.eq]
      _ = A * (C * D * C) := by simp only [mul_assoc]
  have htail : C * D * A * C * (H * P * B) =
      H * P * B * A * (C * D * C) := by
    rw [hblock, (hA.mul_left hK).eq]
    simp only [mul_assoc]
  simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    A, B, C, D, H, P, mul_assoc] using htail

/-- The exact source order and SQIR's native decomposition have equal amplitude operators. -/
theorem sourceToffoli_matrix_native {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (sourceToffoli a b t hab hat hbt).matrix =
      (nativeToffoli a b t hab hat hbt).matrix := by
  let sourcePrefix : Circuit n := [.h t, .cx b t hbt, .phase (-(1/4)) t,
    .cx a t hat, Gate.T t, .cx b t hbt, .phase (-(1/4)) t, .cx a t hat]
  calc
    (sourceToffoli a b t hab hat hbt).matrix =
        (sourcePrefix ++ [Gate.T b, Gate.T t, .h t, .cx a b hab,
          Gate.T a, .phase (-(1/4)) b, .cx a b hab]).matrix := by
      simp only [sourceToffoli, Circuit.matrix_append, inverseTAlias_matrix,
        sourcePrefix, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc]
    _ = (nativeToffoli a b t hab hat hbt).matrix := by
      rw [Circuit.matrix_append, sourceTail_matrix a b t hab hat hbt]
      simp only [sourcePrefix, nativeToffoli, toffoliMiddle, Gate.T,
        Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc]

/-- The source circuit implements the same exact Toffoli permutation at arbitrary positions. -/
theorem sourceToffoli_matrix_perm {n : Nat} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (sourceToffoli a b t hab hat hbt).matrix =
      Matrix.unitaryPerm (Register.toffoli a b t hab hat hbt) := by
  rw [sourceToffoli_matrix_native, nativeToffoli_matrix]

/-- The three-wire source circuit shares the certified native client's entire matrix. -/
theorem sourceToffoli_matrix :
    (sourceToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).matrix =
      toffoli.matrix := by
  rw [sourceToffoli_matrix_native, toffoli, positivePhases_matrix]

/-- All six source-order X/Z generator images have exact universal operator transport. -/
theorem sourceToffoli_intertwines (q : Fin 3) (b : Bool) :
    Intertwines (sourceToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide))
      (Assertion.atom q (if b then .x else .z)).denote (toffoliImage q b).denote := by
  unfold Intertwines
  rw [sourceToffoli_matrix]
  exact toffoli_intertwines q b

/-- The source circuit's six additive postconditions hold for every satisfying input vector. -/
theorem sourceToffoli_triple (q : Fin 3) (b : Bool) :
    Triple (sourceToffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide))
      (Pauli.at q (if b then .x else .z)).val (toffoliImage q b).denote := by
  simpa only [Assertion.denote_atom] using (sourceToffoli_intertwines q b).sound

end HeisenbergLogic.Applications
