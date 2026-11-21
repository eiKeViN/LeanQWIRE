/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Ancilla
public import ForPhyslib.QuantumInfo.Channels.SourcePreservation

/-! # Preparation and cleanup of arbitrary quantum registers -/

@[expose] public section

namespace LeanQWIRE

/-- Prepare each qubit in the stated computational-basis value. -/
def Circuit.prepareBasis : (w : Wire) → w.IsQuantum → w.Basis → Circuit .unit w
  | .unit, _, _ => .id .unit
  | .bit, h, _ => h.elim
  | .qubit, _, b => .gate (.init b)
  | .tensor a b, h, v =>
    .seq (.relabel (WireIso.unitLeft .unit).symm)
      (.par (prepareBasis a h.1 v.1) (prepareBasis b h.2 v.2))

/-- Assert every prepared qubit and consume the complete register. -/
def Circuit.assertBasis : (w : Wire) → w.IsQuantum → w.Basis → Circuit w .unit
  | .unit, _, _ => .id .unit
  | .bit, h, _ => h.elim
  | .qubit, _, b => .gate (.assert b)
  | .tensor a b, h, v =>
    .seq (.par (assertBasis a h.1 v.1) (assertBasis b h.2 v.2))
      (.relabel (.unitLeft .unit))

theorem Circuit.prepareBasis_denote (w : Wire) (h : w.IsQuantum) (v : w.Basis)
    (mode : Mode) : (prepareBasis w h v).denote mode = MatrixMap.prepareBasis v := by
  induction w with
  | unit =>
    ext ρ i j
    cases v; cases i; cases j
    simp [prepareBasis, denote]
  | bit => exact h.elim
  | qubit => rfl
  | tensor a b iha ihb =>
    rcases v with ⟨v₁, v₂⟩
    ext ρ ⟨i, k⟩ ⟨j, l⟩
    simp only [prepareBasis, denote, LinearMap.comp_apply, iha, ihb]
    rw [MatrixMap.kron_def]
    simp [MatrixMap.prepareBasis_apply, Matrix.single, MatrixMap.submatrix, WireIso.basis,
      ite_and, Prod.mk.injEq]
    split_ifs <;> simp_all

theorem Circuit.assertBasis_denote_asserted (w : Wire) (h : w.IsQuantum) (v : w.Basis) :
    (assertBasis w h v).denote .asserted = MatrixMap.submatrix ℂ (fun _ : Unit => v) := by
  induction w with
  | unit =>
    ext ρ i j
    cases v; cases i; cases j; rfl
  | bit => exact h.elim
  | qubit => rfl
  | tensor a b iha ihb =>
    simp only [assertBasis, denote, iha, ihb, MatrixMap.submatrix_kron_submatrix,
      MatrixMap.submatrix_comp]
    rfl

theorem Circuit.assertBasis_denote_safe (w : Wire) (h : w.IsQuantum) (v : w.Basis) :
    (assertBasis w h v).denote .safe = MatrixMap.traceToUnit := by
  induction w with
  | unit =>
    ext ρ i j
    cases v; cases i; cases j
    simp [assertBasis, denote, Matrix.trace]
  | bit => exact h.elim
  | qubit => rfl
  | tensor a b iha ihb =>
    ext ρ i j
    cases i; cases j
    simp only [assertBasis, denote, LinearMap.comp_apply, iha, ihb]
    rw [MatrixMap.submatrix_apply]
    change MatrixMap.kron MatrixMap.traceToUnit MatrixMap.traceToUnit ρ ((), ()) ((), ()) = _
    rw [MatrixMap.kron_def]
    simp [MatrixMap.traceToUnit_apply, Matrix.trace, Matrix.single, Fintype.sum_prod_type,
      ite_and]

/-- Allocate a workspace, execute a circuit, and assert that the workspace has been restored. -/
def Circuit.withWorkspace (data work : Wire) (hw : work.IsQuantum) (clean : work.Basis)
    (c : Circuit (.tensor data work) (.tensor data work)) : Circuit data data :=
  .seq (.relabel (WireIso.unitRight data).symm)
    (.seq (.par (.id data) (prepareBasis work hw clean))
      (.seq c (.seq (.par (.id data) (assertBasis work hw clean))
        (.relabel (.unitRight data)))))

set_option maxRecDepth 4096 in
/-- A clean-subspace reversible specification implies the full quantum oracle specification. -/
theorem Circuit.withWorkspace_denote (data work : Wire) (hw : work.IsQuantum)
    (clean : work.Basis) (c : Circuit (.tensor data work) (.tensor data work))
    (e : Equiv.Perm (data.Basis × work.Basis)) (f : Equiv.Perm data.Basis)
    (hc : ∀ mode, c.denote mode = MatrixMap.submatrix ℂ e.symm)
    (he : ∀ x, e (x, clean) = (f x, clean)) (mode : Mode) :
    (withWorkspace data work hw clean c).denote mode = MatrixMap.submatrix ℂ f.symm := by
  have hclean := MatrixMap.prepare_permute_cleanup_right e clean f he
  have mid :
      (MatrixMap.kron (LinearMap.id : MatrixMap data.Basis data.Basis ℂ)
        ((assertBasis work hw clean).denote mode)).comp
        ((c.denote mode).comp
          (MatrixMap.kron (LinearMap.id : MatrixMap data.Basis data.Basis ℂ)
            ((prepareBasis work hw clean).denote mode))) =
      MatrixMap.submatrix ℂ (fun p : data.Basis × Unit => (f.symm p.1, ())) := by
    rw [hc, prepareBasis_denote]
    cases mode with
    | safe => rw [assertBasis_denote_safe]; exact hclean.1
    | asserted => rw [assertBasis_denote_asserted]; exact hclean.2
  simp only [withWorkspace, denote]
  ext ρ i j
  exact congrArg (fun F : MatrixMap (data.Basis × Unit) (data.Basis × Unit) ℂ =>
    F ((MatrixMap.submatrix ℂ (WireIso.unitRight data).symm.basis.symm) ρ)
      (i, ()) (j, ())) mid

/-- The workspace-cleaning wrapper satisfies ReQWIRE's ancilla validity contract. -/
theorem Circuit.withWorkspace_valid (data work : Wire) (hw : work.IsQuantum)
    (clean : work.Basis) (c : Circuit (.tensor data work) (.tensor data work))
    (e : Equiv.Perm (data.Basis × work.Basis)) (f : Equiv.Perm data.Basis)
    (hc : ∀ mode, c.denote mode = MatrixMap.submatrix ℂ e.symm)
    (he : ∀ x, e (x, clean) = (f x, clean)) :
    (withWorkspace data work hw clean c).ValidAncilla := by
  rw [ValidAncilla, withWorkspace_denote data work hw clean c e f hc he,
    withWorkspace_denote data work hw clean c e f hc he]

end LeanQWIRE
