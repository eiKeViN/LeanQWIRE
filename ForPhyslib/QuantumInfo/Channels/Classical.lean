/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.Channels.MatrixMap
public import ForMathlib.Data.Matrix.Support

/-! # Support relations preserved by matrix maps

A relation specifies which matrix entries may be nonzero. Preservation of such support relations
is stable under sums, composition and tensor products, including inputs with correlations between
the two tensor factors.
-/

@[expose] public section


namespace MatrixMap

variable {A B C D R : Type*} [CommSemiring R]

/-- A matrix map sends every matrix with the source support relation to a matrix with the target
support relation. This condition applies to arbitrary matrices, without normalization. -/
def PreservesSupport (r : A → A → Prop) (s : B → B → Prop) (M : MatrixMap A B R) : Prop :=
  ∀ ρ, Matrix.IsSupportedBy r ρ → Matrix.IsSupportedBy s (M ρ)

variable {rA : A → A → Prop} {rB : B → B → Prop} {rC : C → C → Prop}
    {rD : D → D → Prop}

/-- The identity map preserves any support relation. -/
theorem preservesSupport_id : PreservesSupport rA rA (LinearMap.id : MatrixMap A A R) :=
  fun _ h => h

/-- The zero map preserves any pair of support relations. -/
theorem preservesSupport_zero : PreservesSupport rA rB (0 : MatrixMap A B R) :=
  fun _ _ => Matrix.isSupportedBy_zero

/-- Addition preserves the same support contract. -/
theorem PreservesSupport.add {M N : MatrixMap A B R}
    (hM : PreservesSupport rA rB M) (hN : PreservesSupport rA rB N) :
    PreservesSupport rA rB (M + N) :=
  fun ρ hρ => (hM ρ hρ).add (hN ρ hρ)

/-- Sequential maps preserve the composite support contract. -/
theorem PreservesSupport.comp {M : MatrixMap A B R} {N : MatrixMap B C R}
    (hM : PreservesSupport rA rB M) (hN : PreservesSupport rB rC N) :
    PreservesSupport rA rC (N.comp M) :=
  fun ρ hρ => hN (M ρ) (hM ρ hρ)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq C]

/-- Tensor products preserve product support relations even on correlated inputs. -/
theorem preservesSupport_kron {M : MatrixMap A B R} {N : MatrixMap C D R}
    (hM : PreservesSupport rA rB M) (hN : PreservesSupport rC rD N) :
    PreservesSupport (fun x y => rA x.1 y.1 ∧ rC x.2 y.2)
      (fun x y => rB x.1 y.1 ∧ rD x.2 y.2) (M.kron N) := by
  intro ρ hρ ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ hbd
  rw [kron_def]
  apply Finset.sum_eq_zero
  intro a₁ _
  apply Finset.sum_eq_zero
  intro a₂ _
  apply Finset.sum_eq_zero
  intro c₁ _
  apply Finset.sum_eq_zero
  intro c₂ _
  by_cases ha : rA a₁ a₂
  · by_cases hc : rC c₁ c₂
    · by_cases hb : rB b₁ b₂
      · have hd : ¬ rD d₁ d₂ := fun hd => hbd ⟨hb, hd⟩
        rw [hN _ (Matrix.isSupportedBy_single hc 1) d₁ d₂ hd]
        simp
      · rw [hM _ (Matrix.isSupportedBy_single ha 1) b₁ b₂ hb]
        simp
    · rw [hρ (a₁, c₁) (a₂, c₂) (fun h => hc h.2)]
      simp
  · rw [hρ (a₁, c₁) (a₂, c₂) (fun h => ha h.1)]
    simp

end MatrixMap
