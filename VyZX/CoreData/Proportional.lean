/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ZXCore
public import Mathlib.Tactic

/-! # Exact and scalar-sensitive diagram equivalence

All three relations compare actual denotations. Proportional factors are nonzero
complex numbers, with no unit-modulus requirement. The chosen-coordinate quotient
is a mathematical, noncomputable witness extractor, including the zero/zero case.
-/

@[expose] public section
namespace VyZX
namespace ZX

/-- Equality of complete matrices, retaining amplitude and phase. -/
def Exact {n m} (a b : ZX n m) : Prop := a.denote = b.denote

/-- Equality up to a specified nonzero complex factor. -/
def ProportionalBy {n m} (c : ℂ) (a b : ZX n m) : Prop :=
  a.denote = c • b.denote ∧ c ≠ 0

/-- Equality up to some nonzero complex factor. -/
def Proportional {n m} (a b : ZX n m) : Prop := ∃ c, ProportionalBy c a b

@[refl] theorem Exact.refl {n m} (a : ZX n m) : Exact a a := rfl
@[symm] theorem Exact.symm {n m} {a b : ZX n m} (h : Exact a b) : Exact b a := Eq.symm h
@[trans] theorem Exact.trans {n m} {a b c : ZX n m} (h : Exact a b)
    (k : Exact b c) : Exact a c := Eq.trans h k

theorem exact_iff_by_one {n m} (a b : ZX n m) :
    Exact a b ↔ ProportionalBy 1 a b := by simp [Exact, ProportionalBy]

theorem Exact.proportional {n m} {a b : ZX n m} (h : Exact a b) : Proportional a b :=
  ⟨1, (exact_iff_by_one a b).mp h⟩

@[refl] theorem Proportional.refl {n m} (a : ZX n m) : Proportional a a :=
  (Exact.refl a).proportional

theorem ProportionalBy.symm {n m} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : ProportionalBy c⁻¹ b a := by
  refine ⟨?_, inv_ne_zero h.2⟩
  rw [h.1, smul_smul, inv_mul_cancel₀ h.2, one_smul]

theorem ProportionalBy.trans {n m} {c d : ℂ} {a b e : ZX n m}
    (h : ProportionalBy c a b) (k : ProportionalBy d b e) :
    ProportionalBy (c * d) a e := by
  refine ⟨?_, mul_ne_zero h.2 k.2⟩
  rw [h.1, k.1, smul_smul]

@[symm] theorem Proportional.symm {n m} {a b : ZX n m} (h : Proportional a b) :
    Proportional b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c⁻¹, hc.symm⟩

@[trans] theorem Proportional.trans {n m} {a b e : ZX n m}
    (h : Proportional a b) (k : Proportional b e) : Proportional a e := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := k
  exact ⟨c*d, hc.trans hd⟩

def exactSetoid (n m : Nat) : Setoid (ZX n m) where
  r := Exact
  iseqv := ⟨Exact.refl, Exact.symm, Exact.trans⟩

def proportionalSetoid (n m : Nat) : Setoid (ZX n m) where
  r := Proportional
  iseqv := ⟨Proportional.refl, Proportional.symm, Proportional.trans⟩

theorem ProportionalBy.zero_iff {n m} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : a.denote = 0 ↔ b.denote = 0 := by
  rw [h.1, smul_eq_zero]
  simp [h.2]

theorem Proportional.zero_iff {n m} {a b : ZX n m} (h : Proportional a b) :
    a.denote = 0 ↔ b.denote = 0 := by
  obtain ⟨c, hc⟩ := h
  exact hc.zero_iff

theorem Exact.compose {n m k} {a a' : ZX n m} {b b' : ZX m k}
    (ha : Exact a a') (hb : Exact b b') : Exact (a.compose b) (a'.compose b') := by
  change b.denote * a.denote = b'.denote * a'.denote
  rw [ha, hb]

theorem Exact.stack {n m p q} {a a' : ZX n m} {b b' : ZX p q}
    (ha : Exact a a') (hb : Exact b b') : Exact (a.stack b) (a'.stack b') := by
  change tensor a.denote b.denote = tensor a'.denote b'.denote
  rw [ha, hb]

theorem ProportionalBy.compose {n m k} {c d : ℂ}
    {a a' : ZX n m} {b b' : ZX m k}
    (ha : ProportionalBy c a a') (hb : ProportionalBy d b b') :
    ProportionalBy (d*c) (a.compose b) (a'.compose b') := by
  refine ⟨?_, mul_ne_zero hb.2 ha.2⟩
  change b.denote * a.denote = (d*c) • (b'.denote * a'.denote)
  rw [ha.1, hb.1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem ProportionalBy.stack {n m p q} {c d : ℂ}
    {a a' : ZX n m} {b b' : ZX p q}
    (ha : ProportionalBy c a a') (hb : ProportionalBy d b b') :
    ProportionalBy (c*d) (a.stack b) (a'.stack b') := by
  refine ⟨?_, mul_ne_zero ha.2 hb.2⟩
  change tensor a.denote b.denote = (c*d) • tensor a'.denote b'.denote
  rw [ha.1, hb.1, tensor_smul_left, tensor_smul_right, smul_smul]

theorem Proportional.compose {n m k} {a a' : ZX n m} {b b' : ZX m k}
    (ha : Proportional a a') (hb : Proportional b b') :
    Proportional (a.compose b) (a'.compose b') := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  exact ⟨d*c,hc.compose hd⟩

theorem Proportional.stack {n m p q} {a a' : ZX n m} {b b' : ZX p q}
    (ha : Proportional a a') (hb : Proportional b b') :
    Proportional (a.stack b) (a'.stack b') := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  exact ⟨c*d,hc.stack hd⟩

theorem Exact.transpose {n m} {a b : ZX n m} (h : Exact a b) :
    Exact a.transpose b.transpose := by
  change a.transpose.denote = b.transpose.denote
  rw [denote_transpose, denote_transpose, h]

theorem Exact.adjoint {n m} {a b : ZX n m} (h : Exact a b) :
    Exact a.adjoint b.adjoint := by
  change a.adjoint.denote = b.adjoint.denote
  rw [denote_adjoint, denote_adjoint, h]

theorem Exact.conjugate {n m} {a b : ZX n m} (h : Exact a b) :
    Exact a.conjugate b.conjugate := by
  change a.conjugate.denote = b.conjugate.denote
  rw [denote_conjugate, denote_conjugate, h]

theorem ProportionalBy.transpose {n m} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : ProportionalBy c a.transpose b.transpose := by
  refine ⟨?_, h.2⟩
  rw [denote_transpose, denote_transpose, h.1, Matrix.transpose_smul]

theorem ProportionalBy.adjoint {n m} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : ProportionalBy (star c) a.adjoint b.adjoint := by
  refine ⟨?_, star_ne_zero.mpr h.2⟩
  rw [denote_adjoint, denote_adjoint, h.1, Matrix.conjTranspose_smul]

theorem ProportionalBy.conjugate {n m} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : ProportionalBy (star c) a.conjugate b.conjugate := by
  refine ⟨?_, star_ne_zero.mpr h.2⟩
  rw [denote_conjugate, denote_conjugate, h.1]
  ext y x
  simp [Matrix.map_apply]

theorem Proportional.transpose {n m} {a b : ZX n m} (h : Proportional a b) :
    Proportional a.transpose b.transpose := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.transpose⟩

theorem Proportional.adjoint {n m} {a b : ZX n m} (h : Proportional a b) :
    Proportional a.adjoint b.adjoint := by
  obtain ⟨c,hc⟩ := h
  exact ⟨star c,hc.adjoint⟩

theorem Proportional.conjugate {n m} {a b : ZX n m} (h : Proportional a b) :
    Proportional a.conjugate b.conjugate := by
  obtain ⟨c,hc⟩ := h
  exact ⟨star c,hc.conjugate⟩

theorem Exact.colorSwap {n m} {a b : ZX n m} (h : Exact a b) :
    Exact a.colorSwap b.colorSwap := by
  change a.colorSwap.denote = b.colorSwap.denote
  rw [denote_colorSwap, denote_colorSwap, h]

theorem ProportionalBy.colorSwap {n m} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : ProportionalBy c a.colorSwap b.colorSwap := by
  refine ⟨?_, h.2⟩
  rw [denote_colorSwap, denote_colorSwap, h.1, Matrix.mul_smul, Matrix.smul_mul]

theorem Proportional.colorSwap {n m} {a b : ZX n m} (h : Proportional a b) :
    Proportional a.colorSwap b.colorSwap := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.colorSwap⟩

/-- A chosen nonzero entry when one exists; the vacuum assignment is a fallback. -/
noncomputable def matrixPivot {n m} (A : Operator n m) :
    SQIR.Register m × SQIR.Register n := by
  classical
  exact if h : ∃ p : SQIR.Register m × SQIR.Register n, A p.1 p.2 ≠ 0 then
    Classical.choose h else (fun _ => false, fun _ => false)

theorem matrixPivot_nonzero {n m} (A : Operator n m) (hA : A ≠ 0) :
    A (matrixPivot A).1 (matrixPivot A).2 ≠ 0 := by
  classical
  have he : ∃ p : SQIR.Register m × SQIR.Register n, A p.1 p.2 ≠ 0 := by
    by_contra h
    apply hA
    ext y x
    by_contra hne
    exact h ⟨(y,x), hne⟩
  simpa [matrixPivot, he] using Classical.choose_spec he

/-- Nonzero target denotations make the proportional factor unique. -/
theorem ProportionalBy.factor_unique {n m} {c d : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) (k : ProportionalBy d a b) (hb : b.denote ≠ 0) :
    c = d := by
  have hp := matrixPivot_nonzero b.denote hb
  apply mul_right_cancel₀ hp
  have he := congrArg (fun M : Operator n m =>
    M (matrixPivot b.denote).1 (matrixPivot b.denote).2) (Eq.trans (Eq.symm h.1) k.1)
  simpa only [Matrix.smul_apply, smul_eq_mul] using he

/-- Total chosen-coordinate quotient, returning one when the ratio vanishes. -/
noncomputable def quotient {n m} (a b : ZX n m) : ℂ := by
  classical
  let p := matrixPivot b.denote
  let c := a.denote p.1 p.2 / b.denote p.1 p.2
  exact if c = 0 then 1 else c

theorem quotient_nonzero {n m} (a b : ZX n m) : quotient a b ≠ 0 := by
  classical
  dsimp only [quotient]
  split_ifs <;> simp_all

/-- Every semantic proportionality has the total quotient as a valid witness. -/
theorem Proportional.by_quotient {n m} {a b : ZX n m} (h : Proportional a b) :
    ProportionalBy (quotient a b) a b := by
  classical
  obtain ⟨c, hc, hcn⟩ := h
  by_cases hb : b.denote = 0
  · refine ⟨?_, quotient_nonzero _ _⟩
    simp [hc, hb]
  · have hp := matrixPivot_nonzero b.denote hb
    have hr : a.denote (matrixPivot b.denote).1 (matrixPivot b.denote).2 /
        b.denote (matrixPivot b.denote).1 (matrixPivot b.denote).2 = c := by
      rw [hc]
      simp [Matrix.smul_apply, smul_eq_mul, hp]
    have hq : quotient a b = c := by simp [quotient, hr, hcn]
    exact ⟨by rw [hq]; exact hc, by rw [hq]; exact hcn⟩

theorem proportional_iff_by_quotient {n m} (a b : ZX n m) :
    Proportional a b ↔ ProportionalBy (quotient a b) a b :=
  ⟨Proportional.by_quotient, fun h => ⟨_,h⟩⟩

/-- Extract a scalar witness without expanding matrices at every consumer. -/
noncomputable def proportionalWitness {n m} {a b : ZX n m} (h : Proportional a b) :
    {c : ℂ // ProportionalBy c a b} := ⟨quotient a b, h.by_quotient⟩

/-- The source soundness statement unfolds the semantic proportionality relation. -/
theorem soundness {n m} {a b : ZX n m} (h : Proportional a b) :
    ∃ c : ℂ, a.denote = c • b.denote ∧ c ≠ 0 := h

end ZX
end VyZX
