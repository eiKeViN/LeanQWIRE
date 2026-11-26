/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Binary
public import HeisenbergLogic.Logic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Ring.List

/-! # Stabilizer projectors and fixed-space dimension

Common +1 spaces are genuine complex submodules. The projector is the ordered product of
the factors `(I + A)/2`; it projects onto the common space for commuting involutions.
Its trace is evaluated through sublist products, retaining their exact scalar phases.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer

variable {n : Nat}

/-- The common +1 eigenspace of an ordered phase-aware generator family. -/
def fixedSpace (rows : List (PhasedPauli n)) : Submodule ℂ (SQIR.Register n → ℂ) where
  carrier := {ψ | ∀ r ∈ rows, Satisfies r.matrix ψ}
  zero_mem' := by intro r hr; simp [Satisfies]
  add_mem' := by
    intro ψ φ hψ hφ r hr
    change r.matrix.mulVec (ψ + φ) = ψ + φ
    rw [Matrix.mulVec_add]
    exact congrArg₂ (· + ·) (hψ r hr) (hφ r hr)
  smul_mem' := by
    intro a ψ hψ r hr
    change r.matrix.mulVec (a • ψ) = a • ψ
    rw [Matrix.mulVec_smul]
    exact congrArg (a • ·) (hψ r hr)

@[simp] theorem mem_fixedSpace (rows : List (PhasedPauli n)) (ψ : SQIR.Register n → ℂ) :
    ψ ∈ fixedSpace rows ↔ ∀ r ∈ rows, Satisfies r.matrix ψ := Iff.rfl

/-- The exact ordered product of a list of phased Pauli rows. -/
abbrev rowProduct : List (PhasedPauli n) → PhasedPauli n := Binary.productRows

@[simp] theorem matrix_rowProduct (rows : List (PhasedPauli n)) :
    (rowProduct rows).matrix = (rows.map PhasedPauli.matrix).prod := by
  exact Binary.matrix_productRows rows

/-- The simultaneous projection, using the source generators in their given order. -/
noncomputable def projector : List (PhasedPauli n) → Operator n
  | [] => 1
  | r :: rows => (2 : ℂ)⁻¹ • ((1 + r.matrix) * projector rows)

private theorem fixes_projector (rows : List (PhasedPauli n)) (ψ : SQIR.Register n → ℂ)
    (h : ψ ∈ fixedSpace rows) : (projector rows).mulVec ψ = ψ := by
  induction rows with
  | nil => simp [projector]
  | cons r rows ih =>
    have hr : r.matrix.mulVec ψ = ψ := h r (by simp)
    have ht : ψ ∈ fixedSpace rows := fun s hs => h s (by simp [hs])
    simp only [projector, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ih ht, Matrix.add_mulVec, Matrix.one_mulVec, hr]
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

private theorem generator_mul_projector (rows : List (PhasedPauli n))
    (hinv : ∀ r ∈ rows, r.matrix * r.matrix = 1)
    (hcomm : ∀ r ∈ rows, ∀ s ∈ rows, Commute r.matrix s.matrix)
    (r : PhasedPauli n) (hr : r ∈ rows) : r.matrix * projector rows = projector rows := by
  induction rows with
  | nil => simp at hr
  | cons a rows ih =>
    have ha : a.matrix * a.matrix = 1 := hinv a (by simp)
    have hinv' : ∀ s ∈ rows, s.matrix * s.matrix = 1 := fun s hs => hinv s (by simp [hs])
    have hc' : ∀ s ∈ rows, ∀ t ∈ rows, Commute s.matrix t.matrix :=
      fun s hs t ht => hcomm s (by simp [hs]) t (by simp [ht])
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [projector, mul_smul_comm, ← mul_assoc, mul_add, mul_one, ha]
      rw [add_comm r.matrix 1]
    · have hc := hcomm r (by simp [hr]) a (by simp)
      have ht := ih hinv' hc' hr
      simp only [projector, mul_smul_comm, mul_add, mul_one, ← mul_assoc]
      rw [hc.eq]
      simp only [mul_assoc, ht, add_mul, one_mul]

/-- Commuting involutions project onto exactly their common +1 space. -/
theorem isProj_projector (rows : List (PhasedPauli n))
    (hinv : ∀ r ∈ rows, r.matrix * r.matrix = 1)
    (hcomm : ∀ r ∈ rows, ∀ s ∈ rows, Commute r.matrix s.matrix) :
    LinearMap.IsProj (fixedSpace rows) (projector rows).toLin' := by
  constructor
  · intro ψ r hr
    change r.matrix.mulVec ((projector rows).mulVec ψ) = (projector rows).mulVec ψ
    rw [Matrix.mulVec_mulVec, generator_mul_projector rows hinv hcomm r hr]
  · intro ψ hψ
    exact fixes_projector rows ψ hψ

/-- The projector's range is the common fixed space; inconsistent families give the zero range. -/
theorem range_projector (rows : List (PhasedPauli n))
    (hinv : ∀ r ∈ rows, r.matrix * r.matrix = 1)
    (hcomm : ∀ r ∈ rows, ∀ s ∈ rows, Commute r.matrix s.matrix) :
    LinearMap.range (projector rows).toLin' = fixedSpace rows :=
  (isProj_projector rows hinv hcomm).range

/-- The unscaled sum of all ordered subproducts, including the empty product once. -/
noncomputable def subproductSum (rows : List (PhasedPauli n)) : Operator n :=
  (rows.sublists.map (fun sub => (rowProduct sub).matrix)).sum

private theorem subproductSum_cons (r : PhasedPauli n) (rows : List (PhasedPauli n)) :
    subproductSum (r :: rows) = subproductSum rows + r.matrix * subproductSum rows := by
  have hp := (List.sublists_cons_perm_append r rows).map
    (fun sub => (rowProduct sub).matrix)
  unfold subproductSum
  rw [hp.sum_eq]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
    rowProduct, Binary.productRows, PhasedPauli.matrix_mul, List.sum_map_mul_left]

/-- Distributing every projector factor yields all ordered generator subproducts. -/
theorem projector_eq_subproductSum (rows : List (PhasedPauli n)) :
    projector rows = ((2 : ℂ)⁻¹ ^ rows.length) • subproductSum rows := by
  induction rows with
  | nil => simp [projector, subproductSum]
  | cons r rows ih =>
    rw [projector, ih, mul_smul_comm, smul_smul, subproductSum_cons]
    simp only [List.length_cons, pow_succ, mul_comm ((2 : ℂ)⁻¹ ^ rows.length) (2 : ℂ)⁻¹]
    rw [add_mul, one_mul]

private theorem trace_sum (matrices : List (Operator n)) :
    Matrix.trace matrices.sum = (matrices.map Matrix.trace).sum := by
  induction matrices with
  | nil => simp
  | cons A matrices ih => simp [Matrix.trace_add, ih]

/-- Binary independence is used only through the nonempty-subproduct trace consequence. -/
def TraceIndependent (rows : List (PhasedPauli n)) : Prop :=
  ∀ sub, List.Sublist sub rows → sub ≠ [] → Matrix.trace (rowProduct sub).matrix = 0

private theorem trace_subproductSum (rows : List (PhasedPauli n))
    (h : TraceIndependent rows) : Matrix.trace (subproductSum rows) = (2 : ℂ) ^ n := by
  induction rows with
  | nil => simp [subproductSum, Matrix.trace_one]
  | cons r rows ih =>
    have ht : TraceIndependent rows :=
      fun sub hs hn => h sub (hs.cons r) hn
    have hz : (rows.sublists.map (fun sub => Matrix.trace (r.mul (rowProduct sub)).matrix)).sum = 0 := by
      apply List.sum_eq_zero
      intro value hv
      obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hv
      exact h (r :: sub) ((List.mem_sublists.mp hsub).cons_cons r) (by simp)
    have hp := (List.sublists_cons_perm_append r rows).map
      (fun sub => Matrix.trace (rowProduct sub).matrix)
    unfold subproductSum
    rw [trace_sum, List.map_map]
    change (List.map (fun sub => Matrix.trace (rowProduct sub).matrix)
      (r :: rows).sublists).sum = _
    rw [hp.sum_eq]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      rowProduct, Binary.productRows, hz, add_zero]
    simpa only [subproductSum, trace_sum, List.map_map, Function.comp_def] using ih ht

/-- The trace of the joint projection of an independent family is `2^(n-r)`. -/
theorem trace_projector (rows : List (PhasedPauli n)) (h : TraceIndependent rows)
    (hr : rows.length ≤ n) : Matrix.trace (projector rows) = (2 : ℂ) ^ (n - rows.length) := by
  rw [projector_eq_subproductSum, Matrix.trace_smul, trace_subproductSum rows h, smul_eq_mul]
  rw [inv_pow, inv_mul_eq_div]
  simpa only [div_eq_mul_inv] using (pow_sub₀ (2 : ℂ) (by norm_num) hr).symm

/-- Independent commuting involutions have a joint +1 space of dimension `2^(n-r)`.
The trace-independence premise is discharged from binary linear independence for Pauli rows. -/
theorem finrank_fixedSpace_of_traceIndependent (rows : List (PhasedPauli n))
    (hinv : ∀ r ∈ rows, r.matrix * r.matrix = 1)
    (hcomm : ∀ r ∈ rows, ∀ s ∈ rows, Commute r.matrix s.matrix)
    (htrace : TraceIndependent rows) (hr : rows.length ≤ n) :
    Module.finrank ℂ (fixedSpace rows) = 2 ^ (n - rows.length) := by
  have ht := (isProj_projector rows hinv hcomm).trace
  rw [Matrix.trace_toLin'_eq, trace_projector rows htrace hr] at ht
  exact_mod_cast ht.symm

/-- The trace premise follows from ordinary linear independence of the binary Pauli words. -/
theorem traceIndependent_of_linearIndependent (rows : List (PhasedPauli n))
    (h : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary)) :
    TraceIndependent rows := by
  intro sub hs hn
  exact Binary.trace_productRows_eq_zero h hs hn

/-- Physical stabilizer rows carry real scalar signs, retaining + and - distinctly. -/
def RealPhase (r : PhasedPauli n) : Prop := r.phase = 0 ∨ r.phase = 2

theorem matrix_sq_of_realPhase (r : PhasedPauli n) (h : RealPhase r) :
    r.matrix * r.matrix = 1 := by
  rcases h with hp | hp <;>
    simp [PhasedPauli.matrix, hp, pow_succ]

/-- The source stabilizer dimension theorem, including the empty family and vacuum.
Binary independence, commuting rows and real signs rule out contradictory scalar products. -/
theorem finrank_fixedSpace (rows : List (PhasedPauli n))
    (hind : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary))
    (hphase : ∀ r ∈ rows, RealPhase r)
    (hcomm : ∀ r ∈ rows, ∀ s ∈ rows, Commute r.matrix s.matrix)
    (hr : rows.length ≤ n) :
    Module.finrank ℂ (fixedSpace rows) = 2 ^ (n - rows.length) :=
  finrank_fixedSpace_of_traceIndependent rows
    (fun r hr => matrix_sq_of_realPhase r (hphase r hr)) hcomm
    (traceIndependent_of_linearIndependent rows hind) hr

/-- Checked finite independence and commutation discharge the corresponding semantic premises. -/
theorem finrank_fixedSpace_of_checks (rows : List (PhasedPauli n))
    (hind : Binary.checkIndependent rows.get = true)
    (hcomm : Binary.checkCommuting rows.get = true)
    (hphase : ∀ r ∈ rows, RealPhase r) (hr : rows.length ≤ n) :
    Module.finrank ℂ (fixedSpace rows) = 2 ^ (n - rows.length) := by
  apply finrank_fixedSpace rows ((Binary.checkIndependent_eq_true rows.get).mp hind) hphase
  · intro r hr s hs
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hs
    exact Binary.checkCommuting_sound rows.get hcomm i j
  · exact hr

/-- A full independent stabilizer family determines a one-dimensional complex subspace. -/
theorem finrank_fixedSpace_eq_one (rows : List (PhasedPauli n))
    (hind : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary))
    (hphase : ∀ r ∈ rows, RealPhase r)
    (hcomm : ∀ r ∈ rows, ∀ s ∈ rows, Commute r.matrix s.matrix)
    (hr : rows.length = n) : Module.finrank ℂ (fixedSpace rows) = 1 := by
  rw [finrank_fixedSpace rows hind hphase hcomm hr.le, hr, Nat.sub_self, pow_zero]

end HeisenbergLogic.Stabilizer
