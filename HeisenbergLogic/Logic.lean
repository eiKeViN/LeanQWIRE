/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Pauli.Basic

/-! # Heisenberg operator judgments and their Hoare semantics

An assertion denotes the +1 eigenspace of an operator. The stronger `Intertwines` judgment
transports the complete operator through the actual SQIR circuit and implies the associated
Hoare triple. Its algebraic rules do not require Hermiticity or normalized input vectors.

Addition, scaling and multiplication are rules for `Intertwines`, not for arbitrary semantic
triples: a +1 eigenspace alone need not determine its operator.
-/

@[expose] public section

namespace HeisenbergLogic

variable {n : Nat}

/-- A vector satisfies an operator assertion when it belongs to its +1 eigenspace. -/
def Satisfies (A : Operator n) (ψ : SQIR.Register n → ℂ) : Prop := A.mulVec ψ = ψ

/-- Simultaneous satisfaction is conjunction, without an assertion of operator commutation. -/
def SatisfiesAll (As : List (Operator n)) (ψ : SQIR.Register n → ℂ) : Prop :=
  ∀ A ∈ As, Satisfies A ψ

@[simp] theorem satisfies_one (ψ : SQIR.Register n → ℂ) : Satisfies 1 ψ := by
  simp [Satisfies]

@[simp] theorem satisfies_zero_vector (A : Operator n) : Satisfies A 0 := by
  simp [Satisfies]

@[simp] theorem satisfiesAll_nil (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll ([] : List (Operator n)) ψ := by
  simp [SatisfiesAll]

@[simp] theorem satisfiesAll_cons (A : Operator n) (As : List (Operator n))
    (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll (A :: As) ψ ↔ Satisfies A ψ ∧ SatisfiesAll As ψ := by
  simp [SatisfiesAll]

/-- Two simultaneous fixed-point assertions imply their ordered product assertion. -/
theorem Satisfies.mul {A B : Operator n} {ψ : SQIR.Register n → ℂ}
    (hA : Satisfies A ψ) (hB : Satisfies B ψ) : Satisfies (A * B) ψ := by
  unfold Satisfies at *
  rw [← Matrix.mulVec_mulVec, hB, hA]

/-- Hoare validity for the +1 eigenspaces of the input and output operators. -/
def Triple (c : SQIR.Circuit n) (A B : Operator n) : Prop :=
  ∀ ψ, Satisfies A ψ → Satisfies B (c.matrix.val.mulVec ψ)

/-- Hoare validity for a conjunction of input and output operator assertions. -/
def TripleAll (c : SQIR.Circuit n) (As Bs : List (Operator n)) : Prop :=
  ∀ ψ, SatisfiesAll As ψ → SatisfiesAll Bs (c.matrix.val.mulVec ψ)

/-- Exact intertwining of assertion operators through SQIR's actual circuit matrix. -/
def Intertwines (c : SQIR.Circuit n) (A B : Operator n) : Prop :=
  c.matrix.val * A = B * c.matrix.val

@[simp] theorem intertwines_singleton (g : SQIR.Gate n) (A B : Operator n) :
    Intertwines [g] A B ↔ g.matrix.val * A = B * g.matrix.val := by
  simp [Intertwines]

namespace Intertwines

/-- Transport every eigenspace, including eigenvalues other than +1. -/
theorem map_eigenvector {c : SQIR.Circuit n} {A B : Operator n}
    (h : Intertwines c A B) {ψ : SQIR.Register n → ℂ} {a : ℂ}
    (hψ : A.mulVec ψ = a • ψ) :
    B.mulVec (c.matrix.val.mulVec ψ) = a • c.matrix.val.mulVec ψ := by
  unfold Intertwines at h
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, hψ,
    Matrix.mulVec_smul]

/-- Exact operator transport is sound for the source's +1-eigenspace Hoare semantics. -/
theorem sound {c : SQIR.Circuit n} {A B : Operator n}
    (h : Intertwines c A B) : Triple c A B := by
  intro ψ hψ
  unfold Satisfies at *
  have he : A.mulVec ψ = (1 : ℂ) • ψ := by simpa using hψ
  simpa using h.map_eigenvector he

/-- Equivalent forward conjugation: the output operator is `U A U†`. -/
theorem iff_conjugation (c : SQIR.Circuit n) (A B : Operator n) :
    Intertwines c A B ↔ c.matrix.val * A * c.matrix.val.conjTranspose = B := by
  have hleft : c.matrix.val.conjTranspose * c.matrix.val = 1 := c.matrix.2.1
  have hright : c.matrix.val * c.matrix.val.conjTranspose = 1 := c.matrix.2.2
  constructor
  · intro h
    unfold Intertwines at h
    rw [h, mul_assoc, hright, mul_one]
  · intro h
    unfold Intertwines
    calc
      c.matrix.val * A = c.matrix.val * A *
          (c.matrix.val.conjTranspose * c.matrix.val) := by rw [hleft, mul_one]
      _ = (c.matrix.val * A * c.matrix.val.conjTranspose) * c.matrix.val := by
        simp only [mul_assoc]
      _ = B * c.matrix.val := by rw [h]

theorem skip (A : Operator n) : Intertwines [] A A := by
  simp [Intertwines]

theorem one (c : SQIR.Circuit n) : Intertwines c 1 1 := by
  simp [Intertwines]

theorem zero (c : SQIR.Circuit n) : Intertwines c 0 0 := by
  simp [Intertwines]

/-- Circuit append follows execution order: `c` runs before `d`. -/
theorem seq {c d : SQIR.Circuit n} {A B C : Operator n}
    (hc : Intertwines c A B) (hd : Intertwines d B C) :
    Intertwines (c ++ d) A C := by
  unfold Intertwines at *
  rw [SQIR.Circuit.matrix_append]
  change (d.matrix.val * c.matrix.val) * A = C * (d.matrix.val * c.matrix.val)
  rw [mul_assoc, hc, ← mul_assoc, hd, mul_assoc]

theorem add {c : SQIR.Circuit n} {A B A' B' : Operator n}
    (h : Intertwines c A B) (h' : Intertwines c A' B') :
    Intertwines c (A + A') (B + B') := by
  unfold Intertwines at *
  rw [mul_add, h, h', add_mul]

theorem smul {c : SQIR.Circuit n} {A B : Operator n}
    (h : Intertwines c A B) (a : ℂ) : Intertwines c (a • A) (a • B) := by
  unfold Intertwines at *
  simp only [mul_smul_comm, smul_mul_assoc, h]

theorem neg {c : SQIR.Circuit n} {A B : Operator n}
    (h : Intertwines c A B) : Intertwines c (-A) (-B) := by
  unfold Intertwines at *
  rw [mul_neg, neg_mul, h]

theorem sub {c : SQIR.Circuit n} {A B A' B' : Operator n}
    (h : Intertwines c A B) (h' : Intertwines c A' B') :
    Intertwines c (A - A') (B - B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Multiplication preserves factor order; the operators need not commute. -/
theorem mul {c : SQIR.Circuit n} {A B A' B' : Operator n}
    (h : Intertwines c A B) (h' : Intertwines c A' B') :
    Intertwines c (A * A') (B * B') := by
  unfold Intertwines at *
  rw [← mul_assoc, h, mul_assoc, h', ← mul_assoc]

end Intertwines

namespace Triple

theorem skip (A : Operator n) : Triple [] A A := (Intertwines.skip A).sound

/-- Sequential composition of semantic triples needs no complete operator correspondence. -/
theorem seq {c d : SQIR.Circuit n} {A B C : Operator n}
    (hc : Triple c A B) (hd : Triple d B C) : Triple (c ++ d) A C := by
  intro ψ hψ
  have h := hd _ (hc ψ hψ)
  unfold Satisfies at h ⊢
  rw [SQIR.Circuit.matrix_append]
  change C.mulVec ((d.matrix.val * c.matrix.val).mulVec ψ) =
    (d.matrix.val * c.matrix.val).mulVec ψ
  simpa only [Matrix.mulVec_mulVec] using h

/-- Strengthen the input eigenspace and weaken the output eigenspace. -/
theorem consequence {c : SQIR.Circuit n} {A B A' B' : Operator n}
    (h : Triple c A B)
    (hpre : ∀ ψ, Satisfies A' ψ → Satisfies A ψ)
    (hpost : ∀ ψ, Satisfies B ψ → Satisfies B' ψ) : Triple c A' B' := by
  intro ψ hψ
  exact hpost _ (h ψ (hpre ψ hψ))

end Triple

namespace TripleAll

theorem nil (c : SQIR.Circuit n) : TripleAll c [] [] := by
  intro ψ _
  exact satisfiesAll_nil _

/-- Combine Hoare triples as simultaneous assertions on the same input vector. -/
theorem cons {c : SQIR.Circuit n} {A B : Operator n} {As Bs : List (Operator n)}
    (h : Triple c A B) (hs : TripleAll c As Bs) :
    TripleAll c (A :: As) (B :: Bs) := by
  intro ψ hψ
  rw [satisfiesAll_cons] at hψ ⊢
  exact ⟨h ψ hψ.1, hs ψ hψ.2⟩

theorem skip (As : List (Operator n)) : TripleAll [] As As := by
  intro ψ hψ
  change SatisfiesAll As ((1 : Operator n).mulVec ψ)
  simpa only [Matrix.one_mulVec] using hψ

theorem seq {c d : SQIR.Circuit n} {As Bs Cs : List (Operator n)}
    (hc : TripleAll c As Bs) (hd : TripleAll d Bs Cs) :
    TripleAll (c ++ d) As Cs := by
  intro ψ hψ
  have h := hd _ (hc ψ hψ)
  rw [SQIR.Circuit.matrix_append]
  change SatisfiesAll Cs ((d.matrix.val * c.matrix.val).mulVec ψ)
  simpa only [Matrix.mulVec_mulVec] using h

end TripleAll

end HeisenbergLogic
