/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.SemanticCore
public import VyZX.CoreData.HadamardGenerators

/-! # Intrinsically typed ZX diagrams

Only the source's ten diagram constructors are primitives. Composition executes
its left argument first. General matrix and scalar values are not syntax leaves.
-/

@[expose] public section
namespace VyZX

open scoped Matrix

inductive ZX : Nat → Nat → Type where
  | empty : ZX 0 0
  | cup : ZX 0 2
  | cap : ZX 2 0
  | swap : ZX 2 2
  | wire : ZX 1 1
  | box : ZX 1 1
  | xSpider (n m : Nat) (α : ℝ) : ZX n m
  | zSpider (n m : Nat) (α : ℝ) : ZX n m
  | stack {n₀ m₀ n₁ m₁ : Nat} (d : ZX n₀ m₀) (e : ZX n₁ m₁) :
      ZX (n₀ + n₁) (m₀ + m₁)
  | compose {n m k : Nat} (d : ZX n m) (e : ZX m k) : ZX n k

/-- Denote a diagram as its full complex amplitude matrix. -/
noncomputable def ZX.denote {n m : Nat} : ZX n m → Operator n m
  | .empty => 1
  | .cup => cupMatrix
  | .cap => capMatrix
  | .swap => swapMatrix
  | .wire => 1
  | .box => hadamards 1
  | .xSpider n m α => xSpiderMatrix n m α
  | .zSpider n m α => zSpiderMatrix n m α
  | .stack d e => tensor d.denote e.denote
  | .compose d e => e.denote * d.denote

@[simp] theorem ZX.denote_empty : ZX.empty.denote = 1 := rfl
@[simp] theorem ZX.denote_wire : ZX.wire.denote = 1 := rfl
@[simp] theorem ZX.denote_box : ZX.box.denote = hadamards 1 := rfl
@[simp] theorem ZX.denote_cup : ZX.cup.denote = cupMatrix := rfl
@[simp] theorem ZX.denote_cap : ZX.cap.denote = capMatrix := rfl
@[simp] theorem ZX.denote_swap : ZX.swap.denote = swapMatrix := rfl
@[simp] theorem ZX.denote_zSpider (n m : Nat) (α : ℝ) :
    (ZX.zSpider n m α).denote = zSpiderMatrix n m α := rfl
@[simp] theorem ZX.denote_xSpider (n m : Nat) (α : ℝ) :
    (ZX.xSpider n m α).denote = xSpiderMatrix n m α := rfl
@[simp] theorem ZX.denote_stack {n₀ m₀ n₁ m₁ : Nat} (d : ZX n₀ m₀) (e : ZX n₁ m₁) :
    (d.stack e).denote = tensor d.denote e.denote := rfl
@[simp] theorem ZX.denote_compose {n m k : Nat} (d : ZX n m) (e : ZX m k) :
    (d.compose e).denote = e.denote * d.denote := rfl

def ZX.transpose {n m : Nat} : ZX n m → ZX m n
  | .empty => .empty
  | .cup => .cap
  | .cap => .cup
  | .swap => .swap
  | .wire => .wire
  | .box => .box
  | .xSpider n m α => .xSpider m n α
  | .zSpider n m α => .zSpider m n α
  | .stack d e => d.transpose.stack e.transpose
  | .compose d e => e.transpose.compose d.transpose

def ZX.conjugate {n m : Nat} : ZX n m → ZX n m
  | .xSpider n m α => .xSpider n m (-α)
  | .zSpider n m α => .zSpider n m (-α)
  | .stack d e => d.conjugate.stack e.conjugate
  | .compose d e => d.conjugate.compose e.conjugate
  | .empty => .empty
  | .cup => .cup
  | .cap => .cap
  | .swap => .swap
  | .wire => .wire
  | .box => .box

def ZX.adjoint {n m : Nat} (d : ZX n m) : ZX m n := d.conjugate.transpose

def ZX.colorSwap {n m : Nat} : ZX n m → ZX n m
  | .xSpider n m α => .zSpider n m α
  | .zSpider n m α => .xSpider n m α
  | .stack d e => d.colorSwap.stack e.colorSwap
  | .compose d e => d.colorSwap.compose e.colorSwap
  | .empty => .empty
  | .cup => .cup
  | .cap => .cap
  | .swap => .swap
  | .wire => .wire
  | .box => .box

@[simp] theorem ZX.transpose_transpose {n m : Nat} (d : ZX n m) :
    d.transpose.transpose = d := by
  induction d <;> simp_all [transpose]

@[simp] theorem ZX.conjugate_conjugate {n m : Nat} (d : ZX n m) :
    d.conjugate.conjugate = d := by
  induction d <;> simp_all [conjugate]

@[simp] theorem ZX.colorSwap_colorSwap {n m : Nat} (d : ZX n m) :
    d.colorSwap.colorSwap = d := by
  induction d <;> simp_all [colorSwap]

theorem ZX.transpose_conjugate {n m : Nat} (d : ZX n m) :
    d.conjugate.transpose = d.transpose.conjugate := by
  induction d <;> simp_all [conjugate, transpose]

@[simp] theorem ZX.adjoint_adjoint {n m : Nat} (d : ZX n m) :
    d.adjoint.adjoint = d := by
  simp only [adjoint, transpose_conjugate, conjugate_conjugate, transpose_transpose]

theorem ZX.colorSwap_transpose {n m : Nat} (d : ZX n m) :
    d.transpose.colorSwap = d.colorSwap.transpose := by
  induction d <;> simp_all [colorSwap, transpose]

theorem ZX.colorSwap_conjugate {n m : Nat} (d : ZX n m) :
    d.conjugate.colorSwap = d.colorSwap.conjugate := by
  induction d <;> simp_all [colorSwap, conjugate]

theorem ZX.colorSwap_adjoint {n m : Nat} (d : ZX n m) :
    d.adjoint.colorSwap = d.colorSwap.adjoint := by
  simp only [adjoint, colorSwap_transpose, colorSwap_conjugate]

theorem ZX.denote_transpose {n m : Nat} (d : ZX n m) :
    d.transpose.denote = d.denoteᵀ := by
  induction d <;> simp_all [transpose, denote, Matrix.transpose_mul]

theorem ZX.denote_adjoint {n m : Nat} (d : ZX n m) :
    d.adjoint.denote = d.denoteᴴ := by
  induction d <;> simp_all [adjoint, conjugate, transpose, denote,
    Matrix.conjTranspose_mul]

theorem ZX.denote_conjugate {n m : Nat} (d : ZX n m) :
    d.conjugate.denote = d.denote.map star := by
  calc
    d.conjugate.denote = d.adjoint.transpose.denote := by
      simp only [adjoint, transpose_transpose]
    _ = d.denoteᴴᵀ := by rw [denote_transpose, denote_adjoint]
    _ = d.denote.map star := rfl

/-- Swapping spider colors is conjugation by a normalized Hadamard on every boundary wire. -/
theorem ZX.denote_colorSwap {n m : Nat} (d : ZX n m) :
    d.colorSwap.denote = hadamards m * d.denote * hadamards n := by
  induction d with
  | empty => simp [colorSwap, denote]
  | cup => simpa only [colorSwap, denote] using cupMatrix_colorswap.symm
  | cap => simpa only [colorSwap, denote] using capMatrix_colorswap.symm
  | swap => simpa only [colorSwap, denote] using hadamards_swapMatrix.symm
  | wire => simp [colorSwap, denote, hadamards_sq]
  | box => simp [colorSwap, denote, hadamards_sq]
  | xSpider n m α =>
      simp only [colorSwap, denote, xSpiderMatrix]
      simp only [← Matrix.mul_assoc, hadamards_sq, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hadamards_sq, Matrix.mul_one]
  | zSpider n m α => rfl
  | stack d e ihd ihe =>
      simp only [colorSwap, denote, ihd, ihe, hadamards_add]
      rw [← tensor_mul, ← tensor_mul]
  | compose d e ihd ihe =>
      simp only [colorSwap, denote, ihd, ihe]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hadamards _), ← Matrix.mul_assoc (hadamards _)]
      rw [hadamards_sq]
      simp [Matrix.mul_assoc]

/-- Repeated juxtaposition; the zero case is the empty diagram. -/
def ZX.nStack {n m : Nat} (d : ZX n m) : (k : Nat) → ZX (k * n) (k * m)
  | 0 => by simpa only [Nat.zero_mul] using ZX.empty
  | k + 1 => by
      simpa only [Nat.succ_mul, Nat.add_comm] using d.stack (d.nStack k)

def ZX.nStack1 (d : ZX 1 1) : (k : Nat) → ZX k k
  | 0 => .empty
  | k + 1 => by simpa only [Nat.add_comm] using d.stack (d.nStack1 k)

/-- Source triangle, expanded entirely into ordinary ZX generators. -/
noncomputable def ZX.triangle : ZX 1 1 :=
  (((ZX.xSpider 1 1 (Real.pi / 2)).compose (ZX.zSpider 1 1 (Real.pi / 4))).compose
    (((ZX.zSpider 0 1 (Real.pi / 4)).stack ZX.wire).compose (ZX.xSpider 2 1 0))).compose
    ((ZX.zSpider 1 2 0).compose
      (ZX.wire.stack ((ZX.xSpider 1 2 0).compose
        ((ZX.zSpider 1 0 (-Real.pi / 4)).stack (ZX.zSpider 1 0 (-Real.pi / 4))))))

noncomputable def ZX.triangleLeft : ZX 1 1 := ZX.triangle.transpose

end VyZX
