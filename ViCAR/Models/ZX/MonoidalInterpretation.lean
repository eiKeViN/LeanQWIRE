/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.Interpretation
public import ViCAR.Models.ZX.Symmetric
public import ForMathlib.CategoryTheory.Monoidal.Mat
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The exact matrix interpretation preserves the stack tensor

The tensor comparison joins two contiguous Boolean registers. Its inverse splits
them again; the unit comparison is the unique empty register. Arithmetic boundary
transports are retained in the associativity and unitality proofs.
-/

@[expose] public section

noncomputable section

-- `Mat` is the native finite-index type synonym, with matrix hom types.
set_option backward.isDefEq.respectTransparency.types false

namespace ViCAR.ZXModel

open CategoryTheory VyZX SQIR
open scoped Matrix Kronecker MonoidalCategory Classical

attribute [local instance] FintypeCat.fintype


/-- Joining two contiguous register blocks is the tensor comparison on indices. -/
def joinRegisters (n m : Nat) : Register n × Register m ≃ Register (n + m) :=
  (Register.splitAdd n m).symm

/-- The singleton tensor unit is the unique assignment to an empty register. -/
def emptyRegister : PUnit ≃ Register 0 where
  toFun _ _ := false
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv x := by funext q; exact Fin.elim0 q

/-- Joining three blocks agrees with the existing arithmetic boundary transport. -/
theorem joinRegisters_assoc (n m k : Nat)
    (x : Register n) (y : Register m) (z : Register k) :
    registerCast (Nat.add_assoc n m k)
      (joinRegisters n (m + k) (x, joinRegisters m k (y, z))) =
        joinRegisters (n + m) k (joinRegisters n m (x, y), z) := by
  apply (Register.splitAdd (n + m) k).injective
  apply Prod.ext
  · apply (Register.splitAdd n m).injective
    apply Prod.ext
    · simpa [joinRegisters] using split_assoc_left
        (joinRegisters n (m + k) (x, joinRegisters m k (y, z)))
    · simpa [joinRegisters] using split_assoc_middle
        (joinRegisters n (m + k) (x, joinRegisters m k (y, z)))
  · simpa [joinRegisters] using split_assoc_right
      (joinRegisters n (m + k) (x, joinRegisters m k (y, z)))

/-- Joining an empty initial block agrees with the left width transport. -/
theorem joinRegisters_zero_left (n : Nat) (x : Register n) (u : Register 0) :
    registerCast (Nat.zero_add n) x = joinRegisters 0 n (u, x) := by
  apply (Register.splitAdd 0 n).injective
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · funext q
    simp [joinRegisters, splitAdd_snd_apply, registerCast_apply]

/-- Joining an empty final block agrees with the right width transport. -/
theorem joinRegisters_zero_right (n : Nat) (x : Register n) (u : Register 0) :
    registerCast (Nat.add_zero n) x = joinRegisters n 0 (x, u) := by
  apply (Register.splitAdd n 0).injective
  apply Prod.ext
  · funext q
    simp only [joinRegisters, Equiv.apply_symm_apply]
    rw [splitAdd_fst_apply, registerCast_apply]
    congr 1
  · exact Subsingleton.elim _ _

/-- Exact matrix interpretation of a transported identity is its index-equivalence matrix. -/
@[simp] theorem matrixMap_wireTransport {n m : Nat} (h : n = m) :
    matrixMap (wireTransport h) = Mat.equivHom (R := ℂ) (registerCast h).symm := by
  subst m
  ext x y
  simp [matrixMap, wireTransport, Mat.equivHom_apply, Matrix.one_apply, eq_comm]

section TensorInterpretation

local instance : MonoidalCategory ExactCategory := monoidalCategory .exact
local instance : MonoidalCategory (Mat ℂ) := Mat.kroneckerMonoidal

/-- Native matrix isomorphism joining the two tensor-factor index sets. -/
def matrixTensorIso (n m : Nat) :
    matrixObj n ⊗ matrixObj m ≅ matrixObj (n + m) :=
  Mat.isoOfEquiv (joinRegisters n m)

/-- Native matrix isomorphism identifying the singleton and zero-wire units. -/
def matrixUnitIso : 𝟙_ (Mat ℂ) ≅ matrixObj 0 := Mat.isoOfEquiv emptyRegister

@[simp] theorem matrixMap_wires_equiv (n : Nat) :
    matrixMap (ZX.wires n) = Mat.equivHom (R := ℂ) (Equiv.refl (Register n)) := by
  ext x y
  simp [matrixMap, Mat.equivHom_apply, Matrix.one_apply, eq_comm]

/-- Naturality of the tensor comparison for arbitrary rectangular diagram matrices. -/
theorem matrixTensorIso_natural {n m p q : Nat}
    [Fintype (Register m × Register q)] [Fintype (Register (n + p))]
    (d : ZX n m) (e : ZX p q) :
    (matrixMap d ⊗ₖ matrixMap e) * Mat.equivHom (R := ℂ) (joinRegisters m q) =
      Mat.equivHom (R := ℂ) (joinRegisters n p) * matrixMap (d.stack e) := by
  change (matrixMap d ⊗ₖ matrixMap e) * Mat.equivHom (joinRegisters m q) =
    Mat.equivHom (joinRegisters n p) * matrixMap (d.stack e)
  rw [Mat.mul_equivHom, Mat.equivHom_mul, matrixMap_stack]
  ext x y
  simp [joinRegisters]

/-- Exact interpretation retains the forward action of a synthesized block swap. -/
@[simp] theorem matrixMap_blockSwap (n m : Nat) :
    matrixMap (ZX.blockSwap n m) =
      Mat.equivHom (R := ℂ) (wireRegister (finAddFlip : Fin (n + m) ≃ Fin (m + n))) := by
  ext x y
  simp only [matrixMap_apply, ZX.denote_blockSwap, wireEquivalenceMatrix,
    Mat.equivHom_apply, Equiv.symm_apply_eq]
  simp only [eq_comm]

/-- Joining registers commutes with the exact source braiding. -/
theorem matrixTensorIso_braiding (n m : Nat)
    [Fintype (Register (n + m))] [Fintype (Register m × Register n)] :
    Mat.equivHom (R := ℂ) (joinRegisters n m) * matrixMap (ZX.blockSwap n m) =
      Mat.equivHom (R := ℂ) (Equiv.prodComm (Register n) (Register m)) *
        Mat.equivHom (R := ℂ) (joinRegisters m n) := by
  rw [matrixMap_blockSwap, Mat.equivHom_trans, Mat.equivHom_trans]
  apply congrArg (Mat.equivHom (R := ℂ))
  apply Equiv.ext
  rintro ⟨x, y⟩
  apply (Register.splitAdd m n).injective
  simp [joinRegisters, splitAdd_forward_flip]

/-- The tensorator's associativity, with every finite enumeration allowed explicitly. -/
theorem matrixTensorIso_associativity (n m k : Nat)
    [Fintype (Register (n + m) × Register k)] [Fintype (Register ((n + m) + k))]
    [Fintype (Register n × (Register m × Register k))]
    [Fintype (Register n × Register (m + k))] :
    Mat.tensorHom (Mat.equivHom (R := ℂ) (joinRegisters n m))
        (Mat.equivHom (Equiv.refl (Register k))) *
        (Mat.equivHom (joinRegisters (n + m) k) *
          matrixMap (wireTransport (Nat.add_assoc n m k))) =
      Mat.equivHom (Equiv.prodAssoc (Register n) (Register m) (Register k)) *
        (Mat.tensorHom (Mat.equivHom (Equiv.refl (Register n)))
          (Mat.equivHom (joinRegisters m k)) * Mat.equivHom (joinRegisters n (m + k))) := by
  rw [matrixMap_wireTransport]
  simp only [Mat.tensorHom_equivHom, Mat.equivHom_trans]
  apply congrArg (Mat.equivHom (R := ℂ))
  apply Equiv.ext
  rintro ⟨⟨x, y⟩, z⟩
  apply (registerCast (Nat.add_assoc n m k)).injective
  change registerCast (Nat.add_assoc n m k)
      ((registerCast (Nat.add_assoc n m k)).symm
        (joinRegisters (n + m) k (joinRegisters n m (x, y), z))) = _
  rw [Equiv.apply_symm_apply]
  exact (joinRegisters_assoc n m k x y z).symm

/-- Empty initial registers satisfy the tensorator's left unit square. -/
theorem matrixTensorIso_left_unitality (n : Nat)
    [Fintype (Register 0 × Register n)] [Fintype (Register (0 + n))] :
    Mat.equivHom (R := ℂ) (Equiv.punitProd (Register n)) =
      Mat.tensorHom (Mat.equivHom emptyRegister)
        (Mat.equivHom (Equiv.refl (Register n))) *
        (Mat.equivHom (joinRegisters 0 n) * matrixMap (wireTransport (Nat.zero_add n))) := by
  rw [matrixMap_wireTransport]
  simp only [Mat.tensorHom_equivHom, Mat.equivHom_trans]
  apply congrArg (Mat.equivHom (R := ℂ))
  apply Equiv.ext
  rintro ⟨u, x⟩
  change x = (registerCast (Nat.zero_add n)).symm
    (joinRegisters 0 n (emptyRegister u, x))
  apply (registerCast (Nat.zero_add n)).injective
  rw [Equiv.apply_symm_apply]
  exact joinRegisters_zero_left n x (emptyRegister u)

/-- Empty final registers satisfy the tensorator's right unit square. -/
theorem matrixTensorIso_right_unitality (n : Nat)
    [Fintype (Register n × Register 0)] [Fintype (Register (n + 0))] :
    Mat.equivHom (R := ℂ) (Equiv.prodPUnit (Register n)) =
      Mat.tensorHom (Mat.equivHom (Equiv.refl (Register n)))
        (Mat.equivHom emptyRegister) *
        (Mat.equivHom (joinRegisters n 0) * matrixMap (wireTransport (Nat.add_zero n))) := by
  rw [matrixMap_wireTransport]
  simp only [Mat.tensorHom_equivHom, Mat.equivHom_trans]
  apply congrArg (Mat.equivHom (R := ℂ))
  apply Equiv.ext
  rintro ⟨x, u⟩
  change x = (registerCast (Nat.add_zero n)).symm
    (joinRegisters n 0 (x, emptyRegister u))
  apply (registerCast (Nat.add_zero n)).injective
  rw [Equiv.apply_symm_apply]
  exact joinRegisters_zero_right n x (emptyRegister u)

/-- The exact matrix interpretation is strong monoidal, with register-joining tensorator. -/
def toMatCoreMonoidal : toMat.CoreMonoidal where
  εIso := matrixUnitIso
  μIso X Y := matrixTensorIso X.obj Y.obj
  μIso_hom_natural_left := by
    classical
    rintro ⟨n⟩ ⟨m⟩ f ⟨p⟩
    let _ : Fintype (Register m × Register p) := Fintype.ofFinite _
    let _ : Fintype (Register (n + p)) := Fintype.ofFinite _
    refine Quotient.inductionOn f (fun d => ?_)
    dsimp only [toMat, matrixInterpretation, RawFunctor.quotientLift]
    simp only [Mat.kronecker_whiskerRight, Mat.comp_eq_mul, matrixTensorIso,
      Mat.isoOfEquiv, Mat.id_eq_equivHom]
    change Mat.tensorHom (matrixMap d) (Mat.equivHom (R := ℂ) (Equiv.refl (Register p))) *
        Mat.equivHom (R := ℂ) (joinRegisters m p) =
      Mat.equivHom (R := ℂ) (joinRegisters n p) * matrixMap (d.stack (ZX.wires p))
    simpa only [Mat.tensorHom, matrixMap_wires_equiv] using matrixTensorIso_natural d (ZX.wires p)
  μIso_hom_natural_right := by
    classical
    rintro ⟨n⟩ ⟨m⟩ ⟨p⟩ f
    let _ : Fintype (Register p × Register m) := Fintype.ofFinite _
    let _ : Fintype (Register (p + n)) := Fintype.ofFinite _
    refine Quotient.inductionOn f (fun d => ?_)
    dsimp only [toMat, matrixInterpretation, RawFunctor.quotientLift]
    simp only [Mat.kronecker_whiskerLeft, Mat.comp_eq_mul, matrixTensorIso,
      Mat.isoOfEquiv, Mat.id_eq_equivHom]
    change Mat.tensorHom (Mat.equivHom (R := ℂ) (Equiv.refl (Register p))) (matrixMap d) *
        Mat.equivHom (R := ℂ) (joinRegisters p m) =
      Mat.equivHom (R := ℂ) (joinRegisters p n) * matrixMap ((ZX.wires p).stack d)
    simpa only [Mat.tensorHom, matrixMap_wires_equiv] using matrixTensorIso_natural (ZX.wires p) d
  associativity := by
    classical
    rintro ⟨n⟩ ⟨m⟩ ⟨k⟩
    let _ : Fintype (Register (n + m) × Register k) := Fintype.ofFinite _
    let _ : Fintype (Register ((n + m) + k)) := Fintype.ofFinite _
    let _ : Fintype (Register n × (Register m × Register k)) := Fintype.ofFinite _
    let _ : Fintype (Register n × Register (m + k)) := Fintype.ofFinite _
    simp only [Mat.kronecker_whiskerLeft, Mat.kronecker_whiskerRight,
      Mat.kronecker_associator_hom, Mat.comp_eq_mul, quotient_associator,
      Mat.id_eq_equivHom, matrixTensorIso, Mat.isoOfEquiv]
    exact matrixTensorIso_associativity n m k
  left_unitality := by
    classical
    rintro ⟨n⟩
    let _ : Fintype (Register 0 × Register n) := Fintype.ofFinite _
    let _ : Fintype (Register (0 + n)) := Fintype.ofFinite _
    simp only [Mat.kronecker_whiskerRight, Mat.kronecker_leftUnitor_hom, Mat.comp_eq_mul,
      quotient_leftUnitor, Mat.id_eq_equivHom, matrixUnitIso, matrixTensorIso, Mat.isoOfEquiv]
    exact matrixTensorIso_left_unitality n
  right_unitality := by
    classical
    rintro ⟨n⟩
    let _ : Fintype (Register n × Register 0) := Fintype.ofFinite _
    let _ : Fintype (Register (n + 0)) := Fintype.ofFinite _
    simp only [Mat.kronecker_whiskerLeft, Mat.kronecker_rightUnitor_hom, Mat.comp_eq_mul,
      quotient_rightUnitor, Mat.id_eq_equivHom, matrixUnitIso, matrixTensorIso, Mat.isoOfEquiv]
    exact matrixTensorIso_right_unitality n

/-- The usual Mathlib strong-monoidal interface on exact ZX matrix interpretation. -/
@[instance_reducible] def toMatMonoidal : toMat.Monoidal := toMatCoreMonoidal.toMonoidal

local instance : SymmetricCategory ExactCategory := symmetricCategory .exact
local instance : SymmetricCategory (Mat ℂ) := Mat.kroneckerSymmetric

/-- The strong monoidal interpretation preserves every synthesized block braiding. -/
@[instance_reducible] def toMatBraided : toMat.Braided where
  __ := toMatMonoidal
  braided := by
    classical
    rintro ⟨n⟩ ⟨m⟩
    let _ : Fintype (Register (n + m)) := Fintype.ofFinite _
    let _ : Fintype (Register m × Register n) := Fintype.ofFinite _
    simp only [quotient_braiding, Mat.comp_eq_mul]
    change Mat.equivHom (R := ℂ) (joinRegisters n m) * matrixMap (ZX.blockSwap n m) =
      Mat.equivHom (R := ℂ) (Equiv.prodComm (Register n) (Register m)) *
        Mat.equivHom (R := ℂ) (joinRegisters m n)
    exact matrixTensorIso_braiding n m

end TensorInterpretation

end ViCAR.ZXModel
