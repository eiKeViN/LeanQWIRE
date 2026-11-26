/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Row
public import HeisenbergLogic.Pauli.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.List.NodupEquivFin

/-! # Binary coordinates of phase-aware Pauli words

The X/Z coordinates forget the scalar phase only in the binary representation. Matrix
bridges continue to retain every power of i. Coordinate addition computes word multiplication;
the symplectic pairing records its exact commutation sign.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer.Binary

/-- Binary X and Z coordinates at each register wire. -/
abbrev Vector (n : Nat) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Local Pauli coordinates, with Y represented by X=Z=1. -/
def localEncode : Pauli → ZMod 2 × ZMod 2
  | .i => (0, 0)
  | .x => (1, 0)
  | .y => (1, 1)
  | .z => (0, 1)

/-- Recover the unique Pauli label represented by two binary coordinates. -/
def localDecode (v : ZMod 2 × ZMod 2) : Pauli :=
  if v.1 = 0 then (if v.2 = 0 then .i else .z) else (if v.2 = 0 then .x else .y)

@[simp] theorem localDecode_encode (p : Pauli) : localDecode (localEncode p) = p := by
  cases p <;> decide +kernel

@[simp] theorem localEncode_decode (v : ZMod 2 × ZMod 2) : localEncode (localDecode v) = v := by
  rcases v with ⟨x, z⟩
  fin_cases x <;> fin_cases z <;> decide +kernel

/-- Phase-free full-register coordinates. -/
def encode {n : Nat} (w : PauliString n) : Vector n :=
  (fun q => (localEncode (w q)).1, fun q => (localEncode (w q)).2)

/-- Recover a full word from its X/Z coordinates. -/
def decode {n : Nat} (v : Vector n) : PauliString n :=
  fun q => localDecode (v.1 q, v.2 q)

@[simp] theorem decode_encode {n : Nat} (w : PauliString n) : decode (encode w) = w := by
  funext q
  exact localDecode_encode (w q)

@[simp] theorem encode_decode {n : Nat} (v : Vector n) : encode (decode v) = v := by
  apply Prod.ext <;> funext q
  · exact congrArg Prod.fst (localEncode_decode (v.1 q, v.2 q))
  · exact congrArg Prod.snd (localEncode_decode (v.1 q, v.2 q))

/-- Binary coordinates and Pauli words carry the same finite data. -/
def equiv (n : Nat) : PauliString n ≃ Vector n :=
  ⟨encode, decode, decode_encode, encode_decode⟩

theorem encode_injective {n : Nat} : Function.Injective (encode : PauliString n → Vector n) :=
  (equiv n).injective

@[simp] theorem encode_identity (n : Nat) : encode (PauliString.identity n) = 0 := rfl

@[simp] theorem encode_eq_zero_iff {n : Nat} (w : PauliString n) :
    encode w = 0 ↔ w = PauliString.identity n := by
  rw [← encode_identity n, encode_injective.eq_iff]

/-- Label multiplication is binary coordinate addition; its phase is stored separately. -/
@[simp] theorem encode_product {n : Nat} (u v : PauliString n) :
    encode (PauliString.product u v) = encode u + encode v := by
  apply Prod.ext <;> funext q
  · cases hu : u q <;> cases hv : v q <;>
      simp [encode, PauliString.product, Pauli.product, localEncode, hu, hv] <;> decide +kernel
  · cases hu : u q <;> cases hv : v q <;>
      simp [encode, PauliString.product, Pauli.product, localEncode, hu, hv] <;> decide +kernel

/-- The standard binary symplectic pairing of X/Z coordinates. -/
def symplectic {n : Nat} (u v : Vector n) : ZMod 2 :=
  ∑ q, (u.1 q * v.2 q + u.2 q * v.1 q)

/-- Interpret binary parity as its exact complex sign. -/
def sign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl

@[simp] theorem sign_one : sign 1 = -1 := by simp [sign, show (1 : ZMod 2) ≠ 0 by decide]

@[simp] theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have hv (x : ZMod 2) : x = 0 ∨ x = 1 := by
    have hlt := ZMod.val_lt x
    have hx : x.val = 0 ∨ x.val = 1 := by omega
    rcases hx with hx | hx
    · exact Or.inl ((ZMod.val_injective 2) (by change x.val = 0; exact hx))
    · exact Or.inr ((ZMod.val_injective 2) (by change x.val = 1; exact hx))
  have ha := hv a
  have hb := hv b
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

@[simp] theorem symplectic_comm {n : Nat} (u v : Vector n) :
    symplectic u v = symplectic v u := by
  unfold symplectic
  apply Finset.sum_congr rfl
  intro q _
  ring

@[simp] theorem symplectic_self {n : Nat} (u : Vector n) : symplectic u u = 0 := by
  unfold symplectic
  apply Finset.sum_eq_zero
  intro q _
  have h : u.2 q * u.1 q = u.1 q * u.2 q := mul_comm _ _
  rw [h, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

@[simp] theorem symplectic_add_left {n : Nat} (u v w : Vector n) :
    symplectic (u + v) w = symplectic u w + symplectic v w := by
  simp only [symplectic, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Binary parity maps finite addition to multiplication of exact signs. -/
theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private theorem local_phase_swap (a b : Pauli) :
    (Complex.I : ℂ) ^ Pauli.productPhase a b =
      sign ((localEncode a).1 * (localEncode b).2 +
        (localEncode a).2 * (localEncode b).1) *
        Complex.I ^ Pauli.productPhase b a := by
  cases a <;> cases b <;>
    norm_num [localEncode, Pauli.productPhase, sign, pow_succ,
      show (1 : ZMod 2) + 1 = 0 by decide,
      show (1 : ZMod 2) ≠ 0 by decide]

/-- The symplectic pairing gives the full operator commutation sign. -/
theorem matrix_commutation {n : Nat} (a b : PauliString n) :
    a.matrix * b.matrix = sign (symplectic (encode a) (encode b)) •
      (b.matrix * a.matrix) := by
  have hp : (Complex.I : ℂ) ^ PauliString.productPhase a b =
      sign (symplectic (encode a) (encode b)) *
        Complex.I ^ PauliString.productPhase b a := by
    unfold PauliString.productPhase
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    rw [show (∏ q, (Complex.I : ℂ) ^ Pauli.productPhase (a q) (b q)) =
      ∏ q, sign ((localEncode (a q)).1 * (localEncode (b q)).2 +
        (localEncode (a q)).2 * (localEncode (b q)).1) *
        Complex.I ^ Pauli.productPhase (b q) (a q) from
      Finset.prod_congr rfl (fun q _ => local_phase_swap (a q) (b q))]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (sign_sum Finset.univ _).symm
  rw [PauliString.matrix_product, PauliString.matrix_product, hp,
    PauliString.product_comm b a, smul_smul]

/-- Vanishing symplectic pairing is exactly commutation of the interpreted words. -/
theorem commute_iff {n : Nat} (a b : PauliString n) :
    Commute a.matrix b.matrix ↔ symplectic (encode a) (encode b) = 0 := by
  constructor
  · intro h
    by_contra hn
    have hs : sign (symplectic (encode a) (encode b)) = -1 := by simp [sign, hn]
    have hh := matrix_commutation a b
    rw [hs, neg_one_smul, h.eq] at hh
    have hz : b.matrix * a.matrix = 0 := by
      ext i j
      have hij := congrArg (fun M : Operator n => M i j) hh
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linear_combination (1 / 2 : ℂ) * hij
    have hi : (1 : Operator n) = 0 := by
      have hm : b.matrix * (b.matrix * a.matrix) * a.matrix = 0 := by
        rw [hz, mul_zero, zero_mul]
      rwa [← mul_assoc, PauliString.matrix_sq, one_mul, PauliString.matrix_sq] at hm
    exact one_ne_zero hi
  · intro h
    show a.matrix * b.matrix = b.matrix * a.matrix
    simpa [h] using matrix_commutation a b

end HeisenbergLogic.Stabilizer.Binary

namespace HeisenbergLogic.Stabilizer.PhasedPauli

/-- Forget the phase for binary stabilizer arithmetic while retaining it in the row. -/
def binary {n : Nat} (r : PhasedPauli n) : Binary.Vector n := Binary.encode r.word

@[simp] theorem binary_identity (n : Nat) : (identity : PhasedPauli n).binary = 0 := rfl

@[simp] theorem binary_mul {n : Nat} (a b : PhasedPauli n) :
    (a.mul b).binary = a.binary + b.binary := Binary.encode_product _ _

/-- A nonzero binary word has zero matrix trace regardless of scalar phase. -/
theorem trace_eq_zero_of_binary_ne_zero {n : Nat} (r : PhasedPauli n) (h : r.binary ≠ 0) :
    Matrix.trace r.matrix = 0 := by
  rw [matrix, Matrix.trace_smul, PauliString.trace_matrix_eq_zero]
  · simp
  · exact fun hi => h ((Binary.encode_eq_zero_iff r.word).mpr hi)

end HeisenbergLogic.Stabilizer.PhasedPauli

namespace HeisenbergLogic.Stabilizer.Binary

/-- Ordered finite row product, with every scalar phase retained. -/
def productRows {n : Nat} : List (PhasedPauli n) → PhasedPauli n
  | [] => PhasedPauli.identity
  | r :: rs => r.mul (productRows rs)

@[simp] theorem binary_productRows {n : Nat} (rows : List (PhasedPauli n)) :
    (productRows rows).binary = (rows.map PhasedPauli.binary).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [productRows, PhasedPauli.binary_mul, List.map_cons,
      List.sum_cons, ih]

@[simp] theorem matrix_productRows {n : Nat} (rows : List (PhasedPauli n)) :
    (productRows rows).matrix = (rows.map PhasedPauli.matrix).prod := by
  induction rows with
  | nil => exact PhasedPauli.matrix_identity
  | cons r rs ih => simp only [productRows, PhasedPauli.matrix_mul, List.map_cons,
      List.prod_cons, ih]

/-- Independence is inherited by every order-preserving subfamily of the row list. -/
theorem independent_sublist {n : Nat} {rows sub : List (PhasedPauli n)}
    (h : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary))
    (hs : List.Sublist sub rows) :
    LinearIndependent (ZMod 2) (fun i : Fin sub.length => (sub.get i).binary) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  have hh := h.comp e e.injective
  convert hh using 1
  funext i
  exact congrArg PhasedPauli.binary (he i)

/-- A nonempty sublist of independent binary rows has nonzero coordinate sum. -/
theorem sum_binary_ne_zero_of_sublist {n : Nat} {rows sub : List (PhasedPauli n)}
    (h : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary))
    (hs : List.Sublist sub rows) (hne : sub ≠ []) : (sub.map PhasedPauli.binary).sum ≠ 0 := by
  intro hz
  have hi := independent_sublist h hs
  have he : ∑ i : Fin sub.length, (sub.get i).binary =
      (sub.map PhasedPauli.binary).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (PhasedPauli.binary ∘ sub.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hh := (Fintype.linearIndependent_iff.mp hi) (fun _ => (1 : ZMod 2))
    (by simpa only [one_smul, he] using hz)
  have hlen := List.length_pos_iff.mpr hne
  exact one_ne_zero (hh ⟨0, hlen⟩)

/-- Independence rules out scalar products of a nonempty row subfamily. -/
theorem productRows_binary_ne_zero_of_sublist {n : Nat} {rows sub : List (PhasedPauli n)}
    (h : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary))
    (hs : List.Sublist sub rows) (hne : sub ≠ []) : (productRows sub).binary ≠ 0 := by
  rw [binary_productRows]
  exact sum_binary_ne_zero_of_sublist h hs hne

/-- Every nonempty independent subfamily has zero exact matrix-product trace. -/
theorem trace_productRows_eq_zero {n : Nat} {rows sub : List (PhasedPauli n)}
    (h : LinearIndependent (ZMod 2) (fun i : Fin rows.length => (rows.get i).binary))
    (hs : List.Sublist sub rows) (hne : sub ≠ []) : Matrix.trace (productRows sub).matrix = 0 :=
  PhasedPauli.trace_eq_zero_of_binary_ne_zero _
    (productRows_binary_ne_zero_of_sublist h hs hne)

/-- Exhaustive binary independence check; it quantifies over all finite coefficient vectors. -/
def checkIndependent {n m : Nat} (rows : Fin m → PhasedPauli n) : Bool :=
  decide (∀ g : Fin m → ZMod 2,
    (∑ i, g i • (rows i).binary) = 0 → ∀ i, g i = 0)

/-- The executable finite check is exactly binary linear independence. -/
theorem checkIndependent_eq_true {n m : Nat} (rows : Fin m → PhasedPauli n) :
    checkIndependent rows = true ↔
      LinearIndependent (ZMod 2) (fun i => (rows i).binary) := by
  simp only [checkIndependent, decide_eq_true_eq, Fintype.linearIndependent_iff]

end HeisenbergLogic.Stabilizer.Binary

namespace HeisenbergLogic.Stabilizer.PhasedPauli

/-- Scalar phases commute with each other and do not change the symplectic sign. -/
theorem matrix_commutation {n : Nat} (a b : PhasedPauli n) :
    a.matrix * b.matrix = Binary.sign (Binary.symplectic a.binary b.binary) •
      (b.matrix * a.matrix) := by
  simp only [matrix, binary, smul_mul_smul_comm]
  rw [Binary.matrix_commutation]
  simp only [smul_smul]
  congr 1
  ring

/-- A zero symplectic pairing certifies exact matrix commutation, with phases retained. -/
theorem commute_of_symplectic_eq_zero {n : Nat} (a b : PhasedPauli n)
    (h : Binary.symplectic a.binary b.binary = 0) : Commute a.matrix b.matrix := by
  show a.matrix * b.matrix = b.matrix * a.matrix
  simpa [h] using matrix_commutation a b

end HeisenbergLogic.Stabilizer.PhasedPauli

namespace HeisenbergLogic.Stabilizer.Binary

/-- Executable pairwise commutation check in the binary representation. -/
def checkCommuting {n m : Nat} (rows : Fin m → PhasedPauli n) : Bool :=
  decide (∀ i j, symplectic (rows i).binary (rows j).binary = 0)

/-- Passing the binary check supplies exact commutation for every pair of phased rows. -/
theorem checkCommuting_sound {n m : Nat} (rows : Fin m → PhasedPauli n)
    (h : checkCommuting rows = true) : ∀ i j, Commute (rows i).matrix (rows j).matrix := by
  have hh : ∀ i j, symplectic (rows i).binary (rows j).binary = 0 := by
    simpa [checkCommuting] using h
  exact fun i j => PhasedPauli.commute_of_symplectic_eq_zero _ _ (hh i j)

end HeisenbergLogic.Stabilizer.Binary
