/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Ingest.Padding
public import SQIR.UnitarySem.Basic
public import VyZX.Gates.GateDefinitions
public import Mathlib.Tactic

/-! # Arbitrary-coordinate local graph placement

Selected operands are moved into the leading positions by actual synthesized wire
graphs, acted on there, and restored. Spectator amplitudes remain exact identities.
-/
@[expose] public section
namespace VyZX
open SQIR

def onePositionEquiv (k : Nat) (q : Fin (k + 1)) : Fin (1 + k) ≃ Fin (k + 1) :=
  (finCongr (Nat.add_comm 1 k)).trans (Equiv.swap 0 q)

@[simp] theorem onePositionEquiv_head (k : Nat) (q : Fin (k + 1)) :
    onePositionEquiv k q ((0 : Fin 1).castAdd k) = q := by
  have h : Fin.cast (Nat.add_comm 1 k) ((0 : Fin 1).castAdd k) = 0 := by rfl
  simp only [onePositionEquiv, Equiv.trans_apply, finCongr_apply, h,
    Equiv.swap_apply_left]

/-- The spectator equality after routing is exactly equality outside the chosen operand. -/
theorem one_rest_iff {k n : Nat} (e : Fin (1 + k) ≃ Fin n)
    (y x : Register n) :
    (fun i : Fin k => y (e (i.natAdd 1))) = (fun i : Fin k => x (e (i.natAdd 1))) ↔
      (fun j : {j : Fin n // j ≠ e ((0 : Fin 1).castAdd k)} => y j) =
        (fun j : {j : Fin n // j ≠ e ((0 : Fin 1).castAdd k)} => x j) := by
  constructor
  · intro h
    funext j
    obtain ⟨i, hi⟩ := e.surjective j.val
    induction i using Fin.addCases with
    | left a =>
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      exact False.elim (j.property hi.symm)
    | right b => exact hi ▸ congrFun h b
  · intro h
    funext i
    have hi : e (i.natAdd 1) ≠ e ((0 : Fin 1).castAdd k) := by
      intro he
      have hv := congrArg Fin.val (e.injective he)
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv
      omega
    exact congrFun h ⟨_, hi⟩

theorem ZX.routeOne_matrix {k n : Nat} (e : Fin (1 + k) ≃ Fin n) (h : 1 + k = n)
    (d : ZX 1 1) (U : Matrix.unitaryGroup Bool ℂ)
    (hd : ∀ y x : Register 1, d.denote y x = U.val (y 0) (x 0)) :
    (routeBlock e h d).denote =
      (Matrix.unitaryAt (e ((0 : Fin 1).castAdd k)) U).val := by
  ext y x
  rw [denote_routeBlock_apply, hd, Matrix.unitaryAt_apply]
  simp only [one_rest_iff]

theorem one_rest_at_iff {k n : Nat} (e : Fin (1 + k) ≃ Fin n) (q : Fin n)
    (he : e ((0 : Fin 1).castAdd k) = q) (y x : Register n) :
    (fun i : Fin k => y (e (i.natAdd 1))) = (fun i : Fin k => x (e (i.natAdd 1))) ↔
      (fun j : {j : Fin n // j ≠ q} => y j) =
        (fun j : {j : Fin n // j ≠ q} => x j) := by
  subst q
  exact one_rest_iff e y x

/-- Place a one-wire graph on its actual finite register coordinate. -/
def ZX.placeOne : {n : Nat} → Fin n → ZX 1 1 → ZX n n
  | 0, q, _ => q.elim0
  | k + 1, q, d => routeBlock (onePositionEquiv k q) (Nat.add_comm 1 k) d

theorem ZX.denote_placeOne {n : Nat} (q : Fin n) (d : ZX 1 1)
    (U : Matrix.unitaryGroup Bool ℂ)
    (hd : ∀ y x : Register 1, d.denote y x = U.val (y 0) (x 0)) :
    (placeOne q d).denote = (Matrix.unitaryAt q U).val := by
  cases n with
  | zero => exact q.elim0
  | succ k =>
    rw [placeOne, routeOne_matrix _ _ d U hd, onePositionEquiv_head]

/-- Placement has this entry formula even for nonunitary or zero local graphs. -/
theorem ZX.denote_placeOne_apply {n : Nat} (q : Fin n) (d : ZX 1 1) (y x : Register n) :
    (placeOne q d).denote y x =
      d.denote (constant 1 (y q)) (constant 1 (x q)) *
        if (fun j : {j : Fin n // j ≠ q} => y j) =
          (fun j : {j : Fin n // j ≠ q} => x j) then 1 else 0 := by
  cases n with
  | zero => exact q.elim0
  | succ k =>
    rw [placeOne, denote_routeBlock_apply]
    have hreg (z : Register (k + 1)) :
        (fun i : Fin 1 => z (onePositionEquiv k q (i.castAdd k))) = constant 1 (z q) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [onePositionEquiv_head, constant]
    rw [hreg y, hreg x]
    have hr := one_rest_at_iff (onePositionEquiv k q) q (onePositionEquiv_head k q) y x
    simp only [hr]

/-- A finite forward map sends the first two positions to the requested ordered operands. -/
def twoPositionPermutation (k : Nat) (c t : Fin (k + 2)) : Equiv.Perm (Fin (k + 2)) :=
  Equiv.swap 0 c * Equiv.swap 1 (Equiv.swap 0 c t)

def twoPositionEquiv (k : Nat) (c t : Fin (k + 2)) : Fin (2 + k) ≃ Fin (k + 2) :=
  (finCongr (Nat.add_comm 2 k)).trans (twoPositionPermutation k c t)

theorem twoPositionPermutation_zero (k : Nat) (c t : Fin (k + 2)) (hct : c ≠ t) :
    twoPositionPermutation k c t 0 = c := by
  have ht : (Equiv.swap 0 c) t ≠ (0 : Fin (k + 2)) := by
    intro he
    have hh := congrArg (Equiv.swap 0 c) he
    simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at hh
    exact hct hh.symm
  simp only [twoPositionPermutation, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1) ht.symm,
    Equiv.swap_apply_left]

theorem twoPositionPermutation_one (k : Nat) (c t : Fin (k + 2)) :
    twoPositionPermutation k c t 1 = t := by
  simp [twoPositionPermutation]

@[simp] theorem twoPositionEquiv_zero (k : Nat) (c t : Fin (k + 2)) (hct : c ≠ t) :
    twoPositionEquiv k c t ((0 : Fin 2).castAdd k) = c := by
  have h : Fin.cast (Nat.add_comm 2 k) ((0 : Fin 2).castAdd k) = 0 := rfl
  simpa only [twoPositionEquiv, Equiv.trans_apply, finCongr_apply, h] using
    twoPositionPermutation_zero k c t hct

@[simp] theorem twoPositionEquiv_one (k : Nat) (c t : Fin (k + 2)) :
    twoPositionEquiv k c t ((1 : Fin 2).castAdd k) = t := by
  have h : Fin.cast (Nat.add_comm 2 k) ((1 : Fin 2).castAdd k) = 1 := rfl
  simpa only [twoPositionEquiv, Equiv.trans_apply, finCongr_apply, h] using
    twoPositionPermutation_one k c t

theorem cnot_pull_head {k n : Nat} (e : Fin (2 + k) ≃ Fin n)
    (c t : Fin n) (hct : c ≠ t)
    (hc : e ((0 : Fin 2).castAdd k) = c) (ht : e ((1 : Fin 2).castAdd k) = t)
    (x : Register n) :
    (Register.splitAdd 2 k ((wireRegister e).symm (Register.cnot c t hct x))).1 =
      cnotBits (Register.splitAdd 2 k ((wireRegister e).symm x)).1 := by
  funext i
  fin_cases i <;>
    simp [splitAdd_fst_apply, wireRegister, cnotBits, Register.cnot, hc, ht, hct]

theorem cnot_pull_rest {k n : Nat} (e : Fin (2 + k) ≃ Fin n)
    (c t : Fin n) (hct : c ≠ t) (ht : e ((1 : Fin 2).castAdd k) = t)
    (x : Register n) :
    (Register.splitAdd 2 k ((wireRegister e).symm (Register.cnot c t hct x))).2 =
      (Register.splitAdd 2 k ((wireRegister e).symm x)).2 := by
  funext i
  have hi : e (i.natAdd 2) ≠ t := by
    rw [← ht]
    intro he
    have hv := congrArg Fin.val (e.injective he)
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_one] at hv
    omega
  exact Register.cnot_other c t _ hct hi x

theorem route_cnot_condition {k n : Nat} (e : Fin (2 + k) ≃ Fin n)
    (c t : Fin n) (hct : c ≠ t)
    (hc : e ((0 : Fin 2).castAdd k) = c) (ht : e ((1 : Fin 2).castAdd k) = t)
    (y x : Register n) :
    ((Register.splitAdd 2 k ((wireRegister e).symm y)).1 =
        cnotBits (Register.splitAdd 2 k ((wireRegister e).symm x)).1 ∧
      (Register.splitAdd 2 k ((wireRegister e).symm y)).2 =
        (Register.splitAdd 2 k ((wireRegister e).symm x)).2) ↔
      y = Register.cnot c t hct x := by
  rw [← cnot_pull_head e c t hct hc ht x, ← cnot_pull_rest e c t hct ht x]
  rw [← Prod.ext_iff, (Register.splitAdd 2 k).injective.eq_iff,
    (wireRegister e).symm.injective.eq_iff]

theorem routed_cnot_matrix {k n : Nat} (e : Fin (2 + k) ≃ Fin n)
    (c t : Fin n) (hct : c ≠ t)
    (hc : e ((0 : Fin 2).castAdd k) = c) (ht : e ((1 : Fin 2).castAdd k) = t) :
    (tensor cnotMatrix (1 : Operator k k)).submatrix
      (wireRegister e).symm (wireRegister e).symm =
      (Matrix.unitaryPerm (Register.cnot c t hct)).val := by
  ext y x
  simp only [Matrix.submatrix_apply, tensor_apply, cnotMatrix, Matrix.unitaryPerm_apply,
    Equiv.symm_apply_eq, Matrix.one_apply]
  simp only [← route_cnot_condition e c t hct hc ht y x]
  split_ifs <;> simp_all

theorem ZX.routeTwo_cnot_matrix {k n : Nat} (e : Fin (2 + k) ≃ Fin n) (h : 2 + k = n)
    (c t : Fin n) (hct : c ≠ t)
    (hc : e ((0 : Fin 2).castAdd k) = c) (ht : e ((1 : Fin 2).castAdd k) = t)
    (d : ZX 2 2) (s : ℂ) (hd : d.denote = s • cnotMatrix) :
    (routeBlock e h d).denote = s • (Matrix.unitaryPerm (Register.cnot c t hct)).val := by
  rw [denote_routeBlock, hd, tensor_smul_left]
  ext y x
  have he := congrFun (congrFun (routed_cnot_matrix e c t hct hc ht) y) x
  exact congrArg (s * ·) he

/-- Place an ordered two-wire graph on any two distinct register coordinates. -/
def ZX.placeTwo : {n : Nat} → (c t : Fin n) → c ≠ t → ZX 2 2 → ZX n n
  | 0, c, _, _, _ => c.elim0
  | 1, _c, _t, hct, _ => False.elim (hct (Subsingleton.elim _ _))
  | k + 2, c, t, _, d => routeBlock (twoPositionEquiv k c t) (Nat.add_comm 2 k) d

theorem ZX.denote_placeTwo_cnot {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (d : ZX 2 2) (s : ℂ) (hd : d.denote = s • cnotMatrix) :
    (placeTwo c t hct d).denote = s • (Gate.cx c t hct).matrix.val := by
  cases n with
  | zero => exact c.elim0
  | succ n =>
    cases n with
    | zero =>
      apply False.elim
      apply hct
      apply Fin.ext
      have hc := c.isLt
      have ht := t.isLt
      omega
    | succ k =>
      exact routeTwo_cnot_matrix (twoPositionEquiv k c t) (Nat.add_comm 2 k)
        c t hct (twoPositionEquiv_zero k c t hct) (twoPositionEquiv_one k c t) d s hd

end VyZX
