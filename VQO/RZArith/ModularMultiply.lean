/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Modular
public import VQO.RZArith.WeightedSum
public import VQO.OQASM.InvariantPreservation

/-! # Literal Fourier modular accumulation

The source reads its normal control word in big endian order and visits powers
in increasing order. The dependent bounds certify exactly the source controls.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

def rz_modmult' (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (n : Nat) → n ≤ sizes y → Expr sizes
  | 0, _ => .skip
  | n + 1, hn => .seq (rz_modmult' y x c A M hy hwidth n (by omega))
      (.cu ⟨x, ⟨sizes y - (n + 1), by rw [← hwidth]; omega⟩⟩
        (mod_adder y c (fun i => ((2 ^ n * A) % M).testBit i)
          (fun i => M.testBit i) hy))

def rz_modmult_half (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) : Expr sizes :=
  .seq (.seq (.qft y (sizes y)) (rz_modmult' y x c A M hy hwidth (sizes y) (le_refl _)))
    (.rqft y (sizes y))

def rz_modmult_full (y x : Fin r) (c : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) : Expr sizes :=
  .seq (rz_modmult_half y x c A M hy hwidth)
    (rz_modmult_half x y c Ainv M (by omega) hwidth.symm).inverse

theorem normalWordBE_putPhi_other (s : State k sizes) (y x : Fin r)
    (w : BitVec (sizes y)) (hxy : x ≠ y) : normalWordBE (putPhi s y w) x = normalWordBE s x := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [normalWordBE, normalWordBE, BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩,
    BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩, putPhi_ne s y x w _ hxy]

theorem rz_modmult'_sem (s : State k sizes) (y x : Fin r) (c : Pos sizes)
    (A M B : Nat) (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (hxy : x ≠ y) (hc : c.1 ≠ y) (hk : sizes y < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hM : M < 2 ^ (sizes y - 1)) (hB : B < M)
    (n : Nat) (hn : n ≤ sizes y) :
    (rz_modmult' y x c A M hy hwidth n hn).eval (putPhi s y (BitVec.ofNat (sizes y) B)) =
      putPhi s y (BitVec.ofNat (sizes y)
        (weightedAccumulate M A (normalWordBE s x).toNat B n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rz_modmult', Expr.eval_seq, ih (by omega)]
    have hb : (putPhi s y (BitVec.ofNat (sizes y)
        (weightedAccumulate M A (normalWordBE s x).toNat B n))
          ⟨x, ⟨sizes y - (n + 1), by rw [← hwidth]; omega⟩⟩).bit =
        (normalWordBE s x).toNat.testBit n := by
      rw [putPhi_ne _ y x _ _ hxy]
      have hi : n < sizes x := by omega
      rw [← normalWordBE_get]
      rw [BitVec.getMsbD_eq_getLsbD]
      simp only [show sizes y - (n + 1) < sizes x by omega, decide_true, Bool.true_and]
      have he : sizes x - 1 - (sizes y - (n + 1)) = n := by omega
      rw [he]
      rfl
    simp only [Expr.eval, hb]
    cases hbit : (normalWordBE s x).toNat.testBit n
    · simp [hbit, weightedAccumulate]
    · simp only [↓reduceIte]
      rw [mod_adder_sem s y c _ _ M hy hc hk phase hflag hM
        (Nat.mod_lt _ (by omega)) (weightedAccumulate_lt hB n)]
      simp only [weightedAccumulate, hbit, ↓reduceIte, Nat.add_comm]

theorem rz_modmult_half_sem (s : State k sizes) (y x : Fin r) (c : Pos sizes)
    (A M B : Nat) (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (hxy : x ≠ y) (hc : c.1 ≠ y) (hk : sizes y < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hM : M < 2 ^ (sizes y - 1)) (hB : B < M) :
    (rz_modmult_half y x c A M hy hwidth).eval (putNormalBE s y (BitVec.ofNat (sizes y) B)) =
      putNormalBE s y (BitVec.ofNat (sizes y) ((B + A * (normalWordBE s x).toNat) % M)) := by
  simp only [rz_modmult_half, Expr.eval_seq, Expr.eval, turnQft_putNormalBE]
  rw [rz_modmult'_sem s y x c A M B hy hwidth hxy hc hk phase hflag hM hB]
  rw [weightedAccumulate_full hB (by rw [hwidth]; exact (normalWordBE s x).isLt)]
  rw [turnRqft_putPhi _ _ _ hk]

theorem putNormalBE_comm (s : State k sizes) (x y : Fin r)
    (a : BitVec (sizes x)) (b : BitVec (sizes y)) (hxy : x ≠ y) :
    putNormalBE (putNormalBE s x a) y b = putNormalBE (putNormalBE s y b) x a := by
  funext p
  rcases p with ⟨z, i⟩
  by_cases hx : z = x
  · subst z
    simp [hxy]
  · by_cases hy : z = y
    · subst z; simp [Ne.symm hxy]
    · simp [hx, hy]

theorem normalWordBE_putNormalBE_other (s : State k sizes) (y x : Fin r)
    (w : BitVec (sizes y)) (hxy : x ≠ y) :
    normalWordBE (putNormalBE s y w) x = normalWordBE s x := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [normalWordBE, normalWordBE, BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩,
    BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩, putNormalBE_ne s y x w _ hxy]

theorem invariant_putNormalBE {env : ModeEnv r} {s : State k sizes}
    (hs : State.Invariant env s) (x : Fin r) (w : BitVec (sizes x)) (hx : env x = .nor) :
    State.Invariant env (putNormalBE s x w) := by
  constructor
  · intro p
    rcases p with ⟨y, i⟩
    by_cases hy : y = x
    · subst y; simp [putNormalBE_same, hx]
    · simpa [putNormalBE_ne s x y w i hy] using hs.1 ⟨y, i⟩
  · intro y b hy
    have hxy : y ≠ x := by
      intro he
      subst y
      simp [hx] at hy
    obtain ⟨bits, hb⟩ := hs.2 y b hy
    exact ⟨bits, fun i => by simpa [putNormalBE_ne s x y w i hxy] using hb i⟩

/-- Source compute/uncompute multiplication. The supplied inverse is checked by
its numeric congruence. The typing and precision premises certify the structural
inverse, and can be discharged by the source structural theorems. No semantic
correctness premise is assumed. -/
theorem rz_modmult_full_sem (s : State k sizes) (env : ModeEnv r)
    (y x : Fin r) (c : Pos sizes) (A Ainv M X : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (hxy : x ≠ y)
    (hcy : c.1 ≠ y) (hcx : c.1 ≠ x) (hk : sizes y < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hM : M < 2 ^ (sizes y - 1)) (hX : X < M) (hinv : A * Ainv % M = 1)
    (hxin : NormalWordBE s x (BitVec.ofNat (sizes x) X))
    (hyin : NormalWordBE s y 0)
    (hxmode : env x = .nor) (hymode : env y = .nor)
    (henv : env.WellFormed k sizes) (hs : State.Invariant env s)
    (htyped : Typed sizes env (rz_modmult_half x y c Ainv M (by omega) hwidth.symm) env)
    (hprec : (rz_modmult_half x y c Ainv M (by omega) hwidth.symm).Precise k) :
    (rz_modmult_full y x c A Ainv M hy hwidth).eval s =
      putNormalBE (putNormalBE s x 0) y (BitVec.ofNat (sizes y) ((A * X) % M)) := by
  have hm0 : 0 < M := by omega
  have hpow : M < 2 ^ (sizes x) := by
    have hp : 2 ^ (sizes y - 1) ≤ 2 ^ sizes y := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← hwidth]
    exact hM.trans_le hp
  have hread : normalWordBE s x = BitVec.ofNat (sizes x) X := by
    rw [← normalWordBE_putNormalBE s x (BitVec.ofNat (sizes x) X), putNormalBE_eq_self hxin]
  have hforward := rz_modmult_half_sem s y x c A M 0 hy hwidth hxy hcy hk phase hflag hM
    (by omega : 0 < M)
  simp only [show BitVec.ofNat (sizes y) 0 = (0 : BitVec (sizes y)) from rfl,
    putNormalBE_eq_self hyin, hread, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hX.trans hpow), Nat.zero_add] at hforward
  let u := putNormalBE s y (BitVec.ofNat (sizes y) ((A * X) % M))
  let t := putNormalBE (putNormalBE s x 0) y (BitVec.ofNat (sizes y) ((A * X) % M))
  have ht : t = putNormalBE u x 0 := putNormalBE_comm s x y _ _ hxy
  have hut : u c = .nor false phase := by simp [u, putNormalBE_other _ _ _ _ hcy, hflag]
  have hback := rz_modmult_half_sem u x y c Ainv M 0 (by omega) hwidth.symm
    (Ne.symm hxy) hcx (by omega) phase hut (by simpa [← hwidth] using hM) (by omega : 0 < M)
  have hprod : (A * X) % M < 2 ^ (sizes y) := by
    rw [hwidth]
    exact (Nat.mod_lt _ hm0).trans hpow
  have hrestore : putNormalBE u x (BitVec.ofNat (sizes x) X) = u := by
    rw [show u = putNormalBE s y (BitVec.ofNat (sizes y) ((A * X) % M)) from rfl,
      ← putNormalBE_comm s x y _ _ hxy, putNormalBE_eq_self hxin]
  have huread : normalWordBE u y = BitVec.ofNat (sizes y) ((A * X) % M) := by
    simp [u]
  simp only [show BitVec.ofNat (sizes x) 0 = (0 : BitVec (sizes x)) from rfl,
    huread, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hprod, Nat.zero_add, inverse_mul_mod hX hinv, hrestore] at hback
  have hts : State.Invariant env t :=
    invariant_putNormalBE (invariant_putNormalBE hs x 0 hxmode) y _ hymode
  have hinverse := htyped.eval_inverse t henv hprec hts
  rw [ht] at hinverse
  rw [hback] at hinverse
  change (rz_modmult_half x y c Ainv M (by omega) hwidth.symm).inverse.eval
    ((rz_modmult_half y x c A M hy hwidth).eval s) = t
  rw [hforward]
  rw [← ht] at hinverse
  exact hinverse

end VQO.RZArith
