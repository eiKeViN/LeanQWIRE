/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.FourierArithmetic
public import VQO.OQASM.Inverse

/-! # Complete finite words in normal and Fourier registers

The source's Fourier register stores a big endian word. The arithmetic wrappers
reverse a little endian normal register before transforming it. Every update
below retains the complete local scalar phase, including phases on dirty inputs.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

def normalWordBE (s : State k sizes) (x : Fin r) : BitVec (sizes x) :=
  BitVec.ofFnBE fun i => (s ⟨x, i⟩).bit

def normalWordLE (s : State k sizes) (x : Fin r) : BitVec (sizes x) :=
  (normalWordBE s x).reverse

def putNormalBE (s : State k sizes) (x : Fin r) (w : BitVec (sizes x)) : State k sizes :=
  State.updateRegister s x fun i => .nor (w.getMsbD i.val) (s ⟨x, i⟩).phase

def putNormalLE (s : State k sizes) (x : Fin r) (w : BitVec (sizes x)) : State k sizes :=
  putNormalBE s x w.reverse

def putPhi (s : State k sizes) (x : Fin r) (w : BitVec (sizes x)) : State k sizes :=
  State.updateRegister s x fun i =>
    .phi (s ⟨x, i⟩).phase (qftPhase (sizes x) (fun j => w.getMsbD j.val) i)

def NormalWordBE (s : State k sizes) (x : Fin r) (w : BitVec (sizes x)) : Prop :=
  ∀ i, s ⟨x, i⟩ = .nor (w.getMsbD i.val) (s ⟨x, i⟩).phase

def NormalWordLE (s : State k sizes) (x : Fin r) (w : BitVec (sizes x)) : Prop :=
  NormalWordBE s x w.reverse

def PhiWord (s : State k sizes) (x : Fin r) (w : BitVec (sizes x)) : Prop :=
  ∀ i, s ⟨x, i⟩ = .phi (s ⟨x, i⟩).phase
    (qftPhase (sizes x) (fun j => w.getMsbD j.val) i)

@[simp] theorem putNormalBE_same (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) (i : Fin (sizes x)) :
    putNormalBE s x w ⟨x, i⟩ = .nor (w.getMsbD i.val) (s ⟨x, i⟩).phase := by
  simp [putNormalBE]

@[simp] theorem putPhi_same (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) (i : Fin (sizes x)) :
    putPhi s x w ⟨x, i⟩ = .phi (s ⟨x, i⟩).phase
      (qftPhase (sizes x) (fun j => w.getMsbD j.val) i) := by
  simp [putPhi]

@[simp] theorem putNormalBE_ne (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (i : Fin (sizes y)) (h : y ≠ x) :
    putNormalBE s x w ⟨y, i⟩ = s ⟨y, i⟩ := by simp [putNormalBE, h]

@[simp] theorem putPhi_ne (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (i : Fin (sizes y)) (h : y ≠ x) :
    putPhi s x w ⟨y, i⟩ = s ⟨y, i⟩ := by simp [putPhi, h]

@[simp] theorem putNormalBE_phase (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) (p : Pos sizes) :
    (putNormalBE s x w p).phase = (s p).phase := by
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [Val.phase]
  · simp [h]

@[simp] theorem putPhi_phase (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) (p : Pos sizes) :
    (putPhi s x w p).phase = (s p).phase := by
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [Val.phase]
  · simp [h]

@[simp] theorem normalWordBE_putNormalBE (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : normalWordBE (putNormalBE s x w) x = w := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [normalWordBE, BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩]
  simp [Val.bit]

@[simp] theorem normalWordLE_putNormalLE (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : normalWordLE (putNormalLE s x w) x = w := by
  simp [normalWordLE, putNormalLE, BitVec.reverse_reverse_eq]

@[simp] theorem normalWordBE_putNormalLE (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : normalWordBE (putNormalLE s x w) x = w.reverse := by
  simp [putNormalLE]

@[simp] theorem normalWordBE_putPhi (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : normalWordBE (putPhi s x w) x = 0 := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [normalWordBE, BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩]
  simp [Val.bit]

@[simp] theorem normalWordBE_get (s : State k sizes) (x : Fin r) (i : Fin (sizes x)) :
    (normalWordBE s x).getMsbD i.val = (s ⟨x, i⟩).bit :=
  BitVec.getMsbD_ofFnBE _ i

@[simp] theorem normalWordLE_get (s : State k sizes) (x : Fin r) (i : Fin (sizes x)) :
    (normalWordLE s x).getLsbD i.val = (s ⟨x, i⟩).bit := by
  change (normalWordBE s x).reverse.getLsbD i.val = _
  rw [BitVec.getLsbD_reverse, normalWordBE_get]

@[simp] theorem phiWord_putPhi (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : PhiWord (putPhi s x w) x w := by
  intro i; simp [Val.phase]

@[simp] theorem normalWordBE_put (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : NormalWordBE (putNormalBE s x w) x w := by
  intro i; simp [Val.phase]

@[simp] theorem normalWordLE_put (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) : NormalWordLE (putNormalLE s x w) x w :=
  normalWordBE_put s x w.reverse

theorem putPhi_eq_self {s : State k sizes} {x : Fin r} {w : BitVec (sizes x)}
    (h : PhiWord s x w) : putPhi s x w = s := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y; simpa using (h i).symm
  · simp [hy]

theorem putNormalBE_eq_self {s : State k sizes} {x : Fin r} {w : BitVec (sizes x)}
    (h : NormalWordBE s x w) : putNormalBE s x w = s := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y; simpa using (h i).symm
  · simp [hy]

theorem putNormalLE_eq_self {s : State k sizes} {x : Fin r} {w : BitVec (sizes x)}
    (h : NormalWordLE s x w) : putNormalLE s x w = s := putNormalBE_eq_self h

@[simp] theorem putPhi_putPhi (s : State k sizes) (x : Fin r)
    (u w : BitVec (sizes x)) : putPhi (putPhi s x u) x w = putPhi s x w := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [Val.phase]
  · simp [h]

@[simp] theorem putNormalBE_putPhi (s : State k sizes) (x : Fin r)
    (u w : BitVec (sizes x)) : putNormalBE (putPhi s x u) x w = putNormalBE s x w := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [Val.phase]
  · simp [h]

@[simp] theorem putPhi_putNormalBE (s : State k sizes) (x : Fin r)
    (u w : BitVec (sizes x)) : putPhi (putNormalBE s x u) x w = putPhi s x w := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [Val.phase]
  · simp [h]

@[simp] theorem turnQft_putNormalBE (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) :
    State.turnQft (putNormalBE s x w) x (sizes x) = putPhi s x w := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y
    simp [State.turnQft, Val.bit, Val.phase]
  · simp [State.turnQft, h]

@[simp] theorem turnRqft_putPhi (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) (hk : sizes x < k) :
    State.turnRqft (putPhi s x w) x (sizes x) = putNormalBE s x w := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y
    simp only [State.turnRqft, State.updateRegister_same, i.isLt, ite_true,
      putPhi_same, Val.phase, putNormalBE_same]
    congr 1
    have hn : 0 < sizes x := (Nat.zero_le i.val).trans_lt i.isLt
    simp only [State.firstRelative, dite_eq_left hn, putPhi_same, Val.relative]
    exact qftPhase_read_prefix _ i i.isLt hk
  · simp [State.turnRqft, h]

theorem turnQft_of_normalWordBE {s : State k sizes} {x : Fin r}
    {w : BitVec (sizes x)} (h : NormalWordBE s x w) :
    State.turnQft s x (sizes x) = putPhi s x w := by
  conv_lhs => rw [← putNormalBE_eq_self h]
  simp

theorem turnRqft_of_phiWord {s : State k sizes} {x : Fin r}
    {w : BitVec (sizes x)} (h : PhiWord s x w) (hk : sizes x < k) :
    State.turnRqft s x (sizes x) = putNormalBE s x w := by
  conv_lhs => rw [← putPhi_eq_self h]
  simp [hk]

/-- Complete SR semantics, expressed as modular word addition. -/
theorem eval_sr_putPhi (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (q : Nat) (hq : q < sizes x) (hk : sizes x ≤ k) :
    (Expr.sr q x).eval (putPhi s x w) =
      putPhi s x (w + BitVec.ofNat (sizes x) (2 ^ (sizes x - (q + 1)))) := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y
    have hs := qftPhase_add_step (k := k) (fun j : Fin (sizes x) => w.getMsbD j.val)
      (le_refl _) hk hq i
    have hw : prefixWord (fun j : Fin (sizes x) => w.getMsbD j.val) (le_refl _) = w := by
      apply BitVec.eq_of_getMsbD_eq
      intro j hj
      rw [prefixWord, BitVec.getMsbD_ofFnBE _ ⟨j, hj⟩]
      rfl
    have he (v : BitVec (sizes x)) :
        replacePrefix (fun j : Fin (sizes x) => w.getMsbD j.val) v =
          (fun j : Fin (sizes x) => v.getMsbD j.val) := by
      funext j; simp [replacePrefix, j.isLt]
    rw [hw, he] at hs
    simp only [Expr.eval, putPhi_same, true_and]
    rw [hs]
    by_cases hi : i.val ≤ q <;> simp [hi, Val.rotate]
  · simp [Expr.eval, hy]

/-- Complete SRR semantics, expressed as modular word subtraction. -/
theorem eval_srr_putPhi (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (q : Nat) (hq : q < sizes x) (hk : sizes x ≤ k) :
    (Expr.srr q x).eval (putPhi s x w) =
      putPhi s x (w - BitVec.ofNat (sizes x) (2 ^ (sizes x - (q + 1)))) := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y
    have hs := qftPhase_sub_step (k := k) (fun j : Fin (sizes x) => w.getMsbD j.val)
      (le_refl _) hk hq i
    have hw : prefixWord (fun j : Fin (sizes x) => w.getMsbD j.val) (le_refl _) = w := by
      apply BitVec.eq_of_getMsbD_eq
      intro j hj
      rw [prefixWord, BitVec.getMsbD_ofFnBE _ ⟨j, hj⟩]
      rfl
    have he (v : BitVec (sizes x)) :
        replacePrefix (fun j : Fin (sizes x) => w.getMsbD j.val) v =
          (fun j : Fin (sizes x) => v.getMsbD j.val) := by
      funext j; simp [replacePrefix, j.isLt]
    rw [hw, he] at hs
    simp only [Expr.eval, putPhi_same, true_and]
    rw [hs]
    by_cases hi : i.val ≤ q <;> simp [hi, Val.unrotate]
  · simp [Expr.eval, hy]

@[simp] theorem eval_rev_putNormalBE (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) :
    (Expr.rev x).eval (putNormalBE s x w) =
      putNormalBE ((Expr.rev x).eval s) x w.reverse := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y
    simp only [Expr.eval, State.permute, Function.comp_apply,
      Layout.reversePositions, Layout.onRegister_same, Fin.revPerm_apply,
      putNormalBE_same, BitVec.getMsbD_reverse]
    congr 1
    rw [BitVec.getLsbD_eq_getMsbD]
    simp [Fin.rev, Nat.sub_sub, Nat.add_comm]
  · simp [Expr.eval, State.permute, Layout.reversePositions, hy]

@[simp] theorem eval_rev_putNormalLE (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) :
    (Expr.rev x).eval (putNormalLE s x w) =
      putNormalBE ((Expr.rev x).eval s) x w := by
  simp [putNormalLE, BitVec.reverse_reverse_eq]

@[simp] theorem putNormalBE_putNormalBE (s : State k sizes) (x : Fin r)
    (u w : BitVec (sizes x)) :
    putNormalBE (putNormalBE s x u) x w = putNormalBE s x w := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [Val.phase]
  · simp [h]

end VQO.RZArith
