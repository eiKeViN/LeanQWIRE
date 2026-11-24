/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Word
public import VQO.RZArith.Arithmetic
public import VQO.RZArith.Constant

/-! # Source Fourier high-bit controls

The high-bit extraction is the actual RQFT/CNOT/QFT expression. Its flag is
arbitrary: the source control XORs the extracted bit with the old flag.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

@[simp] theorem putPhi_other (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (hc : c.1 ≠ x) : putPhi s x w c = s c := by
  rcases c with ⟨y, i⟩
  exact putPhi_ne s x y w i hc

@[simp] theorem putNormalBE_other (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (hc : c.1 ≠ x) : putNormalBE s x w c = s c := by
  rcases c with ⟨y, i⟩
  exact putNormalBE_ne s x y w i hc

def toggle (s : State k sizes) (c : Pos sizes) (b : Bool) : State k sizes :=
  if b then Function.update s c (s c).flip else s

@[simp] theorem toggle_false (s : State k sizes) (c : Pos sizes) : toggle s c false = s := rfl
@[simp] theorem toggle_true (s : State k sizes) (c : Pos sizes) :
    toggle s c true = Function.update s c (s c).flip := rfl

@[simp] theorem toggle_phase (s : State k sizes) (c p : Pos sizes) (b : Bool) :
    (toggle s c b p).phase = (s p).phase := by
  cases b <;> by_cases h : p = c <;> simp [toggle, h]

@[simp] theorem toggle_ne (s : State k sizes) (c p : Pos sizes) (b : Bool) (h : p ≠ c) :
    toggle s c b p = s p := by cases b <;> simp [toggle, h]

@[simp] theorem toggle_toggle (s : State k sizes) (c : Pos sizes) (a b : Bool) :
    toggle (toggle s c a) c b = toggle s c (a ^^ b) := by
  cases a <;> cases b <;> simp [toggle]

theorem toggle_normal (s : State k sizes) (c : Pos sizes) (a b : Bool) (p : Phase k)
    (hc : s c = .nor a p) : toggle s c b c = .nor (a ^^ b) p := by
  cases b <;> simp [toggle, hc, Val.flip]

@[simp] theorem putPhi_toggle (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (b : Bool) (hc : c.1 ≠ x) :
    putPhi (toggle s c b) x w = toggle (putPhi s x w) c b := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y
    have hpc : (⟨x, i⟩ : Pos sizes) ≠ c := fun h => hc (congrArg Sigma.fst h).symm
    simp [hpc]
  · have hcy : c.1 ≠ x := hc
    by_cases hpc : (⟨y, i⟩ : Pos sizes) = c
    · cases b <;> simp [toggle, putPhi, State.updateRegister, hy, hcy, hpc]
    · cases b <;> simp [toggle, putPhi, State.updateRegister, hy, hcy, hpc]

@[simp] theorem putNormalBE_toggle (s : State k sizes) (x : Fin r)
    (w : BitVec (sizes x)) (c : Pos sizes) (b : Bool) (hc : c.1 ≠ x) :
    putNormalBE (toggle s c b) x w = toggle (putNormalBE s x w) c b := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hy : y = x
  · subst y
    have hpc : (⟨x, i⟩ : Pos sizes) ≠ c := fun h => hc (congrArg Sigma.fst h).symm
    simp [hpc]
  · by_cases hpc : (⟨y, i⟩ : Pos sizes) = c
    · cases b <;> simp [toggle, putNormalBE, State.updateRegister, hy, hc, hpc]
    · cases b <;> simp [toggle, putNormalBE, State.updateRegister, hy, hc, hpc]

/-- Source `qft_cu`, at the complete register width. -/
def qft_cu (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) : Expr sizes :=
  .seq (.seq (.rqft x (sizes x)) (.cu ⟨x, ⟨0, hn⟩⟩ (.x c))) (.qft x (sizes x))

/-- Source `qft_acu`: temporarily complement the high bit around CNOT. -/
def qft_acu (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) : Expr sizes :=
  .seq (.seq (.rqft x (sizes x))
    (.seq (.seq (.x ⟨x, ⟨0, hn⟩⟩) (.cu ⟨x, ⟨0, hn⟩⟩ (.x c)))
      (.x ⟨x, ⟨0, hn⟩⟩))) (.qft x (sizes x))

def rz_compare_half (x : Fin r) (c : Pos sizes) (M : Nat) (hn : 0 < sizes x) : Expr sizes :=
  .seq (.seq (rz_sub x (sizes x) (fun i => M.testBit i)) (.rqft x (sizes x)))
    (.cu ⟨x, ⟨0, hn⟩⟩ (.x c))

def rz_compare (x : Fin r) (c : Pos sizes) (M : Nat) (hn : 0 < sizes x) : Expr sizes :=
  .seq (rz_compare_half x c M hn)
    (Expr.seq (rz_sub x (sizes x) (fun i => M.testBit i)) (.rqft x (sizes x))).inverse

theorem rz_compare_half_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat) (hn : 0 < sizes x) (hk : sizes x < k) :
    (rz_compare_half x c M hn).eval (putPhi s x w) =
      toggle (putNormalBE s x (w - BitVec.ofNat (sizes x) M)) c
        ((w - BitVec.ofNat (sizes x) M).getMsbD 0) := by
  simp only [rz_compare_half, Expr.eval_seq, rz_sub_nat_sem _ _ _ _ (Nat.le_of_lt hk)]
  simp [Expr.eval, turnRqft_putPhi s x _ hk, toggle, Val.bit]

theorem rz_compare_half_signed (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat) (hn : 0 < sizes x) (hk : sizes x < k)
    (hm : M < 2 ^ (sizes x - 1)) (ha : w.toNat < 2 * M) :
    (rz_compare_half x c M hn).eval (putPhi s x w) =
      toggle (putNormalBE s x (w - BitVec.ofNat (sizes x) M)) c (decide (w.toNat < M)) := by
  rw [rz_compare_half_sem s x w c M hn hk, sub_highbit_word w M hn hm ha]

theorem qft_cu_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (hn : 0 < sizes x) (hc : c.1 ≠ x) (hk : sizes x < k) :
    (qft_cu x c hn).eval (putPhi s x w) = toggle (putPhi s x w) c (w.getMsbD 0) := by
  simp only [qft_cu, Expr.eval_seq, Expr.eval, turnRqft_putPhi s x w hk]
  have he : (Expr.cu ⟨x, ⟨0, hn⟩⟩ (.x c)).eval (putNormalBE s x w) =
      toggle (putNormalBE s x w) c (w.getMsbD 0) := by
    simp [Expr.eval, toggle, Val.bit]
  change State.turnQft ((Expr.cu ⟨x, ⟨0, hn⟩⟩ (.x c)).eval (putNormalBE s x w)) x
    (sizes x) = _
  rw [he, ← putNormalBE_toggle s x w c _ hc, turnQft_putNormalBE, putPhi_toggle s x w c _ hc]

theorem not_cnot_not_sem (s : State k sizes) (p c : Pos sizes) (b : Bool) (phase : Phase k)
    (hp : s p = .nor b phase) (hc : p ≠ c) :
    (Expr.seq (Expr.seq (.x p) (.cu p (.x c))) (.x p)).eval s = toggle s c (!b) := by
  funext q
  by_cases hqp : q = p
  · subst q
    cases b <;> simp [Expr.eval, hp, hc, Ne.symm hc, toggle, Val.flip, Val.bit]
  · by_cases hqc : q = c
    · subst q
      cases b <;> simp [Expr.eval, hp, hc, Ne.symm hc, toggle, Val.flip, Val.bit]
    · cases b <;> simp [Expr.eval, hp, hc, hqp, hqc, Ne.symm hc, toggle, Val.flip, Val.bit]

theorem qft_acu_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (hn : 0 < sizes x) (hc : c.1 ≠ x) (hk : sizes x < k) :
    (qft_acu x c hn).eval (putPhi s x w) = toggle (putPhi s x w) c (!(w.getMsbD 0)) := by
  have hp : (⟨x, ⟨0, hn⟩⟩ : Pos sizes) ≠ c := fun h => hc (congrArg Sigma.fst h).symm
  simp only [qft_acu, Expr.eval_seq, show (Expr.rqft x (sizes x)).eval (putPhi s x w) =
    putNormalBE s x w from turnRqft_putPhi s x w hk]
  have he := not_cnot_not_sem (putNormalBE s x w) _ c (w.getMsbD 0)
    (s ⟨x, ⟨0, hn⟩⟩).phase (putNormalBE_same s x w _) hp
  simp only [Expr.eval_seq] at he
  rw [he]
  change State.turnQft _ x (sizes x) = _
  rw [← putNormalBE_toggle s x w c _ hc, turnQft_putNormalBE, putPhi_toggle s x w c _ hc]

theorem rz_compare_sem (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat) (hn : 0 < sizes x) (hc : c.1 ≠ x) (hk : sizes x < k) :
    (rz_compare x c M hn).eval (putPhi s x w) =
      toggle (putPhi s x w) c ((w - BitVec.ofNat (sizes x) M).getMsbD 0) := by
  rw [rz_compare, Expr.eval_seq, rz_compare_half_sem s x w c M hn hk]
  simp only [Expr.inverse, Expr.eval_seq]
  rw [← putNormalBE_toggle s x _ c _ hc]
  change (rz_sub x (sizes x) (fun i => M.testBit i)).inverse.eval
    (State.turnQft (putNormalBE (toggle s c _) x _) x (sizes x)) = _
  rw [turnQft_putNormalBE, rz_sub_inverse_sem _ _ _ _ (Nat.le_of_lt hk)]
  simp only [constantWord_testBit, BitVec.sub_add_cancel]
  exact putPhi_toggle s x w c _ hc

/-- Exact signed comparison with an arbitrary old flag and a completely restored
Fourier register, including its scalar phases. -/
theorem rz_compare_signed (s : State k sizes) (x : Fin r) (w : BitVec (sizes x))
    (c : Pos sizes) (M : Nat) (hn : 0 < sizes x) (hc : c.1 ≠ x) (hk : sizes x < k)
    (hm : M < 2 ^ (sizes x - 1)) (ha : w.toNat < 2 * M) :
    (rz_compare x c M hn).eval (putPhi s x w) =
      toggle (putPhi s x w) c (decide (w.toNat < M)) := by
  rw [rz_compare_sem s x w c M hn hc hk, sub_highbit_word w M hn hm ha]

theorem qft_cu_wellFormed (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    (qft_cu x c hn).WellFormed := by simp [qft_cu, Expr.WellFormed, hn]

theorem qft_acu_wellFormed (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    (qft_acu x c hn).WellFormed := by simp [qft_acu, Expr.WellFormed, hn]

theorem qft_cu_precise (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x)
    (hk : sizes x < k) : (qft_cu x c hn).Precise k := by
  simp [qft_cu, Expr.Precise, hk]

theorem qft_acu_precise (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x)
    (hk : sizes x < k) : (qft_acu x c hn).Precise k := by
  simp [qft_acu, Expr.Precise, hk]

theorem qft_cu_neutral (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    (qft_cu x c hn).Neutral := rfl

theorem qft_acu_neutral (x : Fin r) (c : Pos sizes) (hn : 0 < sizes x) :
    (qft_acu x c hn).Neutral := rfl

end VQO.RZArith
