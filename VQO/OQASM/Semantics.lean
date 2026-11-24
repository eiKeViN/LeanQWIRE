/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Layout

/-! # Independent symbolic OQASM execution

No matrix compiler occurs in this evaluator. Computational bits, dyadic phases,
Fourier suffixes and virtual register permutations are executed directly.
-/

@[expose] public section
namespace VQO.OQASM

namespace State

def getRegister {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes)
    (x : Fin r) (i : Fin (sizes x)) : Val k := s ⟨x, i⟩

def updateRegister {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes)
    (x : Fin r) (f : Fin (sizes x) → Val k) : State k sizes :=
  fun p => if h : p.1 = x then f (h ▸ p.2) else s p

@[simp] theorem updateRegister_same {k r : Nat} {sizes : Fin r → Nat}
    (s : State k sizes) (x : Fin r) (f : Fin (sizes x) → Val k) (i : Fin (sizes x)) :
    updateRegister s x f ⟨x, i⟩ = f i := by simp [updateRegister]

@[simp] theorem updateRegister_ne {k r : Nat} {sizes : Fin r → Nat}
    (s : State k sizes) (x y : Fin r) (f : Fin (sizes x) → Val k)
    (i : Fin (sizes y)) (h : y ≠ x) : updateRegister s x f ⟨y, i⟩ = s ⟨y, i⟩ := by
  simp [updateRegister, h]

@[simp] theorem updateRegister_get {k r : Nat} {sizes : Fin r → Nat}
    (s : State k sizes) (x : Fin r) : updateRegister s x (getRegister s x) = s := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases h : y = x
  · subst y; simp [getRegister]
  · simp [h]

def firstRelative {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes)
    (x : Fin r) : Phase k :=
  if h : 0 < sizes x then (s ⟨x, ⟨0, h⟩⟩).relative else 0

def phaseBit {k : Nat} (p : Phase k) (i : Nat) : Bool :=
  if h : i < k then Phase.read p ⟨i, h⟩ else false

def hadamard {k : Nat} : Val k → Val k
  | .nor b p => .phi p (Phase.ofBits fun i => if i.val = 0 then b else false)
  | .phi p t => .nor (phaseBit t 0) p

def turnQft {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes)
    (x : Fin r) (b : Nat) : State k sizes :=
  updateRegister s x fun i =>
    if i.val < b then
      match s ⟨x, i⟩ with
      | .nor _bit p => .phi p (qftPhase b (fun j => (s ⟨x, j⟩).bit) i)
      | v@(.phi _ _) => v
    else hadamard (s ⟨x, i⟩)

def turnRqft {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes)
    (x : Fin r) (b : Nat) : State k sizes :=
  updateRegister s x fun i =>
    if i.val < b then
      .nor (phaseBit (firstRelative s x) i.val) (s ⟨x, i⟩).phase
    else hadamard (s ⟨x, i⟩)

end State

namespace Expr

/-- The coordinate permutation left after virtual layout operations. -/
def positionPerm {r : Nat} {sizes : Fin r → Nat} : Expr sizes → Equiv.Perm (Pos sizes)
  | .lshift reg => Layout.leftPositions sizes reg
  | .rshift reg => Layout.rightPositions sizes reg
  | .rev reg => Layout.reversePositions sizes reg
  | .seq a b => b.positionPerm.trans a.positionPerm
  | _ => Equiv.refl _

/-- Exact permutation neutrality; sufficient for source coherent-control bodies. -/
def Neutral {r : Nat} {sizes : Fin r → Nat} (e : Expr sizes) : Prop :=
  e.positionPerm = Equiv.refl _

/-- Direct execution of symbolic values, independent of physical lowering. -/
def eval {k r : Nat} {sizes : Fin r → Nat} : Expr sizes → State k sizes → State k sizes
  | .skip, s => s
  | .x p, s => Function.update s p (s p).flip
  | .cu p e, s => if (s p).bit then e.eval s else s
  | .rz q p, s => Function.update s p ((s p).rotate q)
  | .rrz q p, s => Function.update s p ((s p).unrotate q)
  | .sr q reg, s => fun p =>
      if p.1 = reg ∧ p.2.val ≤ q then (s p).rotate (q + 1 - p.2.val) else s p
  | .srr q reg, s => fun p =>
      if p.1 = reg ∧ p.2.val ≤ q then (s p).unrotate (q + 1 - p.2.val) else s p
  | .lshift reg, s => State.permute (Layout.leftPositions sizes reg) s
  | .rshift reg, s => State.permute (Layout.rightPositions sizes reg) s
  | .rev reg, s => State.permute (Layout.reversePositions sizes reg) s
  | .qft reg b, s => State.turnQft s reg b
  | .rqft reg b, s => State.turnRqft s reg b
  | .seq a b, s => b.eval (a.eval s)

@[simp] theorem eval_skip {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes) :
    (skip : Expr sizes).eval s = s := rfl

@[simp] theorem eval_seq {k r : Nat} {sizes : Fin r → Nat}
    (a b : Expr sizes) (s : State k sizes) : (a.seq b).eval s = b.eval (a.eval s) := rfl

@[simp] theorem eval_x_x {k r : Nat} {sizes : Fin r → Nat}
    (p : Pos sizes) (s : State k sizes) : (x p).eval ((x p).eval s) = s := by
  simp [eval]

@[simp] theorem eval_rrz_rz {k r : Nat} {sizes : Fin r → Nat}
    (q : Nat) (p : Pos sizes) (s : State k sizes) :
    (rrz q p).eval ((rz q p).eval s) = s := by
  simp [eval]

@[simp] theorem eval_rz_rrz {k r : Nat} {sizes : Fin r → Nat}
    (q : Nat) (p : Pos sizes) (s : State k sizes) :
    (rz q p).eval ((rrz q p).eval s) = s := by
  simp [eval]

@[simp] theorem eval_srr_sr {k r : Nat} {sizes : Fin r → Nat}
    (q : Nat) (x : Fin r) (s : State k sizes) :
    (srr q x).eval ((sr q x).eval s) = s := by
  funext p
  by_cases h : p.1 = x ∧ p.2.val ≤ q <;> simp [eval, h]

@[simp] theorem eval_sr_srr {k r : Nat} {sizes : Fin r → Nat}
    (q : Nat) (x : Fin r) (s : State k sizes) :
    (sr q x).eval ((srr q x).eval s) = s := by
  funext p
  by_cases h : p.1 = x ∧ p.2.val ≤ q <;> simp [eval, h]

@[simp] theorem eval_rshift_lshift {k r : Nat} {sizes : Fin r → Nat}
    (reg : Fin r) (s : State k sizes) :
    (rshift reg).eval ((lshift reg).eval s) = s := by
  simp only [eval, State.permute_trans, Layout.right_left, State.permute_one]

@[simp] theorem eval_lshift_rshift {k r : Nat} {sizes : Fin r → Nat}
    (reg : Fin r) (s : State k sizes) :
    (lshift reg).eval ((rshift reg).eval s) = s := by
  simp only [eval, State.permute_trans, Layout.left_right, State.permute_one]

@[simp] theorem eval_rev_rev {k r : Nat} {sizes : Fin r → Nat}
    (reg : Fin r) (s : State k sizes) : (rev reg).eval ((rev reg).eval s) = s := by
  simp only [eval, State.permute_trans, Layout.reverse_reverse, State.permute_one]

/-- Every coordinate outside syntactic support retains its complete symbolic value. -/
theorem eval_fresh {k r : Nat} {sizes : Fin r → Nat}
    (e : Expr sizes) (s : State k sizes) (p : Pos sizes) (hp : p ∉ e.support) :
    e.eval s p = s p := by
  induction e generalizing s with
  | skip => rfl
  | x target =>
    have hne : p ≠ target := by simpa [support] using hp
    simp [eval, Function.update_of_ne hne]
  | rz q target =>
    have hne : p ≠ target := by simpa [support] using hp
    simp [eval, Function.update_of_ne hne]
  | rrz q target =>
    have hne : p ≠ target := by simpa [support] using hp
    simp [eval, Function.update_of_ne hne]
  | cu control body ih =>
    have hf : p ∉ body.support := fun h => hp (Finset.mem_insert_of_mem h)
    cases h : (s control).bit <;> simp [eval, h, ih s hf]
  | sr q reg =>
    have hf : ¬(p.1 = reg ∧ p.2.val ≤ q) := by simpa [support, register] using hp
    simp [eval, hf]
  | srr q reg =>
    have hf : ¬(p.1 = reg ∧ p.2.val ≤ q) := by simpa [support, register] using hp
    simp [eval, hf]
  | lshift reg =>
    have hf : p.1 ≠ reg := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [eval, State.permute, Function.comp_apply, Layout.leftPositions,
      Layout.onRegister_other, hf]
  | rshift reg =>
    have hf : p.1 ≠ reg := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [eval, State.permute, Function.comp_apply, Layout.rightPositions,
      Layout.onRegister_other, hf]
  | rev reg =>
    have hf : p.1 ≠ reg := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [eval, State.permute, Function.comp_apply, Layout.reversePositions,
      Layout.onRegister_other, hf]
  | qft reg b =>
    have hf : p.1 ≠ reg := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [eval, State.turnQft, hf]
  | rqft reg b =>
    have hf : p.1 ≠ reg := by simpa [support, register] using hp
    rcases p with ⟨y, i⟩
    simp [eval, State.turnRqft, hf]
  | seq a b iha ihb =>
    have hs : p ∉ a.support ∧ p ∉ b.support := by simpa [support] using hp
    exact (ihb (a.eval s) hs.2).trans (iha s hs.1)

end Expr
end VQO.OQASM
