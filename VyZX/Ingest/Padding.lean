/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure
public import VyZX.CoreData.CapCup

/-! # Padding and routing actual ZX graphs

Padding retains arbitrary rectangular arities. Routing is built from the verified
finite-wire compiler, so no arbitrary permutation constructor is added to ZX.
-/
@[expose] public section
namespace VyZX
open SQIR

def ZX.padTop {n m : Nat} (p : Nat) (d : ZX n m) : ZX (p + n) (p + m) :=
  (wires p).stack d

def ZX.padBottom {n m : Nat} (p : Nat) (d : ZX n m) : ZX (n + p) (m + p) :=
  d.stack (wires p)

def ZX.padBottomOne {n m : Nat} (d : ZX n m) : ZX (n + 1) (m + 1) := padBottom 1 d

@[simp] theorem ZX.denote_padTop {n m : Nat} (p : Nat) (d : ZX n m) :
    (padTop p d).denote = tensor 1 d.denote := by simp [padTop]

@[simp] theorem ZX.denote_padBottom {n m : Nat} (p : Nat) (d : ZX n m) :
    (padBottom p d).denote = tensor d.denote 1 := by simp [padBottom]

theorem ZX.padTop_contract {n m : Nat} (p q : Nat) (d : ZX n m) :
    ((padTop (p + q) d).cast (Nat.add_assoc p q n) (Nat.add_assoc p q m)).denote =
      (padTop p (padTop q d)).denote := by
  simpa only [padTop, denote_cast, denote_stack, denote_wires, tensor_one] using
    stack_assoc (wires p) (wires q) d

theorem ZX.padBottom_contract {n m : Nat} (p q : Nat) (d : ZX n m) :
    ((padBottom q (padBottom p d)).cast (Nat.add_assoc n p q) (Nat.add_assoc m p q)).denote =
      (padBottom (p + q) d).denote := by
  simpa only [padBottom, denote_cast, denote_stack, denote_wires, tensor_one] using
    stack_assoc d (wires p) (wires q)

theorem ZX.padTop_bottom {n m : Nat} (p q : Nat) (d : ZX n m) :
    ((padBottom q (padTop p d)).cast (Nat.add_assoc p n q) (Nat.add_assoc p m q)).denote =
      (padTop p (padBottom q d)).denote := stack_assoc (wires p) d (wires q)

theorem ZX.denote_padTop_bottom {n m : Nat} (p q : Nat) (d : ZX n m) :
    (padTop p (padBottom q d)).denote = tensor 1 (tensor d.denote 1) := by simp

theorem ZX.denote_padBottom_top {n m : Nat} (p q : Nat) (d : ZX n m) :
    (padBottom q (padTop p d)).denote = tensor (tensor 1 d.denote) 1 := by simp

theorem ZX.padTop_compose {n m l : Nat} (p : Nat) (d : ZX n m) (e : ZX m l) :
    (padTop p (d.compose e)).denote = ((padTop p d).compose (padTop p e)).denote := by
  simp only [denote_padTop, denote_compose, ← tensor_mul, Matrix.one_mul]

theorem ZX.padBottom_compose {n m l : Nat} (p : Nat) (d : ZX n m) (e : ZX m l) :
    (padBottom p (d.compose e)).denote = ((padBottom p d).compose (padBottom p e)).denote := by
  simp only [denote_padBottom, denote_compose, ← tensor_mul, Matrix.one_mul]

/-- Execute a local graph on a contiguous block after routing its wires into position. -/
def ZX.routeBlock {k r n : Nat} (e : Fin (k + r) ≃ Fin n) (h : k + r = n)
    (d : ZX k k) : ZX n n :=
  ((ofWireEquiv e.symm h.symm).compose (d.padBottom r)).compose (ofWireEquiv e h)

theorem ZX.denote_routeBlock {k r n : Nat} (e : Fin (k + r) ≃ Fin n) (h : k + r = n)
    (d : ZX k k) :
    (routeBlock e h d).denote = (tensor d.denote (1 : Operator r r)).submatrix
      (wireRegister e).symm (wireRegister e).symm := by
  simp only [routeBlock, denote_compose, denote_padBottom, denote_ofWireEquiv]
  rw [wireEquivalenceMatrix_mul, mul_wireEquivalenceMatrix]
  rfl

theorem ZX.denote_routeBlock_apply {k r n : Nat} (e : Fin (k + r) ≃ Fin n)
    (h : k + r = n) (d : ZX k k) (y x : Register n) :
    (routeBlock e h d).denote y x =
      d.denote (fun i => y (e (i.castAdd r))) (fun i => x (e (i.castAdd r))) *
        if (fun i : Fin r => y (e (i.natAdd k))) =
          (fun i : Fin r => x (e (i.natAdd k))) then 1 else 0 := by
  rw [denote_routeBlock, Matrix.submatrix_apply, tensor_apply]
  rfl

end VyZX
