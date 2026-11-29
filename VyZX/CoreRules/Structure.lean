/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Transport
public import VyZX.Permutations.Matrix

/-! # Dimension transport and exact structural equations for ZX diagrams

All equations in this module retain exact complex amplitudes. Transport follows the
old-width-to-new-width equality; its matrix action is explicit basis reindexing.
-/

@[expose] public section
namespace VyZX
open SQIR

theorem split_assoc_left {a b c : Nat} (x : Register (a + (b + c))) :
    (Register.splitAdd a b ((Register.splitAdd (a + b) c
      (registerCast (Nat.add_assoc a b c) x)).1)).1 =
      (Register.splitAdd a (b + c) x).1 := by
  funext q
  simp only [splitAdd_fst_apply, registerCast_apply]
  congr 1

theorem split_assoc_middle {a b c : Nat} (x : Register (a + (b + c))) :
    (Register.splitAdd a b ((Register.splitAdd (a + b) c
      (registerCast (Nat.add_assoc a b c) x)).1)).2 =
      (Register.splitAdd b c ((Register.splitAdd a (b + c) x).2)).1 := by
  funext q
  simp only [splitAdd_fst_apply, splitAdd_snd_apply, registerCast_apply]
  congr 1

theorem split_assoc_right {a b c : Nat} (x : Register (a + (b + c))) :
    (Register.splitAdd (a + b) c (registerCast (Nat.add_assoc a b c) x)).2 =
      (Register.splitAdd b c ((Register.splitAdd a (b + c) x).2)).2 := by
  funext q
  simp only [splitAdd_fst_apply, splitAdd_snd_apply, registerCast_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd]
  omega

/-- An explicit graph of parallel identity wires, including the empty diagram. -/
def ZX.wires : (n : Nat) → ZX n n
  | 0 => .empty
  | n + 1 => (ZX.wire.stack (wires n)).cast (Nat.add_comm 1 n) (Nat.add_comm 1 n)

@[simp] theorem ZX.wires_zero : wires 0 = ZX.empty := rfl

@[simp] theorem ZX.denote_wires (n : Nat) : (wires n).denote = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wires, denote_cast, denote, ih, tensor_one]
    exact Matrix.submatrix_one_equiv _

/-- Sequential composition is associative in the exact matrix semantics. -/
theorem ZX.compose_assoc {n m k l : Nat} (d : ZX n m) (e : ZX m k) (f : ZX k l) :
    ((d.compose e).compose f).denote = (d.compose (e.compose f)).denote := by
  simp only [denote]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Parallel and sequential composition satisfy the interchange law. -/
theorem ZX.stack_compose {n m k n' m' k' : Nat}
    (d : ZX n m) (e : ZX m k) (f : ZX n' m') (g : ZX m' k') :
    ((d.compose e).stack (f.compose g)).denote =
      ((d.stack f).compose (e.stack g)).denote := by
  simp only [denote]
  exact tensor_mul _ _ _ _

/-- Reassociation only transports the boundary widths; wire order is unchanged. -/
theorem ZX.stack_assoc {n m k l p q : Nat} (d : ZX n m) (e : ZX k l) (f : ZX p q) :
    (((d.stack e).stack f).cast (Nat.add_assoc n k p) (Nat.add_assoc m l q)).denote =
      (d.stack (e.stack f)).denote := by
  ext y x
  simp only [denote_cast, Matrix.submatrix_apply, denote_stack, tensor_apply,
    split_assoc_left, split_assoc_middle, split_assoc_right, mul_assoc]

theorem ZX.stack_empty_left {n m : Nat} (d : ZX n m) :
    ((ZX.empty.stack d).cast (Nat.zero_add n) (Nat.zero_add m)).denote = d.denote := by
  ext y x
  simp only [denote_cast, Matrix.submatrix_apply, denote_stack, tensor_apply, denote_empty, Matrix.one_apply]
  rw [ite_eq_left (Subsingleton.elim _ _), one_mul]
  congr 1 <;> funext q <;> simp only [splitAdd_snd_apply, registerCast_apply]
  all_goals congr 1 <;> apply Fin.ext <;> simp

theorem ZX.stack_empty_right {n m : Nat} (d : ZX n m) :
    ((d.stack ZX.empty).cast (Nat.add_zero n) (Nat.add_zero m)).denote = d.denote := by
  ext y x
  simp only [denote_cast, Matrix.submatrix_apply, denote_stack, tensor_apply,
    denote_empty, Matrix.one_apply]
  rw [ite_eq_left (Subsingleton.elim _ _), mul_one]
  congr 1

@[simp] theorem ZX.wires_compose {n m : Nat} (d : ZX n m) :
    ((wires n).compose d).denote = d.denote := by simp [denote]

@[simp] theorem ZX.compose_wires {n m : Nat} (d : ZX n m) :
    (d.compose (wires m)).denote = d.denote := by simp [denote]

theorem ZX.stack_congr {n m k l : Nat} {d d' : ZX n m} {e e' : ZX k l}
    (hd : d.denote = d'.denote) (he : e.denote = e'.denote) :
    (d.stack e).denote = (d'.stack e').denote := by simp only [denote, hd, he]

theorem ZX.compose_congr {n m k : Nat} {d d' : ZX n m} {e e' : ZX m k}
    (hd : d.denote = d'.denote) (he : e.denote = e'.denote) :
    (d.compose e).denote = (d'.compose e').denote := by simp only [denote, hd, he]

/-- A single graph operation on the untouched second block can be factored out. -/
theorem ZX.stack_split {n m k l : Nat} (d : ZX n m) (e : ZX k l) :
    (d.stack e).denote =
      ((d.stack (wires k)).compose ((wires m).stack e)).denote := by
  rw [← stack_compose]
  simp only [denote, denote_wires, Matrix.one_mul, Matrix.mul_one]

/-- Operations on disjoint blocks commute before being joined into a stack. -/
theorem ZX.disjoint_blocks {n m k l : Nat} (d : ZX n m) (e : ZX k l) :
    (((wires n).stack e).compose (d.stack (wires l))).denote =
      ((d.stack (wires k)).compose ((wires m).stack e)).denote := by
  rw [← stack_compose, ← stack_compose]
  simp only [denote, denote_wires, Matrix.one_mul, Matrix.mul_one]

end VyZX
