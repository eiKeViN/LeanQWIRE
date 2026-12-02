/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.ZX.Basic
public import VyZX.CoreRules.Associators
public import VyZX.CoreRules.Equivalence

/-!
# The stack tensor on both raw ZX models

Arithmetic boundary equalities only transport identity-wire diagrams. Their exact
matrix semantics supplies associators and unitors without introducing new syntax.
-/

@[expose] public section
namespace ViCAR.ZXModel

open VyZX

/-- Identity wires with the output boundary transported along an equality. -/
def wireTransport {n m : Nat} (h : n = m) : ZX n m := (ZX.wires n).cast rfl h

/-- The amplitude matrix of an identity boundary transport. -/
def transportMatrix {n m : Nat} (h : n = m) : Operator n m := by
  subst m
  exact 1

@[simp] theorem denote_wireTransport {n m : Nat} (h : n = m) :
    (wireTransport h).denote = transportMatrix h := by
  subst m
  simp [wireTransport, transportMatrix]

@[simp] theorem transportMatrix_refl (n : Nat) :
    transportMatrix (rfl : n = n) = 1 := rfl

@[simp] theorem transportMatrix_mul {n m k : Nat} (h : n = m) (j : m = k) :
    transportMatrix j * transportMatrix h = transportMatrix (h.trans j) := by
  subst m
  subst k
  simp

@[simp] theorem tensor_transportMatrix {n m k l : Nat} (h : n = m) (j : k = l) :
    tensor (transportMatrix h) (transportMatrix j) =
      transportMatrix (congrArg₂ (· + ·) h j) := by
  subst m
  subst l
  simp

theorem compose_wireTransport {n m k : Nat} (d : ZX n m) (h : m = k) :
    (d.compose (wireTransport h)).denote = (d.cast rfl h).denote := by
  subst k
  simp [wireTransport]

theorem wireTransport_compose {n m k : Nat} (h : n = m) (d : ZX m k) :
    ((wireTransport h).compose d).denote = (d.cast h.symm rfl).denote := by
  subst m
  simp [wireTransport]

/-- Transporting both boundaries preserves and reflects either scalar policy. -/
theorem cast_rel_iff (mode : Mode) {n m n' m' : Nat} (a b : ZX n m)
    (hn : n = n') (hm : m = m') :
    (data mode).Rel (a.cast hn hm) (b.cast hn hm) ↔ (data mode).Rel a b := by
  cases mode with
  | exact => exact ZX.exact_cast_iff a b hn hm
  | projective => exact ZX.proportional_cast_iff a b hn hm

/-- Parallel composition and boundary transports give the source stack tensor. -/
def monoidal (mode : Mode) : MonoidalData (data mode) where
  tensorObj := (· + ·)
  tensorUnit := 0
  tensorHom := ZX.stack
  associator n m k :=
    { hom := wireTransport (Nat.add_assoc n m k)
      inv := wireTransport (Nat.add_assoc n m k).symm }
  leftUnitor n :=
    { hom := wireTransport (Nat.zero_add n)
      inv := wireTransport (Nat.zero_add n).symm }
  rightUnitor n :=
    { hom := wireTransport (Nat.add_zero n)
      inv := wireTransport (Nat.add_zero n).symm }

private theorem transport_inverse (mode : Mode) {n m : Nat} (h : n = m) :
    IsoLaws (D := data mode) ({ hom := wireTransport h, inv := wireTransport h.symm } :
      IsoData (data mode) n m) where
  hom_inv_id := by
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    simp only [ZX.denote_compose, denote_wireTransport, transportMatrix_mul,
      transportMatrix_refl, ZX.denote_wires]
  inv_hom_id := by
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    simp only [ZX.denote_compose, denote_wireTransport, transportMatrix_mul,
      transportMatrix_refl, ZX.denote_wires]

instance monoidalLaws (mode : Mode) : MonoidalLaws (monoidal mode) where
  tensor_congr := by
    cases mode with
    | exact => exact ZX.Exact.stack
    | projective => exact ZX.Proportional.stack
  associator_iso n m k := transport_inverse mode (Nat.add_assoc n m k)
  leftUnitor_iso n := transport_inverse mode (Nat.zero_add n)
  rightUnitor_iso n := transport_inverse mode (Nat.add_zero n)
  tensor_id n m := by
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    simp only [ZX.denote_stack, ZX.denote_wires, tensor_one]
  tensor_comp f g f' g' := rel_of_exact mode (ZX.stack_compose f g f' g').symm
  associator_naturality {n m k n' m' k'} f g h := by
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    rw [compose_wireTransport, wireTransport_compose]
    have hs : ZX.Exact
        (((f.stack g).stack h).cast (Nat.add_assoc n m k) (Nat.add_assoc n' m' k'))
        (f.stack (g.stack h)) := ZX.stack_assoc f g h
    simpa only [ZX.Exact, ZX.cast_cast, ZX.cast_rfl] using
      hs.cast (Nat.add_assoc n m k).symm rfl
  leftUnitor_naturality {n m} f := by
    change ZX n m at f
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    rw [compose_wireTransport, wireTransport_compose]
    have hs : ZX.Exact
        ((ZX.empty.stack f).cast (Nat.zero_add n) (Nat.zero_add m)) f :=
      ZX.stack_empty_left f
    simpa only [ZX.Exact, ZX.cast_cast, ZX.cast_rfl, ZX.wires_zero] using hs.cast (Nat.zero_add n).symm rfl
  rightUnitor_naturality {n m} f := by
    change ZX n m at f
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    rw [compose_wireTransport, wireTransport_compose]
    have hs : ZX.Exact
        ((f.stack ZX.empty).cast (Nat.add_zero n) (Nat.add_zero m)) f :=
      ZX.stack_empty_right f
    simpa only [ZX.Exact, ZX.cast_cast, ZX.cast_rfl, ZX.wires_zero] using hs.cast (Nat.add_zero n).symm rfl
  pentagon n m k l := by
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    simp only [ZX.denote_compose, ZX.denote_stack, denote_wireTransport, ZX.denote_wires,
      ← transportMatrix_refl, tensor_transportMatrix, transportMatrix_mul]
  triangle n m := by
    apply rel_of_exact mode
    dsimp only [data, monoidal] at *
    change _ = _
    simp only [ZX.denote_compose, ZX.denote_stack, denote_wireTransport, ZX.denote_wires,
      ← transportMatrix_refl, tensor_transportMatrix, transportMatrix_mul]

end ViCAR.ZXModel
