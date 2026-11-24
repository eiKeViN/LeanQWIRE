/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Phase
public import SQIR.Syntax.Basic
public import Mathlib.Data.Fintype.Sigma

/-! # Finite symbolic OQASM states

The schema fixes register widths; mode environments are separate propositions.
`nor` and `phi` retain the source's local scalar phase explicitly.  Relative
Fourier phases are finite binary fractions, with precision checked separately.
-/

@[expose] public section
namespace VQO.OQASM
open scoped BigOperators

/-- A bounded coordinate in a finite family of registers. -/
abbrev Pos {r : Nat} (sizes : Fin r → Nat) := Σ x : Fin r, Fin (sizes x)

/-- Source `nval`/`qval`, with exact finite dyadic phases in full turns. -/
inductive Val (precision : Nat) where
  | nor (bit : Bool) (phase : Phase precision)
  | phi (phase relative : Phase precision)
  deriving DecidableEq, Repr

namespace Val

def isNor {k : Nat} : Val k → Bool
  | .nor _ _ => true
  | .phi _ _ => false

def phase {k : Nat} : Val k → Phase k
  | .nor _ p | .phi p _ => p

def relative {k : Nat} : Val k → Phase k
  | .nor _ _ => 0
  | .phi _ p => p

def bit {k : Nat} : Val k → Bool
  | .nor b _ => b
  | .phi _ _ => false

def putBit {k : Nat} : Val k → Bool → Val k
  | .nor _ p, b => .nor b p
  | v@(.phi _ _), _ => v

def flip {k : Nat} : Val k → Val k
  | .nor b p => .nor (!b) p
  | v@(.phi _ _) => v

def rotate {k : Nat} (q : Nat) : Val k → Val k
  | .nor b p => .nor b (if b then p + Phase.dyadic k q else p)
  | .phi p t => .phi p (t + Phase.dyadic k q)

def unrotate {k : Nat} (q : Nat) : Val k → Val k
  | .nor b p => .nor b (if b then p - Phase.dyadic k q else p)
  | .phi p t => .phi p (t - Phase.dyadic k q)

@[simp] theorem flip_flip {k : Nat} (v : Val k) : v.flip.flip = v := by
  cases v <;> simp [flip]

@[simp] theorem unrotate_rotate {k : Nat} (q : Nat) (v : Val k) :
    (v.rotate q).unrotate q = v := by
  cases v with
  | nor b p => cases b <;> simp [rotate, unrotate]
  | phi p t => simp [rotate, unrotate]

@[simp] theorem rotate_unrotate {k : Nat} (q : Nat) (v : Val k) :
    (v.unrotate q).rotate q = v := by
  cases v with
  | nor b p => cases b <;> simp [rotate, unrotate]
  | phi p t => simp [rotate, unrotate]

@[simp] theorem phase_flip {k : Nat} (v : Val k) : v.flip.phase = v.phase := by
  cases v <;> rfl

@[simp] theorem bit_flip {k : Nat} (b : Bool) (p : Phase k) :
    (Val.nor b p).flip.bit = !b := rfl

@[simp] theorem isNor_flip {k : Nat} (v : Val k) : v.flip.isNor = v.isNor := by
  cases v <;> rfl

@[simp] theorem isNor_rotate {k : Nat} (v : Val k) (q : Nat) :
    (v.rotate q).isNor = v.isNor := by cases v <;> rfl

@[simp] theorem isNor_unrotate {k : Nat} (v : Val k) (q : Nat) :
    (v.unrotate q).isNor = v.isNor := by cases v <;> rfl

/-- The actual one-qubit vector, including its scalar phase. -/
noncomputable def amplitude {k : Nat} : Val k → Bool → ℂ
  | .nor b p, a => Phase.factor p * if a = b then 1 else 0
  | .phi p t, a => Phase.factor p * SQIR.Examples.QFT.root *
      if a then Phase.factor t else 1

end Val

/-- The independent, executable symbolic state domain. -/
abbrev State (precision : Nat) {r : Nat} (sizes : Fin r → Nat) := Pos sizes → Val precision

namespace State

def zero {k r : Nat} {sizes : Fin r → Nat} : State k sizes := fun _ => .nor false 0

def permute {k r : Nat} {sizes : Fin r → Nat}
    (p : Equiv.Perm (Pos sizes)) (s : State k sizes) : State k sizes := s ∘ p

/-- Tensor-product amplitudes at actual physical register coordinates. -/
noncomputable def denote {k r n : Nat} {sizes : Fin r → Nat}
    (layout : Pos sizes ≃ Fin n) (s : State k sizes) (x : SQIR.Register n) : ℂ :=
  ∏ p : Pos sizes, (s p).amplitude (x (layout p))

@[simp] theorem permute_one {k r : Nat} {sizes : Fin r → Nat} (s : State k sizes) :
    permute (Equiv.refl _) s = s := rfl

@[simp] theorem permute_trans {k r : Nat} {sizes : Fin r → Nat}
    (p q : Equiv.Perm (Pos sizes)) (s : State k sizes) :
    permute q (permute p s) = permute (q.trans p) s := rfl

end State

/-- Relative phase of coordinate `i` after the source's partial, unreversed QFT.
The prefix uses successive binary suffixes; the remaining coordinates receive H.
-/
def qftPhase {k n : Nat} (b : Nat) (bits : Fin n → Bool) (i : Fin n) : Phase k :=
  Phase.ofBits fun j : Fin k =>
    if i.val < b then
      if h : i.val + j.val < b ∧ i.val + j.val < n then
        bits ⟨i.val + j.val, h.2⟩ else false
    else if j.val = 0 then bits i else false

end VQO.OQASM
