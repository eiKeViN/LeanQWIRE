/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.ZXCore

/-! # Explicit boundary transport for ZX diagrams

This foundational interface allows V1 clients to change arithmetic width expressions
without importing higher diagram rules or permutation synthesis.
-/
@[expose] public section
namespace VyZX
open SQIR

/-- New-to-old Boolean basis equivalence induced by a width equality. -/
def registerCast {n n' : Nat} (h : n = n') : Register n' ≃ Register n := by
  subst n'
  exact Equiv.refl _

@[simp] theorem registerCast_rfl (n : Nat) : registerCast (rfl : n = n) = Equiv.refl _ := rfl

@[simp] theorem registerCast_apply {n m : Nat} (h : n = m) (x : Register m) (q : Fin n) :
    registerCast h x q = x (Fin.cast h q) := by subst m; rfl

/-- Transport both boundary widths along ordinary natural-number equality. -/
def ZX.cast {n m n' m' : Nat} (d : ZX n m) (hn : n = n') (hm : m = m') : ZX n' m' :=
  hn ▸ hm ▸ d

@[simp] theorem ZX.cast_rfl {n m : Nat} (d : ZX n m) : d.cast rfl rfl = d := rfl

@[simp] theorem ZX.cast_cast {n m n' m' n'' m'' : Nat} (d : ZX n m)
    (hn : n = n') (hm : m = m') (hn' : n' = n'') (hm' : m' = m'') :
    (d.cast hn hm).cast hn' hm' = d.cast (hn.trans hn') (hm.trans hm') := by
  subst n'; subst m'; subst n''; subst m''
  rfl

/-- Syntactic equality transport has exactly the corresponding basis transport. -/
theorem ZX.denote_cast {n m n' m' : Nat} (d : ZX n m) (hn : n = n') (hm : m = m') :
    (d.cast hn hm).denote = d.denote.submatrix (registerCast hm) (registerCast hn) := by
  subst n'; subst m'
  rfl

@[simp] theorem ZX.cast_compose {n m k n' m' k' : Nat}
    (d : ZX n m) (e : ZX m k) (hn : n = n') (hm : m = m') (hk : k = k') :
    (d.cast hn hm).compose (e.cast hm hk) = (d.compose e).cast hn hk := by
  subst n'; subst m'; subst k'
  rfl

@[simp] theorem ZX.cast_stack {n m k l n' m' k' l' : Nat}
    (d : ZX n m) (e : ZX k l) (hn : n = n') (hm : m = m')
    (hk : k = k') (hl : l = l') :
    (d.cast hn hm).stack (e.cast hk hl) =
      (d.stack e).cast (congrArg₂ (· + ·) hn hk) (congrArg₂ (· + ·) hm hl) := by
  subst n'; subst m'; subst k'; subst l'
  rfl


end VyZX
