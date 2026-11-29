/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Proportional
public import VyZX.CoreRules.Structure

/-! # Equivalence transport across typed diagram boundaries

These rules connect the V1 semantic relations to V2 boundary transports. The
transport equality cannot introduce or discard a scalar factor.
-/

@[expose] public section
namespace VyZX.ZX

theorem Exact.cast {n m n' m'} {a b : ZX n m} (h : Exact a b)
    (hn : n = n') (hm : m = m') : Exact (a.cast hn hm) (b.cast hn hm) := by
  subst n'; subst m'
  exact h

theorem ProportionalBy.cast {n m n' m'} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) (hn : n = n') (hm : m = m') :
    ProportionalBy c (a.cast hn hm) (b.cast hn hm) := by
  subst n'; subst m'
  exact h

theorem Proportional.cast {n m n' m'} {a b : ZX n m} (h : Proportional a b)
    (hn : n = n') (hm : m = m') : Proportional (a.cast hn hm) (b.cast hn hm) := by
  subst n'; subst m'
  exact h

/-- A transport can also be removed from both sides of an equivalence. -/
theorem exact_cast_iff {n m n' m'} (a b : ZX n m) (hn : n = n') (hm : m = m') :
    Exact (a.cast hn hm) (b.cast hn hm) ↔ Exact a b := by
  subst n'; subst m'
  rfl

theorem proportionalBy_cast_iff {n m n' m'} (c : ℂ) (a b : ZX n m)
    (hn : n = n') (hm : m = m') :
    ProportionalBy c (a.cast hn hm) (b.cast hn hm) ↔ ProportionalBy c a b := by
  subst n'; subst m'
  rfl

theorem proportional_cast_iff {n m n' m'} (a b : ZX n m)
    (hn : n = n') (hm : m = m') :
    Proportional (a.cast hn hm) (b.cast hn hm) ↔ Proportional a b := by
  subst n'; subst m'
  rfl

end VyZX.ZX
