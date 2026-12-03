/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Typed raw APROP diagrams

The boundary indices enforce that sequential composition connects equally sized registers.
Generator labels have no fixed arity: as in TensorRocq, each occurrence chooses its input
and output sizes. This is raw syntax before imposing equations. The native `permutation`
constructor makes an explicit finite port equivalence available without encoding it as a
chosen swap decomposition.

Mathlib's free monoidal category generates structural morphisms on object expressions; it
does not supply this arity-polymorphic generator syntax with cups and caps.
-/

@[expose] public section

universe u v w

namespace TensorLean

/-- Raw typed diagrams, with arbitrary-arity generator occurrences and compact structure. -/
inductive AProp (G : Type u) : ℕ → ℕ → Type u where
  | identity (n : ℕ) : AProp G n n
  | swap (n m : ℕ) : AProp G (n + m) (m + n)
  | cup (n : ℕ) : AProp G 0 (n + n)
  | cap (n : ℕ) : AProp G (n + n) 0
  | compose {n m k : ℕ} (left : AProp G n m) (right : AProp G m k) : AProp G n k
  | stack {n m p q : ℕ} (left : AProp G n m) (right : AProp G p q) :
      AProp G (n + p) (m + q)
  | generator (label : G) (n m : ℕ) : AProp G n m
  | permutation {n m : ℕ} (ports : Fin n ≃ Fin m) : AProp G n m

namespace AProp

variable {G : Type u} {H : Type v} {K : Type w} {n m : ℕ}

/-- Relabel every generator occurrence while preserving typed composition structure. -/
def mapLabels (f : G → H) : {n m : ℕ} → AProp G n m → AProp H n m
  | _, _, .identity n => .identity n
  | _, _, .swap n m => .swap n m
  | _, _, .cup n => .cup n
  | _, _, .cap n => .cap n
  | _, _, .compose t s => .compose (mapLabels f t) (mapLabels f s)
  | _, _, .stack t s => .stack (mapLabels f t) (mapLabels f s)
  | _, _, .generator label n m => .generator (f label) n m
  | _, _, .permutation ports => .permutation ports

@[simp] theorem mapLabels_id (t : AProp G n m) : t.mapLabels id = t := by
  induction t <;> simp_all [mapLabels]

@[simp] theorem mapLabels_comp (t : AProp G n m) (f : G → H) (h : H → K) :
    (t.mapLabels f).mapLabels h = t.mapLabels (h ∘ f) := by
  induction t <;> simp_all [mapLabels]

/-- Transport boundary sizes along equalities, without changing diagram constructors. -/
def cast {n' m' : ℕ} (hn : n = n') (hm : m = m') (t : AProp G n m) :
    AProp G n' m' := hn ▸ hm ▸ t

@[simp] theorem cast_rfl (t : AProp G n m) : t.cast rfl rfl = t := rfl

@[simp] theorem cast_self (t : AProp G n m) (hn : n = n) (hm : m = m) :
    t.cast hn hm = t := rfl

@[simp] theorem mapLabels_cast {n' m' : ℕ} (t : AProp G n m)
    (hn : n = n') (hm : m = m') (f : G → H) :
    (t.cast hn hm).mapLabels f = (t.mapLabels f).cast hn hm := by
  subst n'; subst m'; rfl

/-- Number of syntax nodes, retaining each generator and structural constructor. -/
def size : {n m : ℕ} → AProp G n m → ℕ
  | _, _, .compose t s => t.size + s.size + 1
  | _, _, .stack t s => t.size + s.size + 1
  | _, _, _ => 1

@[simp] theorem size_mapLabels (t : AProp G n m) (f : G → H) :
    (t.mapLabels f).size = t.size := by
  induction t <;> simp_all [mapLabels, size]

@[simp] theorem size_cast {n' m' : ℕ} (t : AProp G n m) (hn : n = n') (hm : m = m') :
    (t.cast hn hm).size = t.size := by
  subst n'; subst m'; rfl

/-- Structural congruence with a supplied relation on corresponding generator labels.
It does not impose monoidal or compact equations on differently shaped terms. -/
inductive Related (r : G → H → Prop) : {n m : ℕ} → AProp G n m → AProp H n m → Prop where
  | identity (n : ℕ) : Related r (.identity n) (.identity n)
  | swap (n m : ℕ) : Related r (.swap n m) (.swap n m)
  | cup (n : ℕ) : Related r (.cup n) (.cup n)
  | cap (n : ℕ) : Related r (.cap n) (.cap n)
  | compose {n m k : ℕ} {t : AProp G n m} {s : AProp G m k}
      {t' : AProp H n m} {s' : AProp H m k}
      (left : Related r t t') (right : Related r s s') :
      Related r (.compose t s) (.compose t' s')
  | stack {n m p q : ℕ} {t : AProp G n m} {s : AProp G p q}
      {t' : AProp H n m} {s' : AProp H p q}
      (left : Related r t t') (right : Related r s s') :
      Related r (.stack t s) (.stack t' s')
  | generator {g : G} {h : H} (n m : ℕ) (label : r g h) :
      Related r (.generator g n m) (.generator h n m)
  | permutation {n m : ℕ} (ports : Fin n ≃ Fin m) :
      Related r (.permutation ports) (.permutation ports)

/-- Reflexive label relations induce reflexive structural relations. -/
theorem Related.refl {r : G → G → Prop} (hr : ∀ g, r g g) (t : AProp G n m) :
    Related r t t := by
  induction t with
  | identity n => exact .identity n
  | swap n m => exact .swap n m
  | cup n => exact .cup n
  | cap n => exact .cap n
  | compose t s ht hs => exact .compose ht hs
  | stack t s ht hs => exact .stack ht hs
  | generator g n m => exact .generator n m (hr g)
  | permutation e => exact .permutation e

/-- Reversing a structural relation reverses the supplied label relation. -/
theorem Related.symm {r : G → H → Prop} {t : AProp G n m} {s : AProp H n m}
    (h : Related r t s) : Related (fun b a => r a b) s t := by
  induction h with
  | identity n => exact .identity n
  | swap n m => exact .swap n m
  | cup n => exact .cup n
  | cap n => exact .cap n
  | compose _ _ ht hs => exact .compose ht hs
  | stack _ _ ht hs => exact .stack ht hs
  | generator n m h => exact .generator n m h
  | permutation e => exact .permutation e

end AProp
end TensorLean
