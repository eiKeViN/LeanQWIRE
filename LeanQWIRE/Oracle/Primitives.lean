/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Compiler
public import Mathlib.Logic.Equiv.Prod

/-! # Elementary-gate provenance of the recursive compiler

The compiler emits only NOT, CNOT and Toffoli gates, their inverses, and embeddings into an
unchanged context. This certificate rules out a semantic oracle hidden in a network leaf.
Coordinate rearrangements are explicit, including extraction of a named source variable.
-/

@[expose] public section

namespace LeanQWIRE.Oracle

def notPerm : Equiv.Perm Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

def cnotPerm : Equiv.Perm (Bool × Bool) where
  toFun s := (s.1, s.2 ^^ s.1)
  invFun s := (s.1, s.2 ^^ s.1)
  left_inv s := by rcases s with ⟨a, b⟩; simp
  right_inv s := by rcases s with ⟨a, b⟩; simp

def toffoliPerm : Equiv.Perm ((Bool × Bool) × Bool) where
  toFun s := (s.1, s.2 ^^ (s.1.1 && s.1.2))
  invFun s := (s.1, s.2 ^^ (s.1.1 && s.1.2))
  left_inv s := by rcases s with ⟨⟨a, b⟩, t⟩; simp
  right_inv s := by rcases s with ⟨⟨a, b⟩, t⟩; simp

/-- The gate basis and its arity-preserving context operations. -/
inductive Elementary : {S : Type} → Equiv.Perm S → Prop where
  | not : Elementary notPerm
  | cnot : Elementary cnotPerm
  | toffoli : Elementary toffoliPerm
  | lift {S A B : Type} (e : S ≃ A × B) {g : Equiv.Perm A} (h : Elementary g) :
      Elementary (Network.liftGate e g)
  | inverse {S : Type} {g : Equiv.Perm S} (h : Elementary g) : Elementary g.symm

def Network.Elementary {S : Type} (p : Network S) : Prop := ∀ g ∈ p, Oracle.Elementary g

theorem Network.elementary_nil {S : Type} : Network.Elementary ([] : Network S) := by
  intro g h; cases h

theorem Network.elementary_singleton {S : Type} {g : Equiv.Perm S} (h : Oracle.Elementary g) :
    Network.Elementary [g] := by
  intro k hk
  simpa only [List.mem_singleton.mp hk] using h

theorem Network.Elementary.append {S : Type} {p q : Network S}
    (hp : p.Elementary) (hq : q.Elementary) : (p ++ q).Elementary := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hp g h
  · exact hq g h

theorem Network.Elementary.lift {S A B : Type} (e : S ≃ A × B) {p : Network A}
    (h : p.Elementary) : (Network.lift e p).Elementary := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact Oracle.Elementary.lift e (h a ha)

theorem Network.Elementary.inverse {S : Type} {p : Network S}
    (h : p.Elementary) : (Network.inverse p).Elementary := by
  induction p with
  | nil => exact elementary_nil
  | cons g gs ih =>
    apply Network.Elementary.append
    · apply ih
      intro a ha
      exact h a (List.mem_cons_of_mem g ha)
    · exact elementary_singleton (.inverse (h g (List.mem_cons_self)))

/-- Isolate the result target for a local NOT gate. -/
def targetFocus {A S : Type} : ((A × Bool) × S) ≃ Bool × (A × S) where
  toFun s := (s.1.2, (s.1.1, s.2))
  invFun s := ((s.2.1, s.1), s.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem target_not_elementary {A S : Type} :
    Elementary (targetXor (A := A) (S := S) (fun _ => true)) := by
  have h : targetXor (A := A) (S := S) (fun _ => true) =
      Network.liftGate targetFocus notPerm := by
    apply Equiv.ext
    rintro ⟨⟨x, t⟩, s⟩
    change ((x, t ^^ true), s) = ((x, !t), s)
    simp
  rw [h]
  exact Elementary.lift targetFocus Elementary.not

/-- Isolate a named input and the result target; all other variables remain in the context. -/
def variableFocus {n : ℕ} (i : Fin n) :
    (BoolExpr.var i).State ≃ (Bool × Bool) × (({j : Fin n // j ≠ i} → Bool) × Unit) :=
  (Equiv.prodCongr (Equiv.prodCongr (Equiv.funSplitAt i Bool) (Equiv.refl Bool))
    (Equiv.refl Unit)).trans
    { toFun := fun s => ((s.1.1.1, s.1.2), (s.1.1.2, s.2))
      invFun := fun s => (((s.1.1, s.2.1), s.1.2), s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem variable_elementary {n : ℕ} (i : Fin n) :
    Elementary (targetXor (A := Assignment n) (S := (BoolExpr.var i).work.Basis)
      (fun s => s.1 i)) := by
  have h : targetXor (A := Assignment n) (S := (BoolExpr.var i).work.Basis)
      (fun s => s.1 i) = Network.liftGate (variableFocus i) cnotPerm := by
    apply Equiv.ext
    intro s
    apply (variableFocus i).injective
    simp only [Network.liftGate, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [h]
  exact Elementary.lift (variableFocus i) Elementary.cnot

/-- Isolate the two computed operand ancillas and the result target for local Toffoli. -/
def conjunctionFocus {n : ℕ} (e f : BoolExpr n) : (e.and f).State ≃
    ((Bool × Bool) × Bool) × (Assignment n × (e.work.Basis × f.work.Basis)) where
  toFun s := (((s.2.1.1, s.2.2.1), s.1.2), (s.1.1, (s.2.1.2, s.2.2.2)))
  invFun s := ((s.2.1, s.1.2), ((s.1.1.1, s.2.2.1), (s.1.1.2, s.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem conjunction_elementary {n : ℕ} (e f : BoolExpr n) :
    Elementary (targetXor (A := Assignment n) (S := (e.and f).work.Basis)
      (fun s => s.2.1.1 && s.2.2.1)) := by
  have h : targetXor (A := Assignment n) (S := (e.and f).work.Basis)
      (fun s => s.2.1.1 && s.2.2.1) =
      Network.liftGate (conjunctionFocus e f) toffoliPerm := by
    apply Equiv.ext
    intro s
    apply (conjunctionFocus e f).injective
    simp only [Network.liftGate, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [h]
  exact Elementary.lift (conjunctionFocus e f) Elementary.toffoli

/-- Every emitted leaf is a local elementary reversible gate embedded in an unchanged context. -/
theorem BoolExpr.compile_elementary {n : ℕ} (e : BoolExpr n) : e.compile.Elementary := by
  induction e with
  | const b =>
    cases b
    · exact Network.elementary_nil
    · exact Network.elementary_singleton target_not_elementary
  | var i => exact Network.elementary_singleton (variable_elementary i)
  | not e ih => exact ih.append (Network.elementary_singleton target_not_elementary)
  | xor e f ih jh => exact (ih.lift (xorLeft e f)).append (jh.lift (xorRight e f))
  | and e f ih jh =>
    exact ((((ih.lift (andLeft e f)).append (jh.lift (andRight e f))).append
      (Network.elementary_singleton (conjunction_elementary e f))).append
      (jh.inverse.lift (andRight e f))).append (ih.inverse.lift (andLeft e f))

end LeanQWIRE.Oracle
