/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.Partition

/-! # Full Heisenberg predicates and semantic structural rules

Atoms, finite intersections, disjunctions and partitioned local constraints share the existing
+1-eigenspace semantics. `bottom` is false, including on the zero vector, whereas atomic and
intersection predicates admit zero. The separated constructor retains the source constraint
meaning; pure-product characterization needs the additional stage-two hypotheses.
-/

@[expose] public section

namespace HeisenbergLogic

/-- Source-style quantum predicates with intrinsic register width and wire partitions. -/
inductive Predicate (n : Nat) where
  | atom (operator : Operator n)
  | cap (operators : List (Operator n))
  | cup (left right : Predicate n)
  | sep (specification : SepSpec n)
  | bottom

namespace Predicate

variable {n : Nat}

/-- Predicate meaning on possibly unnormalized full-register vectors. -/
def Holds : Predicate n → (SQIR.Register n → ℂ) → Prop
  | .atom A, ψ => Satisfies A ψ
  | .cap As, ψ => SatisfiesAll As ψ
  | .cup P Q, ψ => Holds P ψ ∨ Holds Q ψ
  | .sep s, ψ => SatisfiesAll s.operators ψ
  | .bottom, _ => False

@[simp] theorem holds_atom (A : Operator n) (ψ : SQIR.Register n → ℂ) :
    (atom A).Holds ψ ↔ Satisfies A ψ := Iff.rfl

@[simp] theorem holds_cap (As : List (Operator n)) (ψ : SQIR.Register n → ℂ) :
    (cap As).Holds ψ ↔ SatisfiesAll As ψ := Iff.rfl

@[simp] theorem holds_cup (P Q : Predicate n) (ψ : SQIR.Register n → ℂ) :
    (cup P Q).Holds ψ ↔ P.Holds ψ ∨ Q.Holds ψ := Iff.rfl

@[simp] theorem holds_sep (s : SepSpec n) (ψ : SQIR.Register n → ℂ) :
    (sep s).Holds ψ ↔ SatisfiesAll s.operators ψ := Iff.rfl

@[simp] theorem not_holds_bottom (ψ : SQIR.Register n → ℂ) : ¬ bottom.Holds ψ :=
  fun h => h

@[simp] theorem holds_cap_nil (ψ : SQIR.Register n → ℂ) : (cap []).Holds ψ :=
  satisfiesAll_nil ψ

@[simp] theorem holds_cap_cons (A : Operator n) (As : List (Operator n))
    (ψ : SQIR.Register n → ℂ) :
    (cap (A :: As)).Holds ψ ↔ Satisfies A ψ ∧ (cap As).Holds ψ :=
  satisfiesAll_cons A As ψ

@[simp] theorem holds_cap_singleton (A : Operator n) (ψ : SQIR.Register n → ℂ) :
    (cap [A]).Holds ψ ↔ (atom A).Holds ψ := by simp [Holds, SatisfiesAll]

@[simp] theorem holds_cap_append (As Bs : List (Operator n)) (ψ : SQIR.Register n → ℂ) :
    (cap (As ++ Bs)).Holds ψ ↔ (cap As).Holds ψ ∧ (cap Bs).Holds ψ := by
  constructor
  · intro h
    exact ⟨fun A hA => h A (List.mem_append_left _ hA),
      fun A hA => h A (List.mem_append_right _ hA)⟩
  · rintro ⟨hA, hB⟩ A h
    exact (List.mem_append.mp h).elim (hA A) (hB A)

/-- Semantic implication on all input vectors. -/
def Entails (P Q : Predicate n) : Prop := ∀ ψ, P.Holds ψ → Q.Holds ψ

/-- Semantic equivalence of complete predicate meanings. -/
def Equivalent (P Q : Predicate n) : Prop := ∀ ψ, P.Holds ψ ↔ Q.Holds ψ

namespace Entails

theorem refl (P : Predicate n) : Entails P P := fun _ h => h

theorem trans {P Q R : Predicate n} (h : Entails P Q) (h' : Entails Q R) :
    Entails P R := fun ψ hψ => h' ψ (h ψ hψ)

theorem bottom (P : Predicate n) : Entails .bottom P := fun _ h => h.elim

theorem cap_nil (P : Predicate n) : Entails P (.cap []) := fun ψ _ => satisfiesAll_nil ψ

theorem cup_left (P Q : Predicate n) : Entails P (.cup P Q) := fun _ h => Or.inl h

theorem cup_right (P Q : Predicate n) : Entails Q (.cup P Q) := fun _ h => Or.inr h

theorem cup {P P' Q Q' : Predicate n} (h : Entails P Q) (h' : Entails P' Q') :
    Entails (.cup P P') (.cup Q Q') := fun ψ => Or.imp (h ψ) (h' ψ)

/-- Additional simultaneous assumptions may be discarded. -/
theorem cap_of_subset {As Bs : List (Operator n)} (h : ∀ A ∈ Bs, A ∈ As) :
    Entails (.cap As) (.cap Bs) := fun _ hψ A hA => hψ A (h A hA)

theorem cap_atom {As : List (Operator n)} {A : Operator n} (hA : A ∈ As) :
    Entails (.cap As) (.atom A) := fun _ hψ => hψ A hA

theorem atom_cap (A : Operator n) : Entails (.atom A) (.cap [A]) := by
  intro ψ hψ
  simpa using hψ

/-- Simultaneous fixed vectors satisfy an ordered product, with no commutation premise. -/
theorem mul (A B : Operator n) : Entails (.cap [A, B]) (.atom (A * B)) := by
  intro ψ hψ
  exact (hψ A (by simp)).mul (hψ B (by simp))

end Entails

namespace Equivalent

theorem refl (P : Predicate n) : Equivalent P P := fun _ => Iff.rfl

theorem symm {P Q : Predicate n} (h : Equivalent P Q) : Equivalent Q P :=
  fun ψ => (h ψ).symm

theorem trans {P Q R : Predicate n} (h : Equivalent P Q) (h' : Equivalent Q R) :
    Equivalent P R := fun ψ => (h ψ).trans (h' ψ)

theorem entails {P Q : Predicate n} (h : Equivalent P Q) : Entails P Q :=
  fun ψ => (h ψ).mp

theorem of_entails {P Q : Predicate n} (h : Entails P Q) (h' : Entails Q P) :
    Equivalent P Q := fun ψ => ⟨h ψ, h' ψ⟩

theorem cup {P P' Q Q' : Predicate n} (h : Equivalent P Q) (h' : Equivalent P' Q') :
    Equivalent (.cup P P') (.cup Q Q') := fun ψ => or_congr (h ψ) (h' ψ)

theorem cup_comm (P Q : Predicate n) : Equivalent (.cup P Q) (.cup Q P) :=
  fun _ => or_comm

theorem cup_assoc (P Q R : Predicate n) :
    Equivalent (.cup (.cup P Q) R) (.cup P (.cup Q R)) := fun _ => or_assoc

theorem cap_perm {As Bs : List (Operator n)} (h : As.Perm Bs) :
    Equivalent (.cap As) (.cap Bs) := by
  intro ψ
  simp only [Holds, SatisfiesAll, h.mem_iff]

theorem sep_cap (s : SepSpec n) : Equivalent (.sep s) (.cap s.operators) :=
  fun _ => Iff.rfl

end Equivalent

/-- Hoare validity for the full predicate language and actual SQIR unitary circuits. -/
def Triple (c : SQIR.Circuit n) (P Q : Predicate n) : Prop :=
  ∀ ψ, P.Holds ψ → Q.Holds (c.matrix.val.mulVec ψ)

@[simp] theorem triple_atom (c : SQIR.Circuit n) (A B : Operator n) :
    Triple c (.atom A) (.atom B) ↔ HeisenbergLogic.Triple c A B := Iff.rfl

@[simp] theorem triple_cap (c : SQIR.Circuit n) (As Bs : List (Operator n)) :
    Triple c (.cap As) (.cap Bs) ↔ TripleAll c As Bs := Iff.rfl

namespace Triple

theorem skip (P : Predicate n) : Triple [] P P := by
  intro ψ hψ
  change P.Holds ((1 : Operator n).mulVec ψ)
  simpa only [Matrix.one_mulVec] using hψ

theorem seq {c d : SQIR.Circuit n} {P Q R : Predicate n}
    (hc : Triple c P Q) (hd : Triple d Q R) : Triple (c ++ d) P R := by
  intro ψ hψ
  rw [SQIR.Circuit.matrix_append]
  change R.Holds ((d.matrix.val * c.matrix.val).mulVec ψ)
  simpa only [Matrix.mulVec_mulVec] using hd _ (hc ψ hψ)

theorem consequence {c : SQIR.Circuit n} {P P' Q Q' : Predicate n}
    (h : Triple c P Q) (hpre : Entails P' P) (hpost : Entails Q Q') : Triple c P' Q' :=
  fun ψ hψ => hpost _ (h ψ (hpre ψ hψ))

theorem cup {c : SQIR.Circuit n} {P P' Q Q' : Predicate n}
    (h : Triple c P Q) (h' : Triple c P' Q') :
    Triple c (.cup P P') (.cup Q Q') := fun ψ => Or.imp (h ψ) (h' ψ)

/-- Prove each target constraint from the same complete input predicate. -/
theorem cap {c : SQIR.Circuit n} {P : Predicate n} {As : List (Operator n)}
    (h : ∀ A ∈ As, Triple c P (.atom A)) : Triple c P (.cap As) :=
  fun ψ hψ A hA => h A hA ψ hψ

theorem of_intertwines {c : SQIR.Circuit n} {A B : Operator n}
    (h : Intertwines c A B) : Triple c (.atom A) (.atom B) := h.sound

theorem pre_equiv {c : SQIR.Circuit n} {P P' Q : Predicate n}
    (h : Equivalent P P') : Triple c P Q ↔ Triple c P' Q := by
  constructor
  · intro ht
    exact ht.consequence h.symm.entails (Entails.refl Q)
  · intro ht
    exact ht.consequence h.entails (Entails.refl Q)

theorem post_equiv {c : SQIR.Circuit n} {P Q Q' : Predicate n}
    (h : Equivalent Q Q') : Triple c P Q ↔ Triple c P Q' := by
  constructor
  · intro ht
    exact ht.consequence (Entails.refl P) h.entails
  · intro ht
    exact ht.consequence (Entails.refl P) h.symm.entails

end Triple
end Predicate
end HeisenbergLogic
