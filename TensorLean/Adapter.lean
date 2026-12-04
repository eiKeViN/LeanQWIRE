/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Rewriting

/-!
# Reflective adapters for independent diagram clients

An adapter supplies its client's chosen relation and reflects supported tensor equality
into that relation. Preservation of composition alone does not provide this reflection.
The converse is deliberately absent: a client may use a coarser, for example projective,
relation. Consequently client-level rules are transported by client congruence, while the
original surrounding context is certified separately by exact tensor semantics.

Quotation and denotation use the same semantic certificate in opposite directions. They
are explicit data/proofs rather than global instances; different selected domains,
interpretations and client relations may coexist. Generator labels need no decidable
equality, so symbolic real or complex parameters can remain opaque.
-/

@[expose] public section

namespace TensorLean

universe u v w

/-- A diagram client's operations, observational relation and semantic reflection.
The client relation need not imply exact tensor equality. -/
structure DiagramAdapter {A : Type u} {R : Type v} [Semiring R]
    (d : Domain A) (D : ℕ → ℕ → Type w) where
  setoid (n m : ℕ) : Setoid (D n m)
  compose {n m k : ℕ} : D n m → D m k → D n k
  stack {n m p q : ℕ} : D n m → D p q → D (n + p) (m + q)
  compose_congr {n m k : ℕ} {x x' : D n m} {y y' : D m k} :
    (setoid n m).r x x' → (setoid m k).r y y' →
      (setoid n k).r (compose x y) (compose x' y')
  stack_congr {n m p q : ℕ} {x x' : D n m} {y y' : D p q} :
    (setoid n m).r x x' → (setoid p q).r y y' →
      (setoid (n + p) (m + q)).r (stack x y) (stack x' y')
  interpret {n m : ℕ} : D n m → Tensor A R n m
  reflect {n m : ℕ} {x y : D n m} :
    Tensor.EqOn d (interpret x) (interpret y) → (setoid n m).r x y
  interpret_compose {n m k : ℕ} (x : D n m) (y : D m k) :
    Tensor.EqOn d (interpret (compose x y))
      (Tensor.compose d (interpret x) (interpret y))
  interpret_stack {n m p q : ℕ} (x : D n m) (y : D p q) :
    Tensor.EqOn d (interpret (stack x y)) (Tensor.stack (interpret x) (interpret y))

namespace DiagramAdapter

variable {A : Type u} {R : Type v} {D : ℕ → ℕ → Type w}
  [Semiring R] {d : Domain A}

/-- The relation selected by this adapter, without installing a global setoid. -/
def Rel (M : DiagramAdapter (R := R) d D) {n m : ℕ} (x y : D n m) : Prop :=
  (M.setoid n m).r x y

theorem Rel.refl (M : DiagramAdapter (R := R) d D) {n m : ℕ} (x : D n m) : M.Rel x x :=
  (M.setoid n m).refl x

theorem Rel.symm {M : DiagramAdapter (R := R) d D} {n m : ℕ} {x y : D n m}
    (h : M.Rel x y) : M.Rel y x := (M.setoid n m).symm h

theorem Rel.trans {M : DiagramAdapter (R := R) d D} {n m : ℕ} {x y z : D n m}
    (hxy : M.Rel x y) (hyz : M.Rel y z) : M.Rel x z :=
  (M.setoid n m).trans hxy hyz

section Quote

variable {G : Type*} [DecidableEq A]

/-- A quotation certificate for a particular client term and APROP syntax. -/
structure Quote (M : DiagramAdapter (R := R) d D) (I : G → List A → List A → R)
    {n m : ℕ} (client : D n m) (term : AProp G n m) : Prop where
  correct : Tensor.EqOn d (M.interpret client) (AProp.eval d I term)

/-- The same certificate read from APROP syntax toward a client denotation. -/
abbrev Denote (M : DiagramAdapter (R := R) d D) (I : G → List A → List A → R)
    {n m : ℕ} (term : AProp G n m) (client : D n m) : Prop := M.Quote I client term

/-- Quotations compose using the adapter's proved semantic preservation. -/
theorem Quote.compose {M : DiagramAdapter (R := R) d D} {I : G → List A → List A → R}
    {n m k : ℕ} {x : D n m} {y : D m k} {t : AProp G n m} {s : AProp G m k}
    (hx : M.Quote I x t) (hy : M.Quote I y s) :
    M.Quote I (M.compose x y) (.compose t s) :=
  ⟨(M.interpret_compose x y).trans (Tensor.compose_congr hx.correct hy.correct)⟩

/-- Parallel quotations retain the two ordered boundary blocks. -/
theorem Quote.stack {M : DiagramAdapter (R := R) d D} {I : G → List A → List A → R}
    {n m p q : ℕ} {x : D n m} {y : D p q} {t : AProp G n m} {s : AProp G p q}
    (hx : M.Quote I x t) (hy : M.Quote I y s) :
    M.Quote I (M.stack x y) (.stack t s) :=
  ⟨(M.interpret_stack x y).trans (Tensor.stack_congr hx.correct hy.correct)⟩

/-- Semantic APROP reasoning closes client goals only through the supplied reflection. -/
theorem equiv_of_quotes {M : DiagramAdapter (R := R) d D} {I : G → List A → List A → R}
    {n m : ℕ} {x y : D n m} {t s : AProp G n m}
    (hx : M.Quote I x t) (hy : M.Quote I y s) (h : AProp.SemanticEq d I t s) :
    M.Rel x y := M.reflect (hx.correct.trans (Tensor.EqOn.trans h hy.correct.symm))

/-- Convert a quoted client to a separately certified denotation. -/
theorem convert {M : DiagramAdapter (R := R) d D} {I : G → List A → List A → R}
    {n m : ℕ} {x y : D n m} {t s : AProp G n m}
    (hx : M.Quote I x t) (hy : M.Denote I s y) (h : AProp.SemanticEq d I t s) :
    M.Rel x y := equiv_of_quotes hx hy h

/-- Client implementations of the APROP primitives, each with a semantic certificate.
Composition and stacking remain the operations of the chosen adapter. -/
structure DenotationData (M : DiagramAdapter (R := R) d D) (I : G → List A → List A → R) where
  identity (n : ℕ) : D n n
  swap (n m : ℕ) : D (n + m) (m + n)
  cup (n : ℕ) : D 0 (n + n)
  cap (n : ℕ) : D (n + n) 0
  permutation {n m : ℕ} (ports : Fin n ≃ Fin m) : D n m
  generator (g : G) (n m : ℕ) : D n m
  identity_correct (n : ℕ) : M.Quote I (identity n) (.identity n)
  swap_correct (n m : ℕ) : M.Quote I (swap n m) (.swap n m)
  cup_correct (n : ℕ) : M.Quote I (cup n) (.cup n)
  cap_correct (n : ℕ) : M.Quote I (cap n) (.cap n)
  permutation_correct {n m : ℕ} (ports : Fin n ≃ Fin m) :
    M.Quote I (permutation ports) (.permutation ports)
  generator_correct (g : G) (n m : ℕ) : M.Quote I (generator g n m) (.generator g n m)

/-- Interpret APROP syntax into an independent client, retaining all primitive choices. -/
def DenotationData.denote {M : DiagramAdapter (R := R) d D} {I : G → List A → List A → R}
    (P : DenotationData M I) : {n m : ℕ} → AProp G n m → D n m
  | _, _, .identity n => P.identity n
  | _, _, .swap n m => P.swap n m
  | _, _, .cup n => P.cup n
  | _, _, .cap n => P.cap n
  | _, _, .compose t s => M.compose (P.denote t) (P.denote s)
  | _, _, .stack t s => M.stack (P.denote t) (P.denote s)
  | _, _, .generator g n m => P.generator g n m
  | _, _, .permutation ports => P.permutation ports

/-- Every recursive denotation has a proved, supported tensor interpretation. -/
theorem DenotationData.denote_correct {M : DiagramAdapter (R := R) d D}
    {I : G → List A → List A → R} (P : DenotationData M I)
    {n m : ℕ} (t : AProp G n m) : M.Denote I t (P.denote t) := by
  induction t with
  | identity n => exact P.identity_correct n
  | swap n m => exact P.swap_correct n m
  | cup n => exact P.cup_correct n
  | cap n => exact P.cap_correct n
  | compose t s ht hs => exact ht.compose hs
  | stack t s ht hs => exact ht.stack hs
  | generator g n m => exact P.generator_correct g n m
  | permutation ports => exact P.permutation_correct ports

/-- The denoted source sandwich with a caller's actual client term in the hole. -/
def DenotationData.plug {M : DiagramAdapter (R := R) d D} {I : G → List A → List A → R}
    (P : DenotationData M I) {n m i j : ℕ}
    (context : AProp.SandwichContext G n m i j) (hole : D i j) : D n m :=
  M.compose (M.compose (P.denote context.before) (M.stack (P.identity context.bypass) hole))
    (P.denote context.after)

/-- Inserting a quoted hole gives a quotation of the entire source sandwich. -/
theorem DenotationData.plug_quote {M : DiagramAdapter (R := R) d D}
    {I : G → List A → List A → R} (P : DenotationData M I) {n m i j : ℕ}
    (context : AProp.SandwichContext G n m i j) {hole : D i j} {term : AProp G i j}
    (h : M.Quote I hole term) : M.Quote I (P.plug context hole) (context.plug term) :=
  ((P.denote_correct context.before).compose ((P.identity_correct context.bypass).stack h)).compose
    (P.denote_correct context.after)

/-- Client rules propagate through the denoted context using the client's own relation.
This does not require the client rule to imply exact tensor equality. -/
theorem DenotationData.plug_congr {M : DiagramAdapter (R := R) d D}
    {I : G → List A → List A → R} (P : DenotationData M I) {n m i j : ℕ}
    (context : AProp.SandwichContext G n m i j) {lhs rhs : D i j}
    (rule : M.Rel lhs rhs) : M.Rel (P.plug context lhs) (P.plug context rhs) :=
  M.compose_congr (M.compose_congr (Rel.refl M _)
    (M.stack_congr (Rel.refl M _) rule)) (Rel.refl M _)

/-- A separately certified original context and a client-level rule justify replacement.
The context certificate concerns the original left-hand side, so it cannot assume the
advertised replacement conclusion. Graph-based tactics discharge it by their checked bridge. -/
theorem DenotationData.rewrite_sandwich {M : DiagramAdapter (R := R) d D}
    {I : G → List A → List A → R} (P : DenotationData M I) {n m i j : ℕ}
    (context : AProp.SandwichContext G n m i j)
    {target : D n m} {lhs rhs : D i j}
    {targetTerm : AProp G n m} {lhsTerm : AProp G i j}
    (htarget : M.Quote I target targetTerm) (hlhs : M.Quote I lhs lhsTerm)
    (original : AProp.SemanticEq d I targetTerm (context.plug lhsTerm))
    (rule : M.Rel lhs rhs) : M.Rel target (P.plug context rhs) :=
  (equiv_of_quotes htarget (P.plug_quote context hlhs) original).trans
    (P.plug_congr context rule)

end Quote
end DiagramAdapter
end TensorLean
