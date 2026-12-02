/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal.Rewrite

/-!
# Typed raw monoidal expressions and layers

The object indices retain every actual boundary. Atoms keep their original raw
arrows, including structural arrows and transports. A `Layer` cannot contain
composition; `Layers` is a dependent sequence of such layers. No law is needed
to construct or interpret this syntax.
-/

@[expose] public section

universe u v

namespace ViCAR.Diagram

variable {Obj : Type u} {D : CategoryData.{u, v} Obj} (M : MonoidalData D)

/-- A typed expression retaining actual raw atoms and the chosen tensor. -/
inductive Expr : Obj → Obj → Type (max u v) where
  | atom {A B : Obj} (f : D.Hom A B) : Expr A B
  | id (A : Obj) : Expr A A
  | comp {A B C : Obj} (f : Expr A B) (g : Expr B C) : Expr A C
  | tensor {A B C E : Obj} (f : Expr A B) (g : Expr C E) :
      Expr (M.tensorObj A C) (M.tensorObj B E)

/-- A single parallel layer, with no sequential-composition constructor. -/
inductive Layer : Obj → Obj → Type (max u v) where
  | atom {A B : Obj} (f : D.Hom A B) : Layer A B
  | id (A : Obj) : Layer A A
  | tensor {A B C E : Obj} (f : Layer A B) (g : Layer C E) :
      Layer (M.tensorObj A C) (M.tensorObj B E)

/-- A dependent sequence: every adjacent layer has the same intermediate object. -/
inductive Layers : Obj → Obj → Type (max u v) where
  | nil (A : Obj) : Layers A A
  | cons {A B C : Obj} (head : Layer M A B) (tail : Layers B C) : Layers A C

variable {M}

/-- Interpret typed syntax in the original raw arrows. -/
private def Expr.evalImpl : {A B : Obj} → Expr M A B → D.Hom A B
  | _, _, .atom f => f
  | _, _, .id A => D.id A
  | _, _, .comp f g => D.comp f.evalImpl g.evalImpl
  | _, _, .tensor f g => M.tensorHom f.evalImpl g.evalImpl

@[inherit_doc Expr.evalImpl, implemented_by Expr.evalImpl]
def Expr.eval {A B : Obj} (e : Expr M A B) : D.Hom A B :=
  Expr.rec (motive := fun A B _ => D.Hom A B)
    (fun f => f) (fun A => D.id A)
    (fun _ _ f g => D.comp f g) (fun _ _ f g => M.tensorHom f g) e

/-- Interpret a composition-free parallel layer. -/
private def Layer.evalImpl : {A B : Obj} → Layer M A B → D.Hom A B
  | _, _, .atom f => f
  | _, _, .id A => D.id A
  | _, _, .tensor f g => M.tensorHom f.evalImpl g.evalImpl

@[inherit_doc Layer.evalImpl, implemented_by Layer.evalImpl]
def Layer.eval {A B : Obj} (l : Layer M A B) : D.Hom A B :=
  Layer.rec (motive := fun A B _ => D.Hom A B)
    (fun f => f) (fun A => D.id A) (fun _ _ f g => M.tensorHom f g) l

/-- Interpret the empty sequence as identity and read nonempty layers left first. -/
private def Layers.evalImpl : {A B : Obj} → Layers M A B → D.Hom A B
  | _, _, .nil A => D.id A
  | _, _, .cons f g => D.comp f.eval g.evalImpl

@[inherit_doc Layers.evalImpl, implemented_by Layers.evalImpl]
def Layers.eval {A B : Obj} (s : Layers M A B) : D.Hom A B :=
  Layers.rec (motive := fun A B _ => D.Hom A B)
    (fun A => D.id A) (fun l _ tail => D.comp l.eval tail) s

/-- View a layer as ordinary typed syntax. -/
private def Layer.toExprImpl : {A B : Obj} → Layer M A B → Expr M A B
  | _, _, .atom f => .atom f
  | _, _, .id A => .id A
  | _, _, .tensor f g => .tensor f.toExprImpl g.toExprImpl

@[inherit_doc Layer.toExprImpl, implemented_by Layer.toExprImpl]
def Layer.toExpr {A B : Obj} (l : Layer M A B) : Expr M A B :=
  Layer.rec (motive := fun A B _ => Expr M A B)
    (fun f => .atom f) (fun A => .id A) (fun _ _ f g => .tensor f g) l

/-- View a layer sequence as right-associated syntax, omitting a terminal identity. -/
private def Layers.toExprImpl : {A B : Obj} → Layers M A B → Expr M A B
  | _, _, .nil A => .id A
  | _, _, .cons f (.nil _) => f.toExpr
  | _, _, .cons f (.cons g h) => .comp f.toExpr (Layers.toExprImpl (.cons g h))

@[inherit_doc Layers.toExprImpl, implemented_by Layers.toExprImpl]
def Layers.toExpr {A B : Obj} (s : Layers M A B) : Expr M A B :=
  Layers.rec (motive := fun A B _ => Expr M A B) (fun A => .id A)
    (fun l s tail => match s with
      | .nil _ => l.toExpr
      | .cons _ _ => .comp l.toExpr tail) s

/-- Generator count treats unknown or structural arrows as actual atoms. -/
private def Layer.atomCountImpl : {A B : Obj} → Layer M A B → Nat
  | _, _, .atom _ => 1
  | _, _, .id _ => 0
  | _, _, .tensor f g => f.atomCountImpl + g.atomCountImpl

@[inherit_doc Layer.atomCountImpl, implemented_by Layer.atomCountImpl]
def Layer.atomCount {A B : Obj} (l : Layer M A B) : Nat :=
  Layer.rec (motive := fun _ _ _ => Nat)
    (fun _ => 1) (fun _ => 0) (fun _ _ f g => f + g) l

/-- Number of parallel layers, including syntactically empty identity layers. -/
private def Layers.lengthImpl : {A B : Obj} → Layers M A B → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ s => s.lengthImpl + 1

@[inherit_doc Layers.lengthImpl, implemented_by Layers.lengthImpl]
def Layers.length {A B : Obj} (s : Layers M A B) : Nat :=
  Layers.rec (motive := fun _ _ _ => Nat) (fun _ => 0) (fun _ _ tail => tail + 1) s

/-- Every layer in a strong foliation contains at most one generator. -/
def Layers.IsStrong : {A B : Obj} → Layers M A B → Prop
  | _, _, .nil _ => True
  | _, _, .cons l s => l.atomCount ≤ 1 ∧ s.IsStrong

/-- A decidable syntactic identity test; it does not inspect atom semantics. -/
private def Layer.isIdentityImpl : {A B : Obj} → Layer M A B → Bool
  | _, _, .atom _ => false
  | _, _, .id _ => true
  | _, _, .tensor f g => f.isIdentityImpl && g.isIdentityImpl

@[inherit_doc Layer.isIdentityImpl, implemented_by Layer.isIdentityImpl]
def Layer.isIdentity {A B : Obj} (l : Layer M A B) : Bool :=
  Layer.rec (motive := fun _ _ _ => Bool)
    (fun _ => false) (fun _ => true) (fun _ _ f g => f && g) l

/-- Identity trimming removes whole empty layers, retaining necessary tensor spectators. -/
def Layers.IsTrimmed : {A B : Obj} → Layers M A B → Prop
  | _, _, .nil _ => True
  | _, _, .cons l s => l.isIdentity = false ∧ s.IsTrimmed

@[simp] theorem Layer.eval_toExpr {A B : Obj} (l : Layer M A B) :
    l.toExpr.eval = l.eval := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg =>
    change M.tensorHom f.toExpr.eval g.toExpr.eval = M.tensorHom f.eval g.eval
    exact congrArg₂ (fun x y => M.tensorHom x y) hf hg

/-- Count retained generators in the full expression grammar. -/
def Expr.atomCount : {A B : Obj} → Expr M A B → Nat
  | _, _, .atom _ => 1
  | _, _, .id _ => 0
  | _, _, .comp f g => f.atomCount + g.atomCount
  | _, _, .tensor f g => f.atomCount + g.atomCount

/-- A syntactic parallel layer contains no sequential composition. -/
def Expr.IsLayer : {A B : Obj} → Expr M A B → Prop
  | _, _, .atom _ => True
  | _, _, .id _ => True
  | _, _, .comp _ _ => False
  | _, _, .tensor f g => f.IsLayer ∧ g.IsLayer

/-- A weak expression is a right-associated sequence of composition-free layers. -/
def Expr.IsWeak : {A B : Obj} → Expr M A B → Prop
  | _, _, .comp f g => f.IsLayer ∧ g.IsWeak
  | _, _, e => e.IsLayer

/-- A strong expression has at most one generator in each parallel layer. -/
def Expr.IsStrong : {A B : Obj} → Expr M A B → Prop
  | _, _, .comp f g => f.IsLayer ∧ f.atomCount ≤ 1 ∧ g.IsStrong
  | _, _, e => e.IsLayer ∧ e.atomCount ≤ 1

/-- Translation of a layer proves the absence of hidden compositions. -/
theorem Layer.toExpr_isLayer {A B : Obj} (l : Layer M A B) : l.toExpr.IsLayer := by
  induction l with
  | atom f => trivial
  | id A => trivial
  | tensor f g hf hg => exact ⟨hf, hg⟩

@[simp] theorem Layer.atomCount_toExpr {A B : Obj} (l : Layer M A B) :
    l.toExpr.atomCount = l.atomCount := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg => exact congrArg₂ Nat.add hf hg

/-- A translated parallel layer is also a single weak layer. -/
theorem Layer.toExpr_isWeak {A B : Obj} (l : Layer M A B) : l.toExpr.IsWeak := by
  cases l with
  | atom f => trivial
  | id A => trivial
  | tensor f g => exact ⟨f.toExpr_isLayer, g.toExpr_isLayer⟩

/-- A layer's generator bound applies to the actual translated expression. -/
theorem Layer.toExpr_isStrong {A B : Obj} (l : Layer M A B) (hl : l.atomCount ≤ 1) :
    l.toExpr.IsStrong := by
  cases l with
  | atom f => exact ⟨trivial, hl⟩
  | id A => exact ⟨trivial, hl⟩
  | tensor f g =>
    exact ⟨⟨f.toExpr_isLayer, g.toExpr_isLayer⟩,
      by change f.toExpr.atomCount + g.toExpr.atomCount ≤ 1
         rw [Layer.atomCount_toExpr, Layer.atomCount_toExpr]
         exact hl⟩

/-- Every translated dependent layer sequence has the actual weak output shape. -/
theorem Layers.toExpr_isWeak {A B : Obj} (s : Layers M A B) : s.toExpr.IsWeak := by
  induction s with
  | nil A => trivial
  | cons l s ih =>
    cases s with
    | nil A => exact l.toExpr_isWeak
    | cons f rest => exact ⟨l.toExpr_isLayer, ih⟩

/-- Translation preserves a strong sequence's per-layer generator bound. -/
theorem Layers.toExpr_isStrong {A B : Obj} (s : Layers M A B) (hs : s.IsStrong) :
    s.toExpr.IsStrong := by
  induction s with
  | nil A => exact ⟨trivial, Nat.zero_le 1⟩
  | cons l s ih =>
    cases s with
    | nil A =>
      exact l.toExpr_isStrong hs.1
    | cons f rest =>
      exact ⟨l.toExpr_isLayer, by simpa only [Layer.atomCount_toExpr] using hs.1, ih hs.2⟩

/- Kernel definitions use primitive recursors to avoid course-of-values tables.
The compiler uses ordinary structural recursion; these equalities certify that path. -/
private theorem Expr.eval_eq_impl {A B : Obj} (e : Expr M A B) : e.eval = e.evalImpl := by
  induction e with
  | atom f => rfl
  | id A => rfl
  | comp f g hf hg =>
    change D.comp f.eval g.eval = D.comp f.evalImpl g.evalImpl
    rw [hf, hg]
  | tensor f g hf hg =>
    change M.tensorHom f.eval g.eval = M.tensorHom f.evalImpl g.evalImpl
    rw [hf, hg]

private theorem Layer.eval_eq_impl {A B : Obj} (l : Layer M A B) : l.eval = l.evalImpl := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg =>
    change M.tensorHom f.eval g.eval = M.tensorHom f.evalImpl g.evalImpl
    rw [hf, hg]

private theorem Layers.eval_eq_impl {A B : Obj} (s : Layers M A B) : s.eval = s.evalImpl := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change D.comp l.eval s.eval = D.comp l.eval s.evalImpl
    rw [ih]

private theorem Layer.toExpr_eq_impl {A B : Obj} (l : Layer M A B) :
    l.toExpr = l.toExprImpl := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg =>
    change Expr.tensor f.toExpr g.toExpr = Expr.tensor f.toExprImpl g.toExprImpl
    rw [hf, hg]

private theorem Layers.toExpr_eq_impl {A B : Obj} (s : Layers M A B) :
    s.toExpr = s.toExprImpl := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    cases s with
    | nil A => rfl
    | cons f rest =>
      change Expr.comp l.toExpr (Layers.cons f rest).toExpr =
        Expr.comp l.toExpr (Layers.cons f rest).toExprImpl
      rw [ih]

private theorem Layer.atomCount_eq_impl {A B : Obj} (l : Layer M A B) :
    l.atomCount = l.atomCountImpl := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg =>
    change f.atomCount + g.atomCount = f.atomCountImpl + g.atomCountImpl
    rw [hf, hg]

private theorem Layers.length_eq_impl {A B : Obj} (s : Layers M A B) :
    s.length = s.lengthImpl := by
  induction s with
  | nil A => rfl
  | cons l s ih => exact congrArg (· + 1) ih

private theorem Layer.isIdentity_eq_impl {A B : Obj} (l : Layer M A B) :
    l.isIdentity = l.isIdentityImpl := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg =>
    change (f.isIdentity && g.isIdentity) = (f.isIdentityImpl && g.isIdentityImpl)
    rw [hf, hg]

variable [CategoryLaws D]

/-- Omitting a terminal identity changes no raw semantics. -/
theorem Layers.eval_toExpr {A B : Obj} (s : Layers M A B) :
    D.Rel s.toExpr.eval s.eval := by
  induction s with
  | nil A => exact D.rel_refl _
  | @cons A B C l s ih =>
    cases s with
    | nil B =>
      change D.Rel l.toExpr.eval (D.comp l.eval (D.id B))
      rw [Layer.eval_toExpr]
      exact D.rel_symm (CategoryLaws.comp_id l.eval)
    | cons f rest =>
      change D.Rel (D.comp l.toExpr.eval (Layers.cons f rest).toExpr.eval)
        (D.comp l.eval (Layers.cons f rest).eval)
      rw [Layer.eval_toExpr]
      exact D.rel_comp_left l.eval ih

end ViCAR.Diagram
