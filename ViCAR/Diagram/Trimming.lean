/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Diagram.Foliation

/-!
# Removing syntactically empty layers

Identity recognition inspects only `Layer.id` and tensor trees built entirely
from identities. An atom is retained even when its raw arrow is semantically an
identity. Structural arrows and object transports are therefore never erased.
-/

@[expose] public section

universe u v

namespace ViCAR.Diagram

variable {Obj : Type u} {D : CategoryData.{u, v} Obj} {M : MonoidalData D}

/-- A reduced layer is an identity or has a certified nonempty generator shape. -/
inductive ReducedLayer : Obj → Obj → Type (max u v) where
  | identity (A : Obj) : ReducedLayer A A
  | active {A B : Obj} (layer : Layer M A B) (nonempty : layer.isIdentity = false) :
      ReducedLayer A B

/-- Forget the certificate without changing any active layer. -/
def ReducedLayer.toLayer : {A B : Obj} → ReducedLayer (M := M) A B → Layer M A B
  | _, _, .identity A => .id A
  | _, _, .active l _ => l

/-- Tensor two reduced layers, collapsing only a pair of identities. -/
def ReducedLayer.tensor : {A B C E : Obj} → ReducedLayer (M := M) A B →
    ReducedLayer (M := M) C E → ReducedLayer (M := M) (M.tensorObj A C) (M.tensorObj B E)
  | _, _, _, _, .identity A, .identity C => .identity (M.tensorObj A C)
  | _, _, _, _, .identity A, .active g hg =>
      .active (.tensor (.id A) g) (by change (true && g.isIdentity) = false; exact hg)
  | _, _, _, _, .active f hf, .identity C =>
      .active (.tensor f (.id C)) (by change (f.isIdentity && true) = false; rw [hf]; rfl)
  | _, _, _, _, .active f hf, .active g _ =>
      .active (.tensor f g) (by change (f.isIdentity && g.isIdentity) = false; rw [hf]; rfl)

/-- Recognize syntactically empty tensors, retaining all original atoms. -/
private def Layer.reduceImpl : {A B : Obj} → Layer M A B → ReducedLayer (M := M) A B
  | _, _, .atom f => .active (.atom f) rfl
  | _, _, .id A => .identity A
  | _, _, .tensor f g => f.reduceImpl.tensor g.reduceImpl

@[inherit_doc Layer.reduceImpl, implemented_by Layer.reduceImpl]
def Layer.reduce {A B : Obj} (l : Layer M A B) : ReducedLayer (M := M) A B :=
  Layer.rec (motive := fun A B _ => ReducedLayer (M := M) A B)
    (fun f => .active (.atom f) rfl) (fun A => .identity A)
    (fun _ _ f g => f.tensor g) l

/-- Reduce identity-only tensors inside a layer without dropping spectator ports. -/
def Layer.trim {A B : Obj} (l : Layer M A B) : Layer M A B := l.reduce.toLayer

/-- Prepend a reduced layer, omitting its identity case. -/
def ReducedLayer.prepend : {A B C : Obj} → ReducedLayer (M := M) A B →
    Layers M B C → Layers M A C
  | _, _, _, .identity _, s => s
  | _, _, _, .active l _, s => .cons l s

/-- Remove whole identity layers from a sequence, preserving all active boundaries. -/
private def Layers.trimImpl : {A B : Obj} → Layers M A B → Layers M A B
  | _, _, .nil A => .nil A
  | _, _, .cons l s => l.reduce.prepend s.trimImpl

@[inherit_doc Layers.trimImpl, implemented_by Layers.trimImpl]
def Layers.trim {A B : Obj} (s : Layers M A B) : Layers M A B :=
  Layers.rec (motive := fun A B _ => Layers M A B)
    (fun A => .nil A) (fun l _ tail => l.reduce.prepend tail) s

/-- Foliation followed by syntactic identity trimming. -/
def Expr.trimForm {A B : Obj} (e : Expr M A B) : Expr M A B := e.weak.trim.toExpr

section Laws

variable [CategoryLaws D] [MonoidalLaws M]

/-- Reduced tensor construction is justified only by the tensor identity law. -/
theorem ReducedLayer.eval_tensor {A B C E : Obj}
    (f : ReducedLayer (M := M) A B) (g : ReducedLayer (M := M) C E) :
    D.Rel (f.tensor g).toLayer.eval (M.tensorHom f.toLayer.eval g.toLayer.eval) := by
  cases f <;> cases g
  · exact D.rel_symm (MonoidalLaws.tensor_id _ _)
  all_goals exact D.rel_refl _

/-- Every recognized identity reduction preserves the raw semantic relation. -/
theorem Layer.eval_trim {A B : Obj} (l : Layer M A B) : D.Rel l.trim.eval l.eval := by
  induction l with
  | atom f => exact D.rel_refl _
  | id A => exact D.rel_refl _
  | tensor f g hf hg =>
    exact D.rel_trans (ReducedLayer.eval_tensor _ _) (MonoidalLaws.tensor_congr hf hg)

/-- Deleting syntactically empty layers preserves arbitrary typed sequences. -/
theorem Layers.eval_trim {A B : Obj} (s : Layers M A B) : D.Rel s.trim.eval s.eval := by
  induction s with
  | nil A => exact D.rel_refl _
  | cons l s ih =>
    have hl := l.eval_trim
    unfold Layer.trim at hl
    cases h : l.reduce with
    | identity =>
      simp only [Layers.trim, h, ReducedLayer.prepend, Layers.eval]
      simp only [h, ReducedLayer.toLayer] at hl
      apply D.rel_trans ih
      exact D.rel_trans (D.rel_symm (CategoryLaws.id_comp s.eval))
        (CategoryLaws.comp_congr hl (D.rel_refl s.eval))
    | active f hf =>
      simp only [Layers.trim, h, ReducedLayer.prepend, Layers.eval]
      simp only [h, ReducedLayer.toLayer] at hl
      exact CategoryLaws.comp_congr hl ih

/-- The actual trimmed output returns to the original raw interpretation. -/
theorem Expr.eval_trimForm {A B : Obj} (e : Expr M A B) :
    D.Rel e.trimForm.eval e.eval :=
  D.rel_trans (Layers.eval_toExpr e.weak.trim)
    (D.rel_trans (Layers.eval_trim e.weak) e.eval_weak)

end Laws

/-- Identity trimming produces a sequence without an empty parallel layer. -/
theorem Layers.trim_isTrimmed {A B : Obj} (s : Layers M A B) : s.trim.IsTrimmed := by
  induction s with
  | nil A => trivial
  | cons l s ih =>
    cases h : l.reduce with
    | identity => simpa only [Layers.trim, h, ReducedLayer.prepend] using ih
    | active f hf =>
      simpa only [Layers.trim, h, ReducedLayer.prepend, IsTrimmed] using And.intro hf ih

/-- The actual trimmed output remains a sequence of composition-free layers. -/
theorem Expr.trimForm_isWeak {A B : Obj} (e : Expr M A B) : e.trimForm.IsWeak :=
  Layers.toExpr_isWeak e.weak.trim

/- Compiled normalization has exactly the primitive-recursive kernel behavior. -/
private theorem Layer.reduce_eq_impl {A B : Obj} (l : Layer M A B) :
    l.reduce = l.reduceImpl := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | tensor f g hf hg =>
    change f.reduce.tensor g.reduce = f.reduceImpl.tensor g.reduceImpl
    rw [hf, hg]

private theorem Layers.trim_eq_impl {A B : Obj} (s : Layers M A B) :
    s.trim = s.trimImpl := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change l.reduce.prepend s.trim = l.reduce.prepend s.trimImpl
    rw [ih]

end ViCAR.Diagram
