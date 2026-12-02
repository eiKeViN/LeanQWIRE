/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Diagram.Basic

/-!
# Weak and strong foliation with syntactic identity trimming

Weak foliation zips parallel layer sequences, padding the shorter side with
identities. Strong foliation serializes each parallel layer from left to right,
retaining identities on spectator objects. All correctness statements use the
original raw semantic relation.
-/

@[expose] public section

universe u v

namespace ViCAR.Diagram

variable {Obj : Type u} {D : CategoryData.{u, v} Obj} {M : MonoidalData D}

namespace Layers

/-- Concatenate dependent layer sequences without adding an empty layer. -/
private def appendImpl : {A B C : Obj} → Layers M A B → Layers M B C → Layers M A C
  | _, _, _, .nil _, t => t
  | _, _, _, .cons l s, t => .cons l (s.appendImpl t)

@[inherit_doc appendImpl, implemented_by appendImpl]
def append {A B C : Obj} (s : Layers M A B) (t : Layers M B C) : Layers M A C :=
  Layers.rec (motive := fun A B _ => {C : Obj} → Layers M B C → Layers M A C)
    (fun _ {_} t => t) (fun {_ _ _} l _ appendTail {_} t => .cons l (appendTail t)) s t

/-- Carry a fixed object on the left through every layer. -/
private def whiskerLeftImpl (X : Obj) : {A B : Obj} → Layers M A B →
    Layers M (M.tensorObj X A) (M.tensorObj X B)
  | _, _, .nil A => .nil (M.tensorObj X A)
  | _, _, .cons l s => .cons (.tensor (.id X) l) (whiskerLeftImpl X s)

@[inherit_doc whiskerLeftImpl, implemented_by whiskerLeftImpl]
def whiskerLeft (X : Obj) {A B : Obj} (s : Layers M A B) :
    Layers M (M.tensorObj X A) (M.tensorObj X B) :=
  Layers.rec (motive := fun A B _ => Layers M (M.tensorObj X A) (M.tensorObj X B))
    (fun A => .nil (M.tensorObj X A))
    (fun l _ tail => .cons (.tensor (.id X) l) tail) s

/-- Carry a fixed object on the right through every layer. -/
private def whiskerRightImpl : {A B : Obj} → Layers M A B → (X : Obj) →
    Layers M (M.tensorObj A X) (M.tensorObj B X)
  | _, _, .nil A, X => .nil (M.tensorObj A X)
  | _, _, .cons l s, X => .cons (.tensor l (.id X)) (whiskerRightImpl s X)

@[inherit_doc whiskerRightImpl, implemented_by whiskerRightImpl]
def whiskerRight {A B : Obj} (s : Layers M A B) (X : Obj) :
    Layers M (M.tensorObj A X) (M.tensorObj B X) :=
  Layers.rec (motive := fun A B _ => Layers M (M.tensorObj A X) (M.tensorObj B X))
    (fun A => .nil (M.tensorObj A X))
    (fun l _ tail => .cons (.tensor l (.id X)) tail) s

/-- Align parallel sequences from their inputs, padding only the shorter sequence. -/
private def zipImpl : {A B C E : Obj} → Layers M A B → Layers M C E →
    Layers M (M.tensorObj A C) (M.tensorObj B E)
  | _, _, _, _, .nil A, t => t.whiskerLeft A
  | _, _, _, _, .cons f s, .nil C => (Layers.cons f s).whiskerRight C
  | _, _, _, _, .cons f s, .cons g t => .cons (.tensor f g) (zipImpl s t)

@[inherit_doc zipImpl, implemented_by zipImpl]
def zip {A B C E : Obj} (s : Layers M A B) (t : Layers M C E) :
    Layers M (M.tensorObj A C) (M.tensorObj B E) :=
  Layers.rec (motive := fun A B _ => {C E : Obj} → Layers M C E →
      Layers M (M.tensorObj A C) (M.tensorObj B E))
    (fun A {_ _} t => t.whiskerLeft A)
    (fun {_ _ _} f s zipTail {_ _} t => match t with
      | .nil C => (Layers.cons f s).whiskerRight C
      | .cons g t => .cons (.tensor f g) (zipTail t)) s t

variable [CategoryLaws D]

/-- Concatenation is sequential composition in the original semantic relation. -/
theorem eval_append {A B C : Obj} (s : Layers M A B) (t : Layers M B C) :
    D.Rel (s.append t).eval (D.comp s.eval t.eval) := by
  induction s with
  | nil A => exact D.rel_symm (CategoryLaws.id_comp t.eval)
  | cons l s ih =>
    exact D.rel_trans (D.rel_comp_left l.eval (ih t))
      (D.rel_symm (CategoryLaws.assoc l.eval s.eval t.eval))

variable [MonoidalLaws M]

/-- Left spectator identities preserve the interpretation of a sequence. -/
theorem eval_whiskerLeft (X : Obj) {A B : Obj} (s : Layers M A B) :
    D.Rel (s.whiskerLeft X).eval (M.tensorHom (D.id X) s.eval) := by
  induction s with
  | nil A => exact D.rel_symm (MonoidalLaws.tensor_id X A)
  | cons l s ih =>
    exact D.rel_trans (D.rel_comp_left _ ih)
      (D.rel_symm (M.tensor_comp_id_left X l.eval s.eval))

/-- Right spectator identities preserve the interpretation of a sequence. -/
theorem eval_whiskerRight {A B : Obj} (s : Layers M A B) (X : Obj) :
    D.Rel (s.whiskerRight X).eval (M.tensorHom s.eval (D.id X)) := by
  induction s with
  | nil A => exact D.rel_symm (MonoidalLaws.tensor_id A X)
  | cons l s ih =>
    exact D.rel_trans (D.rel_comp_left _ ih)
      (D.rel_symm (M.tensor_comp_id_right l.eval s.eval X))

/-- Zipping with typed padding denotes the original simultaneous tensor. -/
theorem eval_zip {A B C E : Obj} (s : Layers M A B) (t : Layers M C E) :
    D.Rel (s.zip t).eval (M.tensorHom s.eval t.eval) := by
  induction s generalizing C E with
  | nil A => exact eval_whiskerLeft A t
  | cons f s ih =>
    cases t with
    | nil C => exact eval_whiskerRight (.cons f s) C
    | cons g t =>
      exact D.rel_trans (D.rel_comp_left _ (ih t))
        (MonoidalLaws.tensor_comp f.eval s.eval g.eval t.eval)

end Layers

/-- Weak foliation retains parallel layers and aligns them with identity padding. -/
private def Expr.weakImpl : {A B : Obj} → Expr M A B → Layers M A B
  | _, _, .atom f => .cons (.atom f) (.nil _)
  | _, _, .id A => .nil A
  | _, _, .comp f g => f.weakImpl.append g.weakImpl
  | _, _, .tensor f g => f.weakImpl.zip g.weakImpl

@[inherit_doc Expr.weakImpl, implemented_by Expr.weakImpl]
def Expr.weak {A B : Obj} (e : Expr M A B) : Layers M A B :=
  Expr.rec (motive := fun A B _ => Layers M A B)
    (fun f => .cons (.atom f) (.nil _)) (fun A => .nil A)
    (fun _ _ f g => f.append g) (fun _ _ f g => f.zip g) e

section Laws

variable [CategoryLaws D] [MonoidalLaws M]

/-- Weak foliation is sound for every typed input expression. -/
theorem Expr.eval_weak {A B : Obj} (e : Expr M A B) : D.Rel e.weak.eval e.eval := by
  induction e with
  | atom f => exact CategoryLaws.comp_id f
  | id A => exact D.rel_refl _
  | comp f g hf hg =>
    exact D.rel_trans (Layers.eval_append _ _) (CategoryLaws.comp_congr hf hg)
  | tensor f g hf hg =>
    exact D.rel_trans (Layers.eval_zip _ _) (MonoidalLaws.tensor_congr hf hg)

/-- The actual weak output as ordinary typed syntax, with no terminal identity. -/
def Expr.weakForm {A B : Obj} (e : Expr M A B) : Expr M A B := e.weak.toExpr

/-- The weak output syntax retains exactly the input semantics. -/
theorem Expr.eval_weakForm {A B : Obj} (e : Expr M A B) :
    D.Rel e.weakForm.eval e.eval :=
  D.rel_trans (Layers.eval_toExpr e.weak) e.eval_weak


/-- Serialize a layer from left to right, carrying identity spectators. -/
private def Layer.serialImpl : {A B : Obj} → Layer M A B → Layers M A B
  | _, _, .atom f => .cons (.atom f) (.nil _)
  | _, _, .id A => .nil A
  | _, _, .tensor (B := B) (C := C) f g =>
      (f.serialImpl.whiskerRight C).append (g.serialImpl.whiskerLeft B)

@[inherit_doc Layer.serialImpl, implemented_by Layer.serialImpl]
def Layer.serial {A B : Obj} (l : Layer M A B) : Layers M A B :=
  Layer.rec (motive := fun A B _ => Layers M A B)
    (fun f => .cons (.atom f) (.nil _)) (fun A => .nil A)
    (fun {_A B C _E} _ _ f g =>
      (f.whiskerRight C).append (g.whiskerLeft B)) l

/-- Serialize every parallel layer without changing the existing layer order. -/
private def Layers.serialImpl : {A B : Obj} → Layers M A B → Layers M A B
  | _, _, .nil A => .nil A
  | _, _, .cons l s => l.serial.append s.serialImpl

@[inherit_doc Layers.serialImpl, implemented_by Layers.serialImpl]
def Layers.serial {A B : Obj} (s : Layers M A B) : Layers M A B :=
  Layers.rec (motive := fun A B _ => Layers M A B)
    (fun A => .nil A) (fun l _ tail => l.serial.append tail) s

/-- Strong foliation serializes the layers of weak foliation. -/
def Expr.strong {A B : Obj} (e : Expr M A B) : Layers M A B := e.weak.serial

/-- Actual strong output in the original expression grammar. -/
def Expr.strongForm {A B : Obj} (e : Expr M A B) : Expr M A B := e.strong.toExpr

/-- Serialization of a single layer preserves its raw interpretation. -/
theorem Layer.eval_serial {A B : Obj} (l : Layer M A B) :
    D.Rel l.serial.eval l.eval := by
  induction l with
  | atom f => exact CategoryLaws.comp_id f
  | id A => exact D.rel_refl _
  | @tensor A B C E f g hf hg =>
    apply D.rel_trans (Layers.eval_append _ _)
    apply D.rel_trans (CategoryLaws.comp_congr
      (D.rel_trans (Layers.eval_whiskerRight _ C) (M.rel_tensor_right hf _))
      (D.rel_trans (Layers.eval_whiskerLeft B _) (M.rel_tensor_left _ hg)))
    exact M.tensorHom_id_comp_id_tensorHom f.eval g.eval

/-- Serialization preserves arbitrary dependent sequences. -/
theorem Layers.eval_serial {A B : Obj} (s : Layers M A B) :
    D.Rel s.serial.eval s.eval := by
  induction s with
  | nil A => exact D.rel_refl _
  | cons l s ih =>
    exact D.rel_trans (Layers.eval_append _ _)
      (CategoryLaws.comp_congr l.eval_serial ih)

/-- Every strong foliation has the original semantic interpretation. -/
theorem Expr.eval_strong {A B : Obj} (e : Expr M A B) : D.Rel e.strong.eval e.eval :=
  D.rel_trans e.weak.eval_serial e.eval_weak

/-- Strong output syntax has the original semantic interpretation. -/
theorem Expr.eval_strongForm {A B : Obj} (e : Expr M A B) :
    D.Rel e.strongForm.eval e.eval :=
  D.rel_trans (Layers.eval_toExpr e.strong) e.eval_strong

end Laws

namespace Layers

@[simp] theorem length_append {A B C : Obj} (s : Layers M A B) (t : Layers M B C) :
    (s.append t).length = s.length + t.length := by
  induction s with
  | nil A => change t.length = 0 + t.length; omega
  | cons l s ih =>
    change (s.append t).length + 1 = s.length + 1 + t.length
    rw [ih]
    omega

@[simp] theorem length_whiskerLeft (X : Obj) {A B : Obj} (s : Layers M A B) :
    (s.whiskerLeft X).length = s.length := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change (s.whiskerLeft X).length + 1 = s.length + 1
    rw [ih]

@[simp] theorem length_whiskerRight {A B : Obj} (s : Layers M A B) (X : Obj) :
    (s.whiskerRight X).length = s.length := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change (s.whiskerRight X).length + 1 = s.length + 1
    rw [ih]

/-- Concatenating strong sequences preserves the one-generator layer bound. -/
theorem isStrong_append {A B C : Obj} {s : Layers M A B} {t : Layers M B C}
    (hs : s.IsStrong) (ht : t.IsStrong) : (s.append t).IsStrong := by
  induction s with
  | nil A => exact ht
  | cons l s ih => exact ⟨hs.1, ih hs.2 ht⟩

/-- Left identity spectators do not create additional generators. -/
theorem isStrong_whiskerLeft (X : Obj) {A B : Obj} {s : Layers M A B}
    (hs : s.IsStrong) : (s.whiskerLeft X).IsStrong := by
  induction s with
  | nil A => trivial
  | cons l s ih => exact ⟨by simpa only [Layer.atomCount, Nat.zero_add] using hs.1, ih hs.2⟩

/-- Right identity spectators do not create additional generators. -/
theorem isStrong_whiskerRight {A B : Obj} {s : Layers M A B} (X : Obj)
    (hs : s.IsStrong) : (s.whiskerRight X).IsStrong := by
  induction s with
  | nil A => trivial
  | cons l s ih => exact ⟨by simpa only [Layer.atomCount, Nat.add_zero] using hs.1, ih hs.2⟩

end Layers

/-- Serialization has exactly one layer for each retained generator. -/
@[simp] theorem Layer.length_serial {A B : Obj} (l : Layer M A B) :
    l.serial.length = l.atomCount := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | @tensor A B C E f g hf hg =>
    change ((f.serial.whiskerRight C).append (g.serial.whiskerLeft B)).length =
      f.atomCount + g.atomCount
    rw [Layers.length_append, Layers.length_whiskerLeft, Layers.length_whiskerRight, hf, hg]

/-- Every serialized layer sequence satisfies the actual strong shape bound. -/
theorem Layer.serial_isStrong {A B : Obj} (l : Layer M A B) : l.serial.IsStrong := by
  induction l with
  | atom f => exact ⟨Nat.le_refl 1, trivial⟩
  | id A => trivial
  | @tensor A B C E f g hf hg =>
    exact Layers.isStrong_append (Layers.isStrong_whiskerRight C hf)
      (Layers.isStrong_whiskerLeft B hg)

/-- Serializing an arbitrary sequence proves the strong shape bound. -/
theorem Layers.serial_isStrong {A B : Obj} (s : Layers M A B) : s.serial.IsStrong := by
  induction s with
  | nil A => trivial
  | cons l s ih => exact Layers.isStrong_append l.serial_isStrong ih

/-- The strong normalizer produces its claimed one-generator-per-layer shape. -/
theorem Expr.strong_isStrong {A B : Obj} (e : Expr M A B) : e.strong.IsStrong :=
  Layers.serial_isStrong e.weak

/-- The returned weak expression has no sequential composition inside a tensor layer. -/
theorem Expr.weakForm_isWeak {A B : Obj} (e : Expr M A B) : e.weakForm.IsWeak :=
  Layers.toExpr_isWeak e.weak

/-- The returned strong expression has at most one generator per layer. -/
theorem Expr.strongForm_isStrong {A B : Obj} (e : Expr M A B) : e.strongForm.IsStrong :=
  Layers.toExpr_isStrong e.strong e.strong_isStrong

/-- Weak parallel zipping has the maximum of the two input depths. -/
@[simp] theorem Layers.length_zip {A B C E : Obj} (s : Layers M A B) (t : Layers M C E) :
    (s.zip t).length = max s.length t.length := by
  induction s generalizing C E with
  | nil A =>
    change (t.whiskerLeft A).length = max 0 t.length
    rw [length_whiskerLeft, Nat.zero_max]
  | cons f s ih =>
    cases t with
    | nil C =>
      change ((cons f s).whiskerRight C).length = max (cons f s).length 0
      rw [length_whiskerRight, Nat.max_zero]
    | cons g t =>
      change (s.zip t).length + 1 = max (s.length + 1) (t.length + 1)
      rw [ih]
      omega

/-- Size of the recognized expression tree, without inspecting the bodies of atoms. -/
def Expr.nodeCount : {A B : Obj} → Expr M A B → Nat
  | _, _, .atom _ => 1
  | _, _, .id _ => 1
  | _, _, .comp f g => f.nodeCount + g.nodeCount + 1
  | _, _, .tensor f g => f.nodeCount + g.nodeCount + 1

/-- Parallel depth with sequential addition, treating syntactic identity as empty. -/
def Expr.layerDepth : {A B : Obj} → Expr M A B → Nat
  | _, _, .atom _ => 1
  | _, _, .id _ => 0
  | _, _, .comp f g => f.layerDepth + g.layerDepth
  | _, _, .tensor f g => max f.layerDepth g.layerDepth

/-- Weak foliation has exactly the recognized circuit's parallel depth. -/
@[simp] theorem Expr.length_weak {A B : Obj} (e : Expr M A B) :
    e.weak.length = e.layerDepth := by
  induction e with
  | atom f => rfl
  | id A => rfl
  | comp f g hf hg =>
    change (f.weak.append g.weak).length = f.layerDepth + g.layerDepth
    rw [Layers.length_append, hf, hg]
  | tensor f g hf hg =>
    change (f.weak.zip g.weak).length = max f.layerDepth g.layerDepth
    rw [Layers.length_zip, hf, hg]

/- Pointwise certificates for every primitive-kernel/compiled-structural pair. -/
private theorem Layers.append_eq_impl {A B C : Obj} (s : Layers M A B) (t : Layers M B C) :
    s.append t = s.appendImpl t := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change Layers.cons l (s.append t) = Layers.cons l (s.appendImpl t)
    rw [ih]

private theorem Layers.whiskerLeft_eq_impl (X : Obj) {A B : Obj} (s : Layers M A B) :
    s.whiskerLeft X = whiskerLeftImpl X s := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change Layers.cons (.tensor (.id X) l) (s.whiskerLeft X) =
      Layers.cons (.tensor (.id X) l) (whiskerLeftImpl X s)
    rw [ih]

private theorem Layers.whiskerRight_eq_impl {A B : Obj} (s : Layers M A B) (X : Obj) :
    s.whiskerRight X = s.whiskerRightImpl X := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change Layers.cons (.tensor l (.id X)) (s.whiskerRight X) =
      Layers.cons (.tensor l (.id X)) (s.whiskerRightImpl X)
    rw [ih]

private theorem Layers.zip_eq_impl {A B C E : Obj} (s : Layers M A B) (t : Layers M C E) :
    s.zip t = s.zipImpl t := by
  induction s generalizing C E with
  | nil A => rfl
  | cons f s ih =>
    cases t with
    | nil C => rfl
    | cons g t =>
      change Layers.cons (.tensor f g) (s.zip t) = Layers.cons (.tensor f g) (s.zipImpl t)
      rw [ih]

private theorem Expr.weak_eq_impl {A B : Obj} (e : Expr M A B) : e.weak = e.weakImpl := by
  induction e with
  | atom f => rfl
  | id A => rfl
  | comp f g hf hg =>
    change f.weak.append g.weak = f.weakImpl.append g.weakImpl
    rw [hf, hg]
  | tensor f g hf hg =>
    change f.weak.zip g.weak = f.weakImpl.zip g.weakImpl
    rw [hf, hg]

private theorem Layer.serial_eq_impl {A B : Obj} (l : Layer M A B) :
    l.serial = l.serialImpl := by
  induction l with
  | atom f => rfl
  | id A => rfl
  | @tensor A B C E f g hf hg =>
    change (f.serial.whiskerRight C).append (g.serial.whiskerLeft B) =
      (f.serialImpl.whiskerRight C).append (g.serialImpl.whiskerLeft B)
    rw [hf, hg]

private theorem Layers.serial_eq_impl {A B : Obj} (s : Layers M A B) :
    s.serial = s.serialImpl := by
  induction s with
  | nil A => rfl
  | cons l s ih =>
    change l.serial.append s.serial = l.serial.append s.serialImpl
    rw [ih]

end ViCAR.Diagram
