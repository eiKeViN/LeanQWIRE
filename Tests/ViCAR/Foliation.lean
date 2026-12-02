/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR
public import Tests.ViCAR.InstanceSelection

/-!
# Independent clients of typed diagram foliation

Weak layers retain simultaneous independent arrows; strong layers expose one
generator at a time. Unequal depths, empty paths, actual ZX syntax and opaque
arrows distinguish normalization from a theorem that merely asserts existence.
-/

@[expose] public section

namespace Tests.ViCAR.Foliation

open _root_.ViCAR _root_.ViCAR.Diagram CategoryTheory
open scoped MonoidalCategory

/-- An unregistered definition whose body must not be expanded by diagram recognition. -/
def hiddenComposite {O : Type*} (D : CategoryData O) {A B C : O}
    (f : D.Hom A B) (g : D.Hom B C) : D.Hom A C := D.comp f g

/-- Metadata retains an unknown definition as one original atom with its actual endpoints. -/
example {O : Type*} {D : CategoryData O} (M : MonoidalData D)
    {A B C : O} (f : D.Hom A B) (g : D.Hom B C) :
    hiddenComposite D f g = hiddenComposite D f g ∧ M = M := by
  run_tac
    let selected ← Lean.Elab.Term.elabTerm (Lean.mkIdent `M) none
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let source ← Lean.Elab.Term.elabTerm (Lean.mkIdent `A) none
    let middle ← Lean.Elab.Term.elabTerm (Lean.mkIdent `B) none
    let target ← Lean.Elab.Term.elabTerm (Lean.mkIdent `C) none
    let datum ← Lean.Elab.Term.elabTerm (Lean.mkIdent `D) none
    let first ← Lean.Elab.Term.elabTerm (Lean.mkIdent `f) none
    let second ← Lean.Elab.Term.elabTerm (Lean.mkIdent `g) none
    let original ← Lean.Meta.mkAppOptM ``hiddenComposite
      #[none, some datum, some source, some middle, some target, some first, some second]
    let tree ← _root_.ViCAR.Tactic.Diagram.reify ctx source target original
    unless tree.nodeCount == 1 && tree.atomCount == 1 &&
        tree.kind == .atom .opaque && tree.original == original &&
        tree.source == source && tree.target == target do
      throwError "Unrecognized diagram atoms were expanded or discarded"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ⟨rfl, rfl⟩))

/-- Equal raw hom types do not identify the underlying object boundaries. -/
def constantHomData : CategoryData Bool where
  Hom _ _ := Unit
  Rel _ _ := True
  id _ := ()
  comp _ _ := ()

/-- An identity at `false` cannot be erased when used at the distinct boundary `true`. -/
example (M : MonoidalData constantHomData) : M = M := by
  run_tac
    let selected ← Lean.Elab.Term.elabTerm (Lean.mkIdent `M) none
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let boundary := Lean.mkConst ``Bool.true
    let original ← Lean.Meta.mkAppOptM ``CategoryData.id
      #[none, some (Lean.mkConst ``constantHomData), some (Lean.mkConst ``Bool.false)]
    let tree ← _root_.ViCAR.Tactic.Diagram.reify ctx boundary boundary original
    unless tree.atomCount == 1 && tree.kind == .atom .opaque do
      throwError "Identity recognition changed a noninjective hom's object boundary"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

section Typed

variable {O : Type*} {D : CategoryData O} [CategoryLaws D]
  (M : MonoidalData D) [MonoidalLaws M]
  {A B C E F G H I : O}
  (f : D.Hom A B) (g : D.Hom B C) (t : D.Hom C E)
  (h : D.Hom F G) (i : D.Hom G H) (j : D.Hom H I)

/-- A padded weak layer sequence still interprets the original raw diagram. -/
example :
    D.Rel
      ((Expr.tensor (Expr.comp (Expr.comp (.atom f) (.atom g)) (.atom t))
        (Expr.comp (.atom h) (.atom i)) : Expr M _ _).weakForm.eval)
      (M.tensorHom (D.comp (D.comp f g) t) (D.comp h i)) := by
  exact Expr.eval_weakForm _

/-- Weak scheduling preserves parallelism and pads the shorter two-operation branch. -/
example :
    ((Expr.tensor (Expr.comp (.atom f) (.atom g))
      (Expr.comp (Expr.comp (.atom h) (.atom i)) (.atom j)) : Expr M _ _).weak.length) = 3 :=
  rfl

/-- Strong scheduling has one layer for each of these two independent generators. -/
example : ((Expr.tensor (.atom f) (.atom h) : Expr M _ _).strong.length) = 2 := rfl

/-- The syntax's atom boundary preserves an explicitly opaque composite as one generator. -/
example : ((Expr.atom (D.comp f g) : Expr M A C).weak.length) = 1 := rfl

/-- Strong foliation is available for every typed expression, with genuine shape evidence. -/
example (e : Expr M A I) : e.strong.IsStrong := by
  exact Expr.strong_isStrong e

/-- The actual weak expression, not merely its intermediate sequence, has layered shape. -/
example (e : Expr M A I) : e.weakForm.IsWeak := Expr.weakForm_isWeak e

/-- The returned strong expression has the claimed per-layer generator bound. -/
example (e : Expr M A I) : e.strongForm.IsStrong := Expr.strongForm_isStrong e

/-- Strong serialization retains every arbitrary raw atom and its endpoints. -/
example :
    D.Rel ((Expr.tensor (.atom f) (.atom h) : Expr M _ _).strongForm.eval)
      (M.tensorHom f h) := by
  exact Expr.eval_strongForm _

/-- A syntactic identity atom remains an atom until the caller identifies it as an identity. -/
example : (Layer.atom (D.id A) : Layer M A A).atomCount = 1 := rfl

/-- The real identity constructor contributes no generator. -/
example : (Layer.id A : Layer M A A).atomCount = 0 := rfl

/-- The empty typed sequence interprets the identity at its own boundary. -/
example : (Layers.nil A : Layers M A A).eval = D.id A := rfl

/-- Trimming removes syntactic identities without deciding arbitrary atom semantics. -/
example (e : Expr M A I) : D.Rel e.trimForm.eval e.eval := by
  exact Expr.eval_trimForm e

/-- A tensor of syntactic identities collapses to the correct tensor boundary. -/
example :
    (Layer.tensor (.id A) (.id F) : Layer M _ _).trim =
      .id (M.tensorObj A F) := rfl

/-- Empty layers disappear while the following actual generator remains. -/
example :
    (Layers.cons (Layer.tensor (.id A) (.id F))
      (.cons (.atom (M.tensorHom f h)) (.nil _)) : Layers M _ _).trim.length = 1 := rfl

end Typed

section RawTactics

variable {O : Type*} {D : CategoryData O} [CategoryLaws D]
  (M : MonoidalData D) [MonoidalLaws M]
  {A B C E F G H I : O}
  (f : D.Hom A B) (g : D.Hom B C) (t : D.Hom C E)
  (h : D.Hom F G) (i : D.Hom G H) (j : D.Hom H I)

/-- Weak foliation exposes aligned independent operations as actual compositions. -/
example :
    D.Rel (M.tensorHom (D.comp f g) (D.comp h i))
      (D.comp (M.tensorHom f h) (M.tensorHom g i)) := by
  vicar_foliate weak using M
  vicar_simp

/-- Unequal depths require a trailing identity on the shorter branch. -/
example :
    D.Rel (M.tensorHom (D.comp f g) (D.comp (D.comp h i) j))
      (D.comp (M.tensorHom f h)
        (D.comp (M.tensorHom g i) (M.tensorHom (D.id C) j))) := by
  vicar_foliate weak using M
  vicar_simp

/-- Strong foliation separates two simultaneous generators into two sequential layers. -/
example :
    D.Rel (M.tensorHom f h)
      (D.comp (M.tensorHom f (D.id F)) (M.tensorHom (D.id B) h)) := by
  vicar_foliate strong using M
  vicar_simp

/-- Three tensor factors retain their bracketing while generators become sequential. -/
example :
    D.Rel (M.tensorHom (M.tensorHom f h) t)
      (D.comp (M.tensorHom (M.tensorHom f (D.id F)) (D.id C))
        (D.comp (M.tensorHom (M.tensorHom (D.id B) h) (D.id C))
          (M.tensorHom (M.tensorHom (D.id B) (D.id G)) t))) := by
  vicar_foliate strong using M
  vicar_simp

/-- A selected side is normalized into a form that an ordinary user rule can rewrite. -/
example (k : D.Hom (M.tensorObj A F) (M.tensorObj B G))
    (rule : D.Rel (M.tensorHom f h) k) :
    D.Rel (M.tensorHom (D.comp f g) (D.comp h i))
      (D.comp k (M.tensorHom g i)) := by
  vicar_foliate weak using M at_lhs
  vicar_assoc_rw [rule] using D at_lhs 1 1

/-- A target with no tensor still obeys ordinary identity trimming. -/
example : D.Rel (D.comp (D.id A) (D.comp f (D.id B))) f := by
  vicar_trim using M
  vicar_simp

/-- A hypothesis can be foliated while its target and opposite side stay selected by the caller. -/
example (r : D.Hom (M.tensorObj A F) (M.tensorObj C H))
    (equation : D.Rel (M.tensorHom (D.comp f g) (D.comp h i)) r) :
    D.Rel (D.comp (M.tensorHom f h) (M.tensorHom g i)) r := by
  vicar_foliate weak using M at equation lhs
  guard_target = D.Rel (D.comp (M.tensorHom f h) (M.tensorHom g i)) r
  exact equation

end RawTactics

section Unlawful

/-- Operations alone cannot authorize a semantic normalization step. -/
example {O : Type*} (D : CategoryData O) (_M : MonoidalData D)
    {A B : O} (f : D.Hom A B) (h : D.Rel (D.comp (D.id A) f) f) :
    D.Rel (D.comp (D.id A) f) f := by
  fail_if_success vicar_foliate weak using _M
  fail_if_success vicar_trim using _M
  exact h

end Unlawful

section AmbientTensor

open Tests.ViCAR.InstanceSelection

local instance ambientSum : MonoidalCategory (relData.{0}).QuotientCat :=
  rawSum.{0}.monoidalCategory

/-- Strong product layers remain the chosen structure under an ambient sum tensor. -/
example {A B C E : RelCat.{0}} (f : A ⟶ B) (h : C ⟶ E) :
    relData.Rel (rawProduct.tensorHom f h)
      (relData.comp (rawProduct.tensorHom f (relData.id C))
        (rawProduct.tensorHom (relData.id B) h)) := by
  vicar_foliate strong using rawProduct
  vicar_simp

end AmbientTensor

section Native

variable {C : Type*} [Category C] [MonoidalCategory C]
  {A B C₁ D E F : C} (f : A ⟶ B) (g : B ⟶ C₁) (h : D ⟶ E) (i : E ⟶ F)

/-- The native interface uses the same parallel scheduling as the raw interface. -/
example : (f ≫ g) ⊗ₘ (h ≫ i) = (f ⊗ₘ h) ≫ (g ⊗ₘ i) := by
  vicar_foliate weak
  vicar_simp

/-- Native strong layers preserve atom order. -/
example : f ⊗ₘ h = (f ⊗ₘ 𝟙 D) ≫ (𝟙 B ⊗ₘ h) := by
  vicar_foliate strong
  vicar_simp

end Native

section Scaling

/-- This 31-node input formerly exhausted the default budget during dependent reduction. -/
example {C : Type*} [Category C] [MonoidalCategory C] {X : C} (f g : X ⟶ X) :
    (((((((f ≫ f) ≫ f) ≫ f) ≫ f) ≫ f) ≫ f) ≫ f) ⊗ₘ
        (((((((g ≫ g) ≫ g) ≫ g) ≫ g) ≫ g) ≫ g) ≫ g) =
      (((((((f ≫ f) ≫ f) ≫ f) ≫ f) ≫ f) ≫ f) ≫ f) ⊗ₘ
        (((((((g ≫ g) ≫ g) ≫ g) ≫ g) ≫ g) ≫ g) ≫ g) := by
  vicar_foliate strong
  rfl

end Scaling

section ZX

open _root_.ViCAR.ZXModel VyZX

/-- Actual parallel ZX syntax is aligned at arbitrary register widths. -/
example {n m k p q r : Nat}
    (f : ZX n m) (g : ZX m k) (h : ZX p q) (i : ZX q r) :
    ZX.Exact ((f.compose g).stack (h.compose i)) ((f.stack h).compose (g.stack i)) := by
  vicar_foliate weak using monoidal .exact
  vicar_simp using data .exact

/-- Empty registers are valid tensor factors in strong foliation. -/
example {n m : Nat} (f : ZX n m) (s : ZX 0 0) :
    ZX.Proportional (s.stack f)
      ((s.stack (ZX.wires n)).compose (ZX.empty.stack f)) := by
  vicar_foliate strong using monoidal .projective
  vicar_simp using data .projective

end ZX

end Tests.ViCAR.Foliation
