/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR

/-!
# Combined public-interface consumers

These clients compose rewriting, typed foliation, native normalization, semantic
interpretation and display extraction through `import ViCAR`. They exercise the
transition from a raw relation to the native quotient without changing the selected
tensor or scalar policy.
-/

public section

namespace Tests.ViCAR.Acceptance

open _root_.ViCAR CategoryTheory VyZX
open scoped MonoidalCategory Kronecker

-- Goal-neutral presentation checkpoints are intentional in the examples below.
private meta def check (condition : Bool) (message : String) : Lean.MetaM Unit :=
  unless condition do throwError message

private meta def zxContext (projective : Bool := false) : Lean.MetaM
    _root_.ViCAR.Tactic.Diagram.Context := do
  let mode := if projective then Lean.mkConst ``ZXModel.Mode.projective
    else Lean.mkConst ``ZXModel.Mode.exact
  let selected ← Lean.Meta.mkAppM ``ZXModel.monoidal #[mode]
  _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected

private meta def checkZXGoal (projective : Bool) (width : Nat) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let ctx ← zxContext projective
  let type ← Lean.Elab.Tactic.getMainTarget
  let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx) type
  let label := if projective then "Projective ZX" else "Exact ZX"
  check (scene.status == "ok" && scene.relationLabel == label &&
    scene.lhs.isSome && scene.rhs.isSome)
    s!"The quotient goal lost its selected ZX policy: {(Lean.toJson scene).compress}"
  for view in [scene.lhs.get!, scene.rhs.get!] do
    check (view.source.size == width && view.target.size == width)
      "The quotient object tag hid the actual ZX register boundary"
  let some (_, left, _) := type.eq? |
    throwError "The continuation is not the documented native quotient equality"
  let selected ← _root_.ViCAR.Display.sceneFromMorphism ctx left
  check (selected.status == "ok" && selected.selected.isSome &&
    selected.selected.get!.source.size == width &&
    selected.selected.get!.target.size == width)
    "A selected native quotient morphism lost its raw ZX endpoints"
  let wrong ← _root_.ViCAR.Display.sceneFromGoal (some (← zxContext (!projective))) type
  check (wrong.status == "unsupported")
    "A quotient equality was silently read with the other scalar policy"
  let wrongSelected ← _root_.ViCAR.Display.sceneFromMorphism
    (← zxContext (!projective)) left
  check (wrongSelected.status == "unsupported")
    "A selected quotient morphism was read with the other scalar policy"

set_option linter.unusedTactic false in
/-- A local replacement feeds parallel scheduling and native structural reasoning. -/
example (f g k : ℕ ⟶ ℕ) (h i : Bool ⟶ Bool) (hfg : f ≫ g = k) :
    (((𝟙 ℕ ≫ f) ≫ g) ⊗ₘ h) ≫ (𝟙 ℕ ⊗ₘ i) = k ⊗ₘ (h ≫ i) := by
  with_vicar_diagrams =>
    vicar_foliate weak at_rhs
    run_tac
      let scene ← _root_.ViCAR.Display.sceneFromGoal none
        (← Lean.Elab.Tactic.getMainTarget)
      check (scene.status == "ok" && scene.relationLabel == "Equality" &&
        scene.lhs.get!.source.size == 2 && scene.rhs.get!.target.size == 2)
        "The native product consumer lost its typed tensor factors"
    vicar_simp
    vicar_assoc_rw [hfg]

section Matrix

attribute [local instance] Mat.kroneckerMonoidal

open _root_.ViCAR.MatrixModel

/-- Rectangular and empty-index matrices use the same native tensor pipeline. -/
example (f : ofDim ℤ 0 ⟶ ofDim ℤ 2) (g : ofDim ℤ 2 ⟶ ofDim ℤ 3)
    (h : ofDim ℤ 1 ⟶ ofDim ℤ 0) :
    (f ⊗ₘ h) ≫ (g ⊗ₘ 𝟙 (ofDim ℤ 0)) = (f ≫ g) ⊗ₘ h := by
  with_vicar_diagrams =>
    vicar_foliate strong
    vicar_monoidal_nf

end Matrix

/-- C4 conversion keeps the C5 schedule readable without an ambient quotient tensor. -/
example {n m k p q r : Nat} (f : ZX n m) (g : ZX m k)
    (h : ZX p q) (i : ZX q r) :
    ZX.Exact ((f.compose g).stack (h.compose i))
      ((f.stack h).compose (g.stack i)) := by
  with_vicar_diagrams using ZXModel.monoidal .exact =>
    vicar_foliate weak using ZXModel.monoidal .exact
    vicar_to_cat using ZXModel.data .exact
    run_tac
      let ctx ← zxContext
      let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx)
        (← Lean.Elab.Tactic.getMainTarget)
      check (scene.status == "ok" && scene.relationLabel == "Exact ZX" &&
        scene.lhs.get!.source.size == 2 && scene.rhs.get!.target.size == 2)
        s!"The bridge lost its symbolic register bundles: {(Lean.toJson scene).compress}"
      Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

set_option linter.unusedTactic false in
/-- Structural normalization and a nonstructural rule produce an exact matrix result. -/
example (f : ZX 3 3) :
    ZXModel.matrixMap
        (((ZX.associator 1 2 0).compose (ZX.invassociator 1 2 0)).compose
          f.adjoint.adjoint) = ZXModel.matrixMap f := by
  apply (ZXModel.matrixMap_eq_iff _ _).2
  with_vicar_diagrams using ZXModel.monoidal .exact =>
    vicar_monoidal_nf using ZXModel.monoidal .exact
    run_tac checkZXGoal false 3
    -- Native lemmas must compare definitionally equal tagged arithmetic objects.
    set_option backward.isDefEq.respectTransparency.types false in
      dsimp only [id, Iso.trans, Iso.refl]
      simp only [ZXModel.dagger_involutive, Category.id_comp, Category.comp_id]

set_option linter.unusedTactic false in
/-- The projective continuation keeps its own quotient and rejects the exact selector. -/
example (f : ZX 3 3) :
    ZX.Proportional
      (((ZX.associator 1 2 0).compose (ZX.invassociator 1 2 0)).compose
        f.adjoint.adjoint) f := by
  with_vicar_diagrams using ZXModel.monoidal .projective =>
    vicar_monoidal_nf using ZXModel.monoidal .projective
    run_tac checkZXGoal true 3
    set_option backward.isDefEq.respectTransparency.types false in
      dsimp only [id, Iso.trans, Iso.refl]
      simp only [ZXModel.dagger_involutive, Category.id_comp, Category.comp_id]

section SelectedTensor

private abbrev relationData : CategoryData RelCat.{0} := CategoryData.ofCategory RelCat.{0}

private noncomputable def productTensor : MonoidalData relationData :=
  @MonoidalData.ofCategory RelCat.{0} inferInstance RelCat.productMonoidal

private noncomputable def sumTensor : MonoidalData relationData :=
  @MonoidalData.ofCategory RelCat.{0} inferInstance RelCat.sumMonoidal

private instance : MonoidalLaws productTensor :=
  @MonoidalData.ofCategory_laws RelCat.{0} inferInstance RelCat.productMonoidal

private instance : MonoidalLaws sumTensor :=
  @MonoidalData.ofCategory_laws RelCat.{0} inferInstance RelCat.sumMonoidal

@[instance_reducible] private noncomputable def ambientSum :
    MonoidalCategory (CategoryData.QuotientCat relationData) :=
  MonoidalData.monoidalCategory sumTensor

attribute [local instance] ambientSum

/-- A converted product tensor is displayed as product while the ambient tensor is sum. -/
example {A B : RelCat.{0}} (f : A ⟶ A) (g : B ⟶ B) :
    CategoryData.Rel relationData (MonoidalData.tensorHom productTensor f g)
      (MonoidalData.tensorHom productTensor f g) := by
  with_vicar_diagrams using productTensor =>
    vicar_to_cat using relationData
    run_tac
      let selected ← Lean.Meta.mkConstWithFreshMVarLevels ``productTensor
      let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
      let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx)
        (← Lean.Elab.Tactic.getMainTarget)
      check (scene.status == "ok" && scene.lhs.get!.kind == "tensor" &&
        scene.lhs.get!.source.size == 2 && scene.lhs.get!.target.size == 2 &&
        scene.lhs.get!.children.size == 2)
        s!"The ambient sum displaced the selected product: {(Lean.toJson scene).compress}"
      Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

end SelectedTensor

section NativeZX

local instance : MonoidalCategory (ZXModel.data .exact).QuotientCat :=
  ZXModel.monoidalCategory .exact

local instance : BraidedCategory (ZXModel.data .exact).QuotientCat :=
  ZXModel.braidedCategory .exact

/-- Native quotient braidings retain asymmetric block order in both orientations. -/
example :
    (β_ (⟨1⟩ : (ZXModel.data .exact).QuotientCat) ⟨2⟩).hom =
        (β_ (⟨1⟩ : (ZXModel.data .exact).QuotientCat) ⟨2⟩).hom ∧
      (β_ (⟨1⟩ : (ZXModel.data .exact).QuotientCat) ⟨2⟩).inv =
        (β_ (⟨1⟩ : (ZXModel.data .exact).QuotientCat) ⟨2⟩).inv := by
  with_vicar_diagrams using ZXModel.monoidal .exact =>
    run_tac
      let ctx ← zxContext
      let equations := (← Lean.Elab.Tactic.getMainTarget).getAppArgs
      let forward ← _root_.ViCAR.Display.sceneFromGoal (some ctx) equations[0]!
      let inverse ← _root_.ViCAR.Display.sceneFromGoal (some ctx) equations[1]!
      check (forward.status == "ok" && inverse.status == "ok" &&
        forward.lhs.get!.source.size == 3 && forward.lhs.get!.target.size == 3 &&
        inverse.lhs.get!.source.size == 3 && inverse.lhs.get!.target.size == 3 &&
        forward.lhs.get!.permutation == #[1, 2, 0] &&
        inverse.lhs.get!.permutation == #[2, 0, 1])
        "Native quotient braiding lost its actual block boundaries or inverse orientation"
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact ⟨rfl, rfl⟩))

end NativeZX

private def hiddenStack {n m p q : Nat} (f : ZX n m) (g : ZX p q) :
    ZX (n + p) (m + q) := f.stack g

/-- Display keeps an unknown helper opaque at the root and inside visible operations. -/
example (_f : ZX 1 2) (_g : ZX 2 1) : True := by
  run_tac
    let ctx ← zxContext
    let f ← Lean.Elab.Term.elabTerm (Lean.mkIdent `_f) none
    let g ← Lean.Elab.Term.elabTerm (Lean.mkIdent `_g) none
    let hidden ← Lean.Meta.mkAppM ``hiddenStack #[f, g]
    let quoteMap := fun arrow => Lean.Meta.mkAppM ``CategoryData.quotientMap #[ctx.data, arrow]
    let quoted ← quoteMap hidden
    let direct ← _root_.ViCAR.Display.sceneFromMorphism ctx quoted
    check (direct.status == "ok" && direct.selected.get!.kind == "atom" &&
      direct.selected.get!.children.isEmpty && direct.selected.get!.source.size == 3 &&
      direct.selected.get!.target.size == 3)
      "The quotient display unfolded an unknown helper into its tensor body"
    let wires := fun n => Lean.Meta.mkAppM ``ZX.wires #[Lean.mkNatLit n]
    let nativeComposition ← Lean.Meta.mkAppM ``CategoryTheory.CategoryStruct.comp
      #[quoted, ← quoteMap (← wires 3)]
    let rawComposition ← Lean.Meta.mkAppM ``ZX.compose #[hidden, ← wires 3]
    let quotedComposition ← quoteMap rawComposition
    let tensor ← Lean.Meta.mkAppM ``MonoidalData.quotientTensor
      #[ctx.monoidal, quoted, ← quoteMap (← wires 1)]
    for (name, arrow, kind, width) in
        [("native composition", nativeComposition, "composition", 3),
         ("quoted composition", quotedComposition, "composition", 3),
         ("tensor", tensor, "tensor", 4)] do
      let scene ← _root_.ViCAR.Display.sceneFromMorphism ctx arrow
      let view := scene.selected.get!
      check (scene.status == "ok" && view.kind == kind && view.source.size == width &&
        view.target.size == width && view.children.size == 2 &&
        view.children[0]!.kind == "atom" && view.children[0]!.children.isEmpty &&
        view.children[0]!.source.size == 3 && view.children[0]!.target.size == 3)
        s!"Unknown helper expansion escaped into {name}: {(Lean.toJson scene).compress}"
    Lean.Elab.Tactic.evalTactic (← `(tactic| trivial))

set_option linter.unusedTactic false in
/-- Operations can be displayed without granting the missing mathematical laws. -/
example {O : Type*} (D : CategoryData O) (_M : MonoidalData D)
    {A B : O} (_f : D.Hom A B) : True := by
  run_tac
    let selected ← Lean.Elab.Term.elabTerm (Lean.mkIdent `_M) none
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let d ← Lean.Elab.Term.elabTerm (Lean.mkIdent `D) none
    let a ← Lean.Elab.Term.elabTerm (Lean.mkIdent `A) none
    let b ← Lean.Elab.Term.elabTerm (Lean.mkIdent `B) none
    let f ← Lean.Elab.Term.elabTerm (Lean.mkIdent `_f) none
    let o ← Lean.Meta.inferType a
    let identity ← Lean.Meta.mkAppOptM ``CategoryData.id #[some o, some d, some a]
    let composite ← Lean.Meta.mkAppOptM ``CategoryData.comp
      #[some o, some d, some a, some a, some b, some identity, some f]
    let type ← Lean.Meta.mkAppOptM ``CategoryData.Rel
      #[some o, some d, some a, some b, some composite, some f]
    let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx) type
    check (scene.status == "ok" && scene.lhs.get!.kind == "composition")
      "The lawless syntax was not available independently of its unproved laws"
  fail_if_success
    have : D.Rel (D.comp (D.id A) _f) _f := by
      vicar_simp using D
  fail_if_success
    have : D.Rel (D.comp (D.id A) _f) _f := by
      vicar_foliate strong using _M
  trivial

/-- Display and structural automation do not authorize wrong permutations or scalars. -/
example : True := by
  fail_if_success
    have : ZX.Exact (ZX.blockSwap 1 2) (ZX.wires 3) := by
      with_vicar_diagrams using ZXModel.monoidal .exact =>
        vicar_monoidal using ZXModel.monoidal .exact
  fail_if_success
    have : ZX.Exact (ZX.zSpider 0 0 0) ZX.empty := by
      with_vicar_diagrams using ZXModel.monoidal .exact =>
        vicar_monoidal using ZXModel.monoidal .exact
  fail_if_success
    have : ZX.Proportional (ZX.zSpider 0 0 Real.pi) ZX.empty := by
      with_vicar_diagrams using ZXModel.monoidal .projective =>
        vicar_monoidal using ZXModel.monoidal .projective
  trivial

end Tests.ViCAR.Acceptance
