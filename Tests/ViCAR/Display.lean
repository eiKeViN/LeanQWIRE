/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Display.Extract
public import ViCAR.Models.ZX
public import Tests.ViCAR.InstanceSelection

/-!
# Typed display clients

These checks elaborate real raw and native morphisms before inspecting the display
protocol. The exported fixtures feed the independent renderer checks without
reconstructing a diagram from pretty-printed Lean text.
-/

@[expose] public section

namespace Tests.ViCAR.Display

open _root_.ViCAR _root_.ViCAR.ZXModel CategoryTheory VyZX
open scoped MonoidalCategory

/-- A deliberately opaque rectangular generator. Its body is not display syntax. -/
def rectangular : ZX 1 2 := ZX.zSpider 1 2 0

/-- An opaque scalar remains a visible box even though it has no ports. -/
def nullary : ZX 0 0 := ZX.zSpider 0 0 0

/-- An unknown wrapper must remain one atom, even when its body is a composition. -/
def hidden {O : Type*} (D : CategoryData O) {A B C : O}
    (f : D.Hom A B) (g : D.Hom B C) : D.Hom A C := D.comp f g

/-- A valid raw data shape whose hom and relation types erase all boundary information. -/
def boundaryErasingData : CategoryData Bool where
  Hom _ _ := Unit
  Rel _ _ := True
  id _ := ()
  comp _ _ := ()

/-- Operations alone need no injectivity assumption on hom types. -/
def boundaryErasingTensor : MonoidalData boundaryErasingData where
  tensorObj := (· && ·)
  tensorUnit := true
  tensorHom _ _ := ()
  associator _ _ _ := { hom := (), inv := () }
  leftUnitor _ := { hom := (), inv := () }
  rightUnitor _ := { hom := (), inv := () }

private meta def localExpr (name : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr :=
  Lean.Elab.Term.elabTerm (Lean.mkIdent name) none

private meta def rawContext (name : Lean.Name) : Lean.Elab.Tactic.TacticM
    _root_.ViCAR.Tactic.Diagram.Context := do
  _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal (← localExpr name)

private meta def check (condition : Bool) (message : String) : Lean.MetaM Unit :=
  unless condition do throwError message

section Raw

variable {O : Type*} (D : CategoryData O) [CategoryLaws D] (M : MonoidalData D)
  {A B C E F G : O} (f : D.Hom A B) (g : D.Hom B C) (h : D.Hom E F)
  (i : D.Hom F G)

/-- Tensor and sequential children retain their actual endpoints and left-to-right order. -/
example [MonoidalLaws M] : D.Rel (M.tensorHom (D.comp f g) (D.comp h i))
    (D.comp (M.tensorHom f h) (M.tensorHom g i)) := by
  run_tac
    let ctx ← rawContext `M
    let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx)
      (← Lean.Elab.Tactic.getMainTarget)
    check (scene.status == "ok" && scene.lhs.isSome && scene.rhs.isSome)
      "A raw equation did not expose both sides"
    let leftView := scene.lhs.get!
    check (leftView.kind == "tensor" && scene.rhs.get!.kind == "composition" &&
      leftView.source.size == 2 && leftView.target.size == 2 &&
      leftView.children.size == 2 && leftView.children[0]!.kind == "composition" &&
      leftView.children[1]!.kind == "composition") "Typed tensor/composition structure was lost"
    check (leftView.children[0]!.children[0]!.label == "f" &&
      leftView.children[0]!.children[1]!.label == "g" &&
      leftView.children[1]!.children[0]!.label == "h" &&
      leftView.children[1]!.children[1]!.label == "i") "Tensor or composition order changed"
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      exact CategoryData.rel_symm _ (MonoidalLaws.tensor_comp _ _ _ _)))

/-- A definition that happens to contain composition is still an opaque typed box. -/
example : hidden D f g = hidden D f g ∧ M = M := by
  run_tac
    let ctx ← rawContext `M
    let A ← localExpr `A
    let C ← localExpr `C
    let e ← Lean.Meta.mkAppM ``hidden #[← localExpr `D, ← localExpr `f, ← localExpr `g]
    let view ← _root_.ViCAR.Display.extract ctx A C e
    check (view.kind == "atom" && view.children.isEmpty &&
      view.source.size == 1 && view.target.size == 1 && view.permutation.isEmpty)
      "An unknown definition was expanded or given invented internal wiring"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ⟨rfl, rfl⟩))

/-- Tensor units add no physical ports; nested tensors keep all remaining factors. -/
example :
    D.Rel (M.tensorHom (M.tensorHom f (D.id M.tensorUnit)) h)
      (M.tensorHom (M.tensorHom f (D.id M.tensorUnit)) h) := by
  run_tac
    let ctx ← rawContext `M
    let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx)
      (← Lean.Elab.Tactic.getMainTarget)
    check (scene.status == "ok") "A nested raw tensor was unsupported"
    let leftView := scene.lhs.get!
    check (leftView.source.size == 2 && leftView.target.size == 2 &&
      leftView.children[0]!.children[1]!.source.isEmpty &&
      leftView.children[0]!.children[1]!.target.isEmpty)
      "A tensor unit created a fake physical wire"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact CategoryData.rel_refl _ _))

/-- Unsupported propositions return an explicit diagnostic instead of a diagram. -/
example : M = M := by
  run_tac
    let scene ← _root_.ViCAR.Display.sceneFromGoal (some (← rawContext `M))
      (Lean.mkConst ``True)
    check (scene.status == "unsupported" && !scene.message.isEmpty &&
      scene.lhs.isNone && scene.rhs.isNone && scene.selected.isNone)
      "An unsupported proposition did not produce a clear empty diagnostic"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

end Raw

/-- A proposition definitionally equal to a raw relation cannot supply missing arrows. -/
example : True := by
  run_tac
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal
      (Lean.mkConst ``boundaryErasingTensor)
    let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx) (Lean.mkConst ``True)
    check (scene.status == "unsupported" && !scene.message.isEmpty &&
      scene.lhs.isNone && scene.rhs.isNone)
      "A noninjective raw relation invented arrows or unresolved object boundaries"
    Lean.Elab.Tactic.evalTactic (← `(tactic| trivial))

section Native

variable {C : Type*} [Category C] [MonoidalCategory C]
  {A B E F : C} (f : A ⟶ B) (h : E ⟶ F)

/-- Native inference recognizes both sides without choosing a separate raw tensor. -/
example : f ⊗ₘ h = f ⊗ₘ h := by
  run_tac
    let scene ← _root_.ViCAR.Display.sceneFromGoal none
      (← Lean.Elab.Tactic.getMainTarget)
    check (scene.status == "ok" && scene.relationLabel == "Equality" &&
      scene.lhs.get!.kind == "tensor" && scene.rhs.get!.kind == "tensor" &&
      scene.lhs.get!.source.size == 2 && scene.lhs.get!.target.size == 2)
      "A native monoidal equation failed to infer its selected tensor"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

/-- A one-wire block crossing a two-wire block has different forward/inverse routing. -/
example [BraidedCategory C] (X Y Z : C) :
    (β_ X (Y ⊗ Z)).hom = (β_ X (Y ⊗ Z)).hom ∧
      (β_ X (Y ⊗ Z)).inv = (β_ X (Y ⊗ Z)).inv := by
  run_tac
    let type ← Lean.Elab.Tactic.getMainTarget
    let goals := type.getAppArgs
    let forward ← _root_.ViCAR.Display.sceneFromGoal none goals[0]!
    let inverse ← _root_.ViCAR.Display.sceneFromGoal none goals[1]!
    check (forward.status == "ok" && inverse.status == "ok" &&
      forward.lhs.get!.permutation == #[1, 2, 0] &&
      inverse.lhs.get!.permutation == #[2, 0, 1])
      "An unequal native braiding block used the wrong output-to-input permutation"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ⟨rfl, rfl⟩))

/-- Structural reassociation and unitors preserve ordered wires without adding unit ports. -/
example (X Y Z : C) :
    (α_ X Y Z).hom = (α_ X Y Z).hom ∧ (λ_ X).hom = (λ_ X).hom := by
  run_tac
    let type ← Lean.Elab.Tactic.getMainTarget
    let equations := type.getAppArgs
    let assoc ← _root_.ViCAR.Display.sceneFromGoal none equations[0]!
    let unitor ← _root_.ViCAR.Display.sceneFromGoal none equations[1]!
    check (assoc.status == "ok" && unitor.status == "ok" &&
      assoc.lhs.get!.atomKind == "associator" &&
      assoc.lhs.get!.permutation == #[0, 1, 2] &&
      unitor.lhs.get!.atomKind == "leftUnitor" &&
      unitor.lhs.get!.source.size == 1 && unitor.lhs.get!.target.size == 1 &&
      unitor.lhs.get!.permutation == #[0])
      "A structural arrow changed port order or introduced a unit wire"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ⟨rfl, rfl⟩))

end Native

section SelectedTensor

open Tests.ViCAR.InstanceSelection

local instance ambientSum : MonoidalCategory (relData.{0}).QuotientCat :=
  rawSum.{0}.monoidalCategory

/-- An explicit raw product remains selected while the ambient quotient uses sum. -/
example {A B E F : RelCat.{0}} (f : A ⟶ B) (h : E ⟶ F) :
    rawProduct.tensorHom f h = rawProduct.tensorHom f h := by
  run_tac
    let selected ← Lean.Elab.Term.elabTerm (← `(term| rawProduct.{0})) none
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx)
      (← Lean.Elab.Tactic.getMainTarget)
    check (scene.status == "ok" && scene.lhs.get!.kind == "tensor" &&
      scene.lhs.get!.source.size == 2 && scene.lhs.get!.target.size == 2)
      "The ambient sum tensor displaced an explicitly selected raw product"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

end SelectedTensor

section ZX

/-- Symbolic register sizes stay visible bundles rather than guessed physical wires. -/
example (n m : Nat) (f : ZX n m) : f = f := by
  run_tac
    let selected ← Lean.Meta.mkAppM ``monoidal #[Lean.mkConst ``Mode.exact]
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let view ← _root_.ViCAR.Display.extract ctx (← localExpr `n) (← localExpr `m)
      (← localExpr `f)
    check (view.source.size == 1 && view.target.size == 1 &&
      view.source[0]!.bundle && view.target[0]!.bundle && view.permutation.isEmpty)
      "Symbolic ZX widths were assigned invented physical wire counts"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

/-- Visible symbolic addition retains the selected tensor's two ordered bundles. -/
example (n m : Nat) (f : ZX (n + m) (n + m)) : f = f := by
  run_tac
    let selected ← Lean.Meta.mkAppM ``monoidal #[Lean.mkConst ``Mode.exact]
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let scene ← _root_.ViCAR.Display.sceneFromMorphism ctx (← localExpr `f)
    check (scene.status == "ok" && scene.selected.get!.source.size == 2 &&
      scene.selected.get!.target.size == 2 &&
      scene.selected.get!.source.all (·.bundle) && scene.selected.get!.target.all (·.bundle))
      "Visible symbolic register tensor boundaries collapsed into a guessed wire"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

/-- Explicit exact and projective contexts preserve their own equation labels. -/
example (f : ZX 1 2) : (data .exact).Rel f f ∧ (data .projective).Rel f f := by
  run_tac
    let type ← Lean.Elab.Tactic.getMainTarget
    let equations := type.getAppArgs
    for (mode, label, equation) in
        [(Lean.mkConst ``Mode.exact, "Exact ZX", equations[0]!),
         (Lean.mkConst ``Mode.projective, "Projective ZX", equations[1]!)] do
      let selected ← Lean.Meta.mkAppM ``monoidal #[mode]
      let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
      let scene ← _root_.ViCAR.Display.sceneFromGoal (some ctx) equation
      check (scene.status == "ok" && scene.relationLabel == label &&
        scene.lhs.get!.source.size == 1 && scene.lhs.get!.target.size == 2)
        (s!"The selected ZX relation or rectangular endpoints changed: {(Lean.toJson scene).compress}")
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ⟨ZX.Exact.refl _, ZX.Proportional.refl _⟩))

/-- A selected arrow uses its actual hom boundaries; objects are not selected arrows. -/
example (f : ZX 1 2) : f = f := by
  run_tac
    let selected ← Lean.Meta.mkAppM ``monoidal #[Lean.mkConst ``Mode.exact]
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let scene ← _root_.ViCAR.Display.sceneFromMorphism ctx (← localExpr `f)
    let invalid ← _root_.ViCAR.Display.sceneFromMorphism ctx (Lean.mkNatLit 1)
    check (scene.status == "ok" && scene.selected.isSome &&
      scene.selected.get!.source.size == 1 && scene.selected.get!.target.size == 2 &&
      invalid.status == "unsupported" && !invalid.message.isEmpty)
      ("Selected morphisms lost their boundaries or accepted an ordinary object: " ++
        (Lean.toJson scene).compress ++ "; " ++ (Lean.toJson invalid).compress)
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

/-- Arithmetic boundary transports retain their actual endpoints as a labelled atom. -/
example (n m p q : Nat) (f : ZX n m) (hn : n = p) (hm : m = q) :
    f.cast hn hm = f.cast hn hm := by
  run_tac
    let selected ← Lean.Meta.mkAppM ``monoidal #[Lean.mkConst ``Mode.exact]
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let some (_, e, _) := (← Lean.Elab.Tactic.getMainTarget).eq? |
      throwError "The transport regression is not an equation"
    let scene ← _root_.ViCAR.Display.sceneFromMorphism ctx e
    check (scene.status == "ok" && scene.selected.get!.kind == "atom" &&
      scene.selected.get!.atomKind == "transport" && scene.selected.get!.children.isEmpty &&
      scene.selected.get!.source.size == 1 && scene.selected.get!.target.size == 1)
      "An explicit boundary transport was confused with an opaque definition or erased"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

/-- Adjoint reverses the actual rectangular boundary while remaining an explicit atom. -/
example (f : ZX 1 2) : f.adjoint = f.adjoint := by
  run_tac
    let selected ← Lean.Meta.mkAppM ``monoidal #[Lean.mkConst ``Mode.exact]
    let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
    let some (_, e, _) := (← Lean.Elab.Tactic.getMainTarget).eq? |
      throwError "The adjoint regression is not an equation"
    let scene ← _root_.ViCAR.Display.sceneFromMorphism ctx e
    check (scene.status == "ok" && scene.selected.get!.atomKind == "dagger" &&
      scene.selected.get!.source.size == 2 && scene.selected.get!.target.size == 1 &&
      scene.selected.get!.permutation.isEmpty)
      "A rectangular adjoint retained the original direction or invented internal wiring"
    Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))

end ZX

/-- Real elaborated ZX extraction fixtures for independent renderer topology checks.

`scripts/vicar/ExportDisplayFixtures.lean` serializes this result. Importing this
module writes no files.
-/
meta def exportFixtures : Lean.MetaM (Array Lean.Json) := do
  let selected ← Lean.Meta.mkAppM ``monoidal #[Lean.mkConst ``Mode.exact]
  let ctx ← _root_.ViCAR.Tactic.Diagram.Context.ofMonoidal selected
  let wires := fun n => Lean.Meta.mkAppM ``ZX.wires #[Lean.mkNatLit n]
  let rectangle := Lean.mkConst ``rectangular
  let pair ← Lean.Meta.mkAppM ``ZX.stack #[rectangle, rectangle]
  let sequence ← Lean.Meta.mkAppM ``ZX.compose #[rectangle, ← wires 2]
  let swap ← Lean.Meta.mkAppM ``ZX.blockSwap #[Lean.mkNatLit 1, Lean.mkNatLit 2]
  let reverseSwap ← Lean.Meta.mkAppM ``ZX.blockSwap #[Lean.mkNatLit 2, Lean.mkNatLit 1]
  let large ← Lean.Meta.mkAppM ``ZX.stack #[← wires 16, ← wires 17]
  let scalar := Lean.mkConst ``nullary
  let fixtures := #[
    ("rectangular", rectangle),
    ("identity-zero", ← wires 0),
    ("identity-three", ← wires 3),
    ("tensor-rectangles", pair),
    ("sequence-rectangle", sequence),
    ("braid-one-two", swap),
    ("braid-two-one", reverseSwap),
    ("large-tensor", large),
    ("nullary-scalar", scalar)]
  let closed ← fixtures.mapM fun (name, e) => do
    let scene ← _root_.ViCAR.Display.sceneFromMorphism ctx e
    let some view := scene.selected |
      throwError "Fixture {name} could not determine its actual hom boundaries: {scene.message}"
    if name == "braid-one-two" then
      check (view.permutation == #[1, 2, 0]) "Raw ZX block swap routing changed"
    if name == "braid-two-one" then
      check (view.permutation == #[2, 0, 1]) "Reverse raw ZX block swap routing changed"
    return Lean.Json.mkObj [("name", Lean.toJson name), ("diagram", view.toJson)]
  Lean.Meta.withLocalDeclD `n (Lean.mkConst ``Nat) fun n =>
    Lean.Meta.withLocalDeclD `m (Lean.mkConst ``Nat) fun m => do
      let hom ← Lean.Meta.mkAppM ``ZX #[n, m]
      Lean.Meta.withLocalDeclD `f hom fun f => do
        let view ← _root_.ViCAR.Display.extract ctx n m f
        return closed.push <| Lean.Json.mkObj
          [("name", Lean.toJson ("symbolic-register" : String)), ("diagram", view.toJson)]

end Tests.ViCAR.Display
