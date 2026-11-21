/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Frontend.Pattern

/-! # Resource-checked named QWIRE programs

The continuation of `gate` is a Lean function on its bound output pattern. Context indices and
linearity certificates enforce exact use of all live resources. The lowering pass explicitly
routes selected inputs, retains the untouched context, and installs the bound output resources.
-/

@[expose] public section

namespace LeanQWIRE.Frontend

/-- A named circuit with checked linear contexts and host-language gate continuations. -/
inductive Program : Ctx → Wire → Type where
  | output {Γ w} (p : LinearPat Γ w) : Program Γ w
  | embed {Γ w} (linear : Γ.Linear) (c : Circuit (Ctx.shape Γ) w) : Program Γ w
  | gate {Γ inputs outputs rest a b w}
      (linear : Γ.Linear) (route : Routing Γ (inputs ++ rest))
      (input : Pat inputs a) (g : Gate a b) (bound : Pat outputs b)
      (next : Pat outputs b → Program (outputs ++ rest) w) : Program Γ w
  | lift {Γ rest w} (linear : Γ.Linear) (name : Nat)
      (route : Routing Γ (⟨name, .bit⟩ :: rest))
      (zero one : Program rest w) : Program Γ w

/-- Every construct certifies uniqueness of all live names at its entry point. -/
theorem Program.linear {Γ w} (p : Program Γ w) : Γ.Linear := by
  cases p with
  | output p => exact p.linear
  | embed linear => exact linear
  | gate linear => exact linear
  | lift linear => exact linear

/-- A gate's newly bound names are fresh relative to the resources retained across the gate. -/
theorem Program.bound_linear {outputs rest b w} (bound : Pat outputs b)
    (next : Pat outputs b → Program (outputs ++ rest) w) :
    (outputs ++ rest).Linear := (next bound).linear

/-- A gate cannot bind a name still held by its untouched context. -/
theorem Program.bound_fresh {outputs rest b w} (bound : Pat outputs b)
    (next : Pat outputs b → Program (outputs ++ rest) w) :
    ∀ name ∈ outputs.map Binding.name, name ∉ rest.map Binding.name := by
  have h : ((outputs.map Binding.name) ++ rest.map Binding.name).Nodup := by
    simpa only [Ctx.Linear, List.map_append] using (next bound).linear
  intro name hout hrest
  exact (List.nodup_append.mp h).2.2 name hout name hrest rfl

/-- Structural routing used immediately before applying a gate. -/
def inputIso {Γ inputs rest a} (r : Routing Γ (inputs ++ rest)) (p : Pat inputs a) :
    WireIso (Ctx.shape Γ) (.tensor a (Ctx.shape rest)) :=
  (r.iso.trans (Ctx.appendIso inputs rest)).trans (.tensor p.iso (.id _))

/-- Structural routing that installs a bound output pattern beside retained resources. -/
def outputIso {outputs rest b} (p : Pat outputs b) :
    WireIso (.tensor b (Ctx.shape rest)) (Ctx.shape (outputs ++ rest)) :=
  (WireIso.tensor p.iso.symm (.id _)).trans (Ctx.appendIso outputs rest).symm

/-- Lower a named program to the typed block core, inserting only structural wiring. -/
def Program.lower : {Γ : Ctx} → {w : Wire} → Program Γ w → Circuit (Ctx.shape Γ) w
  | _, _, .output p => .relabel p.pattern.iso
  | _, _, .embed _ c => c
  | _, _, @Program.gate Γ _inputs _outputs rest _a _b w _ route input g bound next =>
    .seq (.relabel (inputIso route input))
      (.seq (.par (.gate g) (.id _))
        (.seq (.relabel (outputIso (rest := rest) bound)) (next bound).lower))
  | _, _, .lift _ _ route zero one =>
    .seq (.relabel route.iso) (.lift zero.lower one.lower)

/-- Direct matrix semantics of a named program, independently of the block syntax. -/
noncomputable def Program.denote (mode : Mode) : {Γ : Ctx} → {w : Wire} → Program Γ w →
    MatrixMap (Ctx.shape Γ).Basis w.Basis ℂ
  | _, _, .output p => MatrixMap.submatrix ℂ p.pattern.iso.basis.symm
  | _, _, .embed _ c => c.denote mode
  | _, _, @Program.gate Γ _inputs _outputs rest _a _b w _ route input g bound next =>
    (((next bound).denote mode).comp
        (MatrixMap.submatrix ℂ (outputIso (rest := rest) bound).basis.symm)).comp
      ((g.denote mode).kron LinearMap.id) |>.comp
        (MatrixMap.submatrix ℂ (inputIso route input).basis.symm)
  | _, _, .lift _ _ route zero one =>
    (((zero.denote mode).comp (MatrixMap.submatrix ℂ (fun x => (false, x)))) +
      ((one.denote mode).comp (MatrixMap.submatrix ℂ (fun x => (true, x))))).comp
        (MatrixMap.submatrix ℂ route.iso.basis.symm)

/-- Lowering preserves both safe and assertion-based denotations on arbitrary input matrices. -/
@[simp]
theorem Program.denote_lower (mode : Mode) {Γ w} (p : Program Γ w) :
    p.lower.denote mode = p.denote mode := by
  induction p with
  | output p => rfl
  | embed linear c => rfl
  | gate linear route input g bound next ih =>
    simp only [Program.lower, Circuit.denote, Program.denote, ih, LinearMap.comp_assoc]
  | lift linear name route zero one ihzero ihone =>
    simp only [Program.lower, Circuit.denote, Program.denote, ihzero, ihone]

/-- Assertion-free named programs may branch, but may not contain ancilla assertions. -/
def Program.AssertionFree : {Γ : Ctx} → {w : Wire} → Program Γ w → Prop
  | _, _, .output _ => True
  | _, _, .embed _ c => c.AssertionFree
  | _, _, .gate _ _ _ g bound next => g.AssertionFree ∧ (next bound).AssertionFree
  | _, _, .lift _ _ _ zero one => zero.AssertionFree ∧ one.AssertionFree

/-- Resource routing adds no assertions. -/
theorem Program.assertionFree_lower {Γ w} (p : Program Γ w) :
    p.lower.AssertionFree ↔ p.AssertionFree := by
  induction p with
  | output p => rfl
  | embed linear c => rfl
  | gate linear route input g bound next ih =>
    simp only [Program.lower, Circuit.AssertionFree, Program.AssertionFree, ih,
      true_and, and_true]
  | lift linear name route zero one ihzero ihone =>
    simp only [Program.lower, Circuit.AssertionFree, Program.AssertionFree, ihzero, ihone,
      true_and]

/-- A closed reusable circuit with a chosen named input pattern. The body is a host function
of that pattern, mirroring QWIRE's box binder. -/
structure Box (a b : Wire) where
  inputContext : Ctx
  input : LinearPat inputContext a
  body : Pat inputContext a → Program inputContext b

/-- Instantiate a box and erase its internal input names. -/
def Box.unbox {a b} (box : Box a b) : Circuit a b :=
  .seq (.relabel box.input.pattern.iso.symm) (box.body box.input.pattern).lower

/-- Direct denotation of a reusable boxed circuit. -/
noncomputable def Box.denote (mode : Mode) {a b} (box : Box a b) :
    MatrixMap a.Basis b.Basis ℂ :=
  ((box.body box.input.pattern).denote mode).comp
    (MatrixMap.submatrix ℂ box.input.pattern.iso.basis)

/-- Box instantiation agrees with direct host-binder semantics. -/
@[simp]
theorem Box.denote_unbox (mode : Mode) {a b} (box : Box a b) :
    box.unbox.denote mode = box.denote mode := by
  simp only [Box.unbox, Circuit.denote, Program.denote_lower, Box.denote, WireIso.basis]
  rfl

/-- Embed a typed core circuit as a hygienic named box with a chosen checked input pattern. -/
def Box.ofCircuit {Γ a b} (input : LinearPat Γ a) (c : Circuit a b) : Box a b where
  inputContext := Γ
  input := input
  body := fun pin => .embed input.linear (.seq (.relabel pin.iso) c)

/-- Embedding a core circuit preserves its full matrix semantics. -/
@[simp]
theorem Box.denote_ofCircuit (mode : Mode) {Γ a b} (input : LinearPat Γ a)
    (c : Circuit a b) : (Box.ofCircuit input c).denote mode = c.denote mode := by
  ext ρ i j
  simp only [Box.denote, Box.ofCircuit, Program.denote, Circuit.denote, LinearMap.comp_apply]
  change c.denote mode (MatrixMap.submatrix ℂ input.pattern.iso.basis.symm
    (MatrixMap.submatrix ℂ input.pattern.iso.basis ρ)) i j = _
  have hρ : MatrixMap.submatrix ℂ input.pattern.iso.basis.symm
      (MatrixMap.submatrix ℂ input.pattern.iso.basis ρ) = ρ := by
    ext x y
    simp [MatrixMap.submatrix]
  rw [hρ]

/-- Compose reusable boxes; all internal names remain locally scoped to their original boxes. -/
def Box.comp {a b c} (left : Box a b) (right : Box b c) : Box a c :=
  Box.ofCircuit left.input (.seq left.unbox right.unbox)

/-- Box composition implements semantic sequential composition. -/
@[simp]
theorem Box.denote_comp (mode : Mode) {a b c} (left : Box a b) (right : Box b c) :
    (left.comp right).denote mode = (right.denote mode).comp (left.denote mode) := by
  simp only [Box.comp, Box.denote_ofCircuit, Circuit.denote, Box.denote_unbox]

/-- Substitute a reusable boxed circuit into a selected part of a live named context. -/
def Box.apply {Γ inputs outputs rest a b w} (box : Box a b)
    (linear : Γ.Linear) (route : Routing Γ (inputs ++ rest)) (input : Pat inputs a)
    (bound : Pat outputs b) (next : Pat outputs b → Program (outputs ++ rest) w) : Program Γ w :=
  .embed linear <|
    .seq (.relabel (inputIso route input))
      (.seq (.par box.unbox (.id _))
        (.seq (.relabel (outputIso (rest := rest) bound)) (next bound).lower))

/-- Box substitution has the same resource interface and branch-independent routing as a gate. -/
theorem Box.denote_apply (mode : Mode) {Γ inputs outputs rest a b w} (box : Box a b)
    (linear : Γ.Linear) (route : Routing Γ (inputs ++ rest)) (input : Pat inputs a)
    (bound : Pat outputs b) (next : Pat outputs b → Program (outputs ++ rest) w) :
    (box.apply linear route input bound next).denote mode =
      ((((next bound).denote mode).comp
        (MatrixMap.submatrix ℂ (outputIso (rest := rest) bound).basis.symm)).comp
        ((box.denote mode).kron LinearMap.id)).comp
          (MatrixMap.submatrix ℂ (inputIso route input).basis.symm) := by
  simp only [Box.apply, Program.denote, Circuit.denote, Program.denote_lower,
    Box.denote_unbox, LinearMap.comp_assoc]

end LeanQWIRE.Frontend
