/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Frontend.Program

/-! # Resource-name renaming

Changing live names by an injective function preserves resource typing and physical semantics.
-/

@[expose] public section

namespace LeanQWIRE.Frontend

/-- Rename resource identities without changing their classical/quantum kind. -/
def Binding.rename (f : Nat → Nat) (x : Binding) : Binding := ⟨f x.name, x.kind⟩

/-- Rename all resource identities in their existing tensor order. -/
def Ctx.rename (f : Nat → Nat) (Γ : Ctx) : Ctx := Γ.map (Binding.rename f)

@[simp] theorem Ctx.rename_nil (f : Nat → Nat) : Ctx.rename f [] = [] := rfl
@[simp] theorem Ctx.rename_cons (f : Nat → Nat) (x : Binding) (Γ : Ctx) :
    Ctx.rename f (x :: Γ) = x.rename f :: Γ.rename f := rfl
@[simp] theorem Ctx.rename_append (f : Nat → Nat) (Γ Δ : Ctx) :
    Ctx.rename f (Γ ++ Δ) = Γ.rename f ++ Δ.rename f := List.map_append

/-- Resource names do not contribute to the physical wire shape. -/
@[simp] theorem Ctx.shape_rename (f : Nat → Nat) (Γ : Ctx) :
    (Γ.rename f).shape = Γ.shape := by
  induction Γ with
  | nil => rfl
  | cons x Γ ih => simp only [rename_cons, Ctx.shape, Binding.rename, ih]

@[simp] theorem Ctx.shape_mapRename (f : Nat → Nat) (Γ : Ctx) :
    Ctx.shape (Γ.map (Binding.rename f)) = Γ.shape := Ctx.shape_rename f Γ

/-- Injectivity prevents distinct live names from becoming aliases. -/
theorem Ctx.Linear.rename {Γ : Ctx} (hΓ : Γ.Linear) (f : Nat → Nat)
    (hf : Function.Injective f) : (Γ.rename f).Linear := by
  simpa only [Ctx.Linear, Ctx.rename, List.map_map, Binding.rename, Function.comp_def]
    using hΓ.map hf

/-- Renaming preserves the exact resources selected by a pattern. -/
def Pat.rename (f : Nat → Nat) : {Γ : Ctx} → {w : Wire} → Pat Γ w → Pat (Γ.rename f) w
  | _, _, .unit => .unit
  | _, _, .bit x => .bit (f x)
  | _, _, .qubit x => .qubit (f x)
  | _, _, .pair p q => by
    simpa only [Ctx.rename_append] using Pat.pair (p.rename f) (q.rename f)

/-- Renaming preserves routing, including all resource kinds and exchanges. -/
def Routing.rename (f : Nat → Nat) : {Γ Δ : Ctx} → Routing Γ Δ →
    Routing (Γ.rename f) (Δ.rename f)
  | _, _, .refl Γ => .refl _
  | _, _, .cons x r => .cons (x.rename f) (r.rename f)
  | _, _, .swap x y Γ => .swap (x.rename f) (y.rename f) (Γ.rename f)
  | _, _, .trans r s => (r.rename f).trans (s.rename f)

/-- Checked patterns remain linear after an injective renaming. -/
def LinearPat.rename (f : Nat → Nat) (hf : Function.Injective f) {Γ w}
    (p : LinearPat Γ w) : LinearPat (Γ.rename f) w :=
  ⟨p.pattern.rename f, p.linear.rename f hf⟩

private theorem heq_apply_eq {α : Sort*} {β : α → Sort*}
    (g : (a : α) → β a) {a b : α} (h : a = b) : HEq (g a) (g b) := by
  cases h
  rfl

/-- Context reassociation depends on wire kinds and order, never on resource names. -/
theorem Ctx.appendIso_rename (f : Nat → Nat) (Γ Δ : Ctx) :
    HEq (Ctx.appendIso (Γ.rename f) (Δ.rename f)) (Ctx.appendIso Γ Δ) := by
  induction Γ with
  | nil => exact heq_apply_eq (fun w => (WireIso.unitLeft w).symm) (Ctx.shape_rename f Δ)
  | cons x Γ ih =>
    simp only [Ctx.rename_cons, Ctx.appendIso]
    congr 1 <;> simp only [← Ctx.rename_append, Ctx.shape_rename, Ctx.shape, Binding.rename]
    · congr 1 <;> simp only [← Ctx.rename_append, Ctx.shape_rename]
    · exact heq_apply_eq (fun bc : Wire × Wire =>
        (WireIso.assoc x.kind.wire bc.1 bc.2).symm)
        (congrArg₂ Prod.mk (Ctx.shape_rename f Γ) (Ctx.shape_rename f Δ))

private theorem Pat.iso_mpr {Γ Δ : Ctx} {w : Wire} (h : Γ = Δ)
    (k : Pat Δ w = Pat Γ w) (p : Pat Γ w) : HEq ((Eq.mpr k p).iso) p.iso := by
  cases h
  rfl

/-- Renaming does not alter the physical layout of a pattern. -/
theorem Pat.iso_rename (f : Nat → Nat) {Γ w} (p : Pat Γ w) :
    HEq (p.rename f).iso p.iso := by
  induction p with
  | unit | bit | qubit => rfl
  | @pair Γ Δ a b p q ihp ihq =>
    simp only [Pat.rename]
    apply HEq.trans (Pat.iso_mpr (Ctx.rename_append f Γ Δ).symm _ _)
    simp only [Pat.iso]
    congr 1 <;> try simp only [← Ctx.rename_append, Ctx.shape_rename]
    · exact Ctx.appendIso_rename f Γ Δ
    · congr 1 <;> simp only [Ctx.shape_rename]

/-- Renaming routing changes no structural wire operation. -/
theorem Routing.iso_rename (f : Nat → Nat) {Γ Δ} (r : Routing Γ Δ) :
    HEq (r.rename f).iso r.iso := by
  induction r with
  | refl Γ => exact heq_apply_eq WireIso.id (Ctx.shape_rename f Γ)
  | cons x r ih =>
    simp only [Routing.rename, Routing.iso]
    congr 1 <;> simp only [Ctx.shape_mapRename]
  | swap x y Γ =>
    exact heq_apply_eq (fun w =>
      ((WireIso.assoc x.kind.wire y.kind.wire w).symm.trans
        (.tensor (.swap x.kind.wire y.kind.wire) (.id w))).trans
          (.assoc y.kind.wire x.kind.wire w)) (Ctx.shape_rename f Γ)
  | trans r s ihr ihs =>
    simp only [Routing.rename, Routing.iso]
    congr 1 <;> simp only [Ctx.shape_rename]

/-- Rename every live and bound resource in a named program. The host continuation is evaluated
at its stored pattern, exactly as it is in both operational lowering and direct denotation. -/
def Program.rename (f : Nat → Nat) (hf : Function.Injective f) :
    {Γ : Ctx} → {w : Wire} → Program Γ w → Program (Γ.rename f) w
  | _, _, .output p => .output (p.rename f hf)
  | _, _, .embed linear c => .embed (linear.rename f hf)
      (by simpa only [Ctx.shape_rename] using c)
  | _, _, @Program.gate Γ inputs outputs rest a b w linear route input g bound next =>
      .gate (inputs := inputs.rename f) (outputs := outputs.rename f)
        (rest := rest.rename f) (linear.rename f hf)
        (by simpa only [Ctx.rename_append] using route.rename f)
        (input.rename f) g (bound.rename f)
        (fun _ => by simpa only [Ctx.rename_append] using (next bound).rename f hf)
  | _, _, .lift linear name route zero one =>
      .lift (linear.rename f hf) (f name) (route.rename f)
        (zero.rename f hf) (one.rename f hf)

private theorem Routing.iso_mp {Γ Γ' Δ Δ' : Ctx}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (k : Routing Γ Δ = Routing Γ' Δ') (r : Routing Γ Δ) :
    HEq ((Eq.mp k r).iso) r.iso := by
  cases hΓ
  cases hΔ
  rfl

private theorem Program.lower_mp {Γ Δ : Ctx} {w : Wire} (h : Γ = Δ)
    (k : Program Γ w = Program Δ w) (p : Program Γ w) :
    HEq ((Eq.mp k p).lower) p.lower := by
  cases h
  rfl

private theorem iso_trans_heq {a b c a' b' c' : Wire}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {e : WireIso a b} {e' : WireIso a' b'} {g : WireIso b c} {g' : WireIso b' c'}
    (he : HEq e e') (hg : HEq g g') : HEq (e.trans g) (e'.trans g') := by
  cases ha; cases hb; cases hc; cases he; cases hg; rfl

private theorem iso_tensor_heq {a b c d a' b' c' d' : Wire}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {e : WireIso a b} {e' : WireIso a' b'} {g : WireIso c d} {g' : WireIso c' d'}
    (he : HEq e e') (hg : HEq g g') : HEq (e.tensor g) (e'.tensor g') := by
  cases ha; cases hb; cases hc; cases hd; cases he; cases hg; rfl

private theorem iso_symm_heq {a b a' b' : Wire} (ha : a = a') (hb : b = b')
    {e : WireIso a b} {e' : WireIso a' b'} (he : HEq e e') : HEq e.symm e'.symm := by
  cases ha; cases hb; cases he; rfl

private theorem relabel_heq {a b a' b' : Wire} (ha : a = a') (hb : b = b')
    {e : WireIso a b} {e' : WireIso a' b'} (he : HEq e e') :
    HEq (Circuit.relabel e) (Circuit.relabel e') := by
  cases ha; cases hb; cases he; rfl

private theorem seq_heq {a b c a' b' c' : Wire}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {e : Circuit a b} {e' : Circuit a' b'} {g : Circuit b c} {g' : Circuit b' c'}
    (he : HEq e e') (hg : HEq g g') : HEq (e.seq g) (e'.seq g') := by
  cases ha; cases hb; cases hc; cases he; cases hg; rfl

private theorem par_heq {a b c d a' b' c' d' : Wire}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {e : Circuit a b} {e' : Circuit a' b'} {g : Circuit c d} {g' : Circuit c' d'}
    (he : HEq e e') (hg : HEq g g') : HEq (e.par g) (e'.par g') := by
  cases ha; cases hb; cases hc; cases hd; cases he; cases hg; rfl

private theorem lift_heq {a b a' b' : Wire} (ha : a = a') (hb : b = b')
    {e g : Circuit a b} {e' g' : Circuit a' b'} (he : HEq e e') (hg : HEq g g') :
    HEq (e.lift g) (e'.lift g') := by
  cases ha; cases hb; cases he; cases hg; rfl

/-- Alpha-renaming preserves the complete lowered circuit, including all wire routing. -/
theorem Program.lower_rename (f : Nat → Nat) (hf : Function.Injective f)
    {Γ w} (p : Program Γ w) : HEq (p.rename f hf).lower p.lower := by
  induction p with
  | output p =>
    simp only [rename, lower, LinearPat.rename]
    congr 1 <;> try simp only [Ctx.shape_rename]
    exact p.pattern.iso_rename f
  | embed linear c =>
    exact cast_heq _ c
  | @gate Γ inputs outputs rest a b w linear route input g bound next ih =>
    have hroute : HEq
        (by simpa only [Ctx.rename_append] using route.rename f :
          Routing (Γ.rename f) (inputs.rename f ++ rest.rename f)).iso route.iso :=
      (Routing.iso_mp rfl (Ctx.rename_append f inputs rest) _ _).trans (route.iso_rename f)
    have hr : HEq
        (inputIso (by simpa only [Ctx.rename_append] using route.rename f)
          (input.rename f)) (inputIso route input) := by
      simp only [inputIso]
      exact iso_trans_heq (by simp) (by simp) (by simp)
        (iso_trans_heq (by simp) (by simp [← Ctx.rename_append]) (by simp)
          hroute (Ctx.appendIso_rename f inputs rest))
        (iso_tensor_heq (by simp) rfl (by simp) (by simp)
          (input.iso_rename f) (heq_apply_eq WireIso.id (Ctx.shape_rename f rest)))
    have ho : HEq (outputIso (rest := rest.rename f) (bound.rename f))
        (outputIso (rest := rest) bound) := by
      simp only [outputIso]
      exact iso_trans_heq (by simp) (by simp) (by simp [← Ctx.rename_append])
        (iso_tensor_heq rfl (by simp) (by simp) (by simp)
          (iso_symm_heq (by simp) rfl (bound.iso_rename f))
          (heq_apply_eq WireIso.id (Ctx.shape_rename f rest)))
        (iso_symm_heq (by simp [← Ctx.rename_append]) (by simp)
          (Ctx.appendIso_rename f outputs rest))
    have hn : HEq
        (by simpa only [Ctx.rename_append] using (next bound).rename f hf :
          Program (outputs.rename f ++ rest.rename f) w).lower (next bound).lower :=
      (Program.lower_mp (Ctx.rename_append f outputs rest) _ _).trans (ih bound)
    simp only [rename, lower]
    exact seq_heq (by simp) (by simp) rfl
      (relabel_heq (by simp) (by simp) hr)
      (seq_heq (by simp) (by simp) rfl
        (par_heq rfl rfl (by simp) (by simp) HEq.rfl
          (heq_apply_eq Circuit.id (Ctx.shape_rename f rest)))
        (seq_heq (by simp) (by simp [← Ctx.rename_append]) rfl
          (relabel_heq (by simp) (by simp [← Ctx.rename_append]) ho) hn))
  | @lift Γ rest w linear name route zero one ihzero ihone =>
    simp only [rename, lower]
    exact seq_heq (by simp) (by simp) rfl
      (relabel_heq (by simp) (Ctx.shape_rename f _) (route.iso_rename f))
      (lift_heq (by simp) rfl ihzero ihone)

private theorem denote_heq {a b a' b' : Wire} (ha : a = a') (hb : b = b')
    {c : Circuit a b} {d : Circuit a' b'} (h : HEq c d) (mode : Mode) :
    HEq (c.denote mode) (d.denote mode) := by
  cases ha; cases hb; cases h; rfl

/-- The physical input bases before and after renaming agree by the name-erasure theorem. -/
def Ctx.renameBasis (f : Nat → Nat) (Γ : Ctx) :
    (Γ.rename f).shape.Basis ≃ Γ.shape.Basis :=
  Equiv.cast (congrArg Wire.Basis (Ctx.shape_rename f Γ))

private theorem matrixMap_transport {a a' b : Wire} (ha : a = a')
    {M : MatrixMap a.Basis b.Basis ℂ} {N : MatrixMap a'.Basis b.Basis ℂ} (h : HEq M N) :
    M = N.comp (MatrixMap.submatrix ℂ (Equiv.cast (congrArg Wire.Basis ha)).symm) := by
  cases ha
  simpa only [Equiv.cast_refl, Equiv.refl_symm, Equiv.coe_refl, MatrixMap.submatrix_id,
    LinearMap.comp_id] using eq_of_heq h

/-- Injective alpha-renaming preserves both assertion interpretations on every input matrix.
The input reindexing is only transport along the proved equality of name-free wire shapes. -/
theorem Program.denote_rename (f : Nat → Nat) (hf : Function.Injective f)
    {Γ w} (p : Program Γ w) (mode : Mode) :
    (p.rename f hf).denote mode =
      (p.denote mode).comp (MatrixMap.submatrix ℂ (Ctx.renameBasis f Γ).symm) := by
  apply matrixMap_transport (Ctx.shape_rename f Γ)
  simpa only [Program.denote_lower] using
    denote_heq (Ctx.shape_rename f Γ) rfl (p.lower_rename f hf) mode

/-- Rename a concrete box instantiation. Its original host body is evaluated at its chosen input
pattern, as in `unbox`; this does not assume naturality of arbitrary Lean host functions. -/
def Box.rename (f : Nat → Nat) (hf : Function.Injective f) {a b} (box : Box a b) :
    Box a b where
  inputContext := box.inputContext.rename f
  input := box.input.rename f hf
  body := fun _ => (box.body box.input.pattern).rename f hf

/-- Renaming a boxed program leaves its entire instantiated core circuit unchanged. -/
theorem Box.unbox_rename (f : Nat → Nat) (hf : Function.Injective f)
    {a b} (box : Box a b) : (box.rename f hf).unbox = box.unbox := by
  apply eq_of_heq
  exact seq_heq rfl (Ctx.shape_rename f _) rfl
    (relabel_heq rfl (Ctx.shape_rename f _)
      (iso_symm_heq (Ctx.shape_rename f _) rfl (box.input.pattern.iso_rename f)))
    ((box.body box.input.pattern).lower_rename f hf)

/-- Names of a concrete boxed circuit have no effect on its quantum channel. -/
theorem Box.denote_rename (f : Nat → Nat) (hf : Function.Injective f)
    {a b} (box : Box a b) (mode : Mode) :
    (box.rename f hf).denote mode = box.denote mode := by
  rw [← Box.denote_unbox, ← Box.denote_unbox, Box.unbox_rename]

end LeanQWIRE.Frontend
