/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Frontend.Program

/-! # Positional first-order frontend and host-binder elimination

The target syntax contains no host-language circuit functions and no explicit resource names.
Context annotations retain the typing information; variables are positions (`here`/`there`),
patterns contain only their shape, and routing is a program of positional exchanges. This is an
intrinsically typed alternative to QWIRE's extrinsically typed de Bruijn syntax.
-/

@[expose] public section

namespace LeanQWIRE.Frontend

/-- A typed de Bruijn position in the current live context. -/
inductive Ref : Ctx → Atom → Type where
  | here {name kind Γ} : Ref (⟨name, kind⟩ :: Γ) kind
  | there {binding Γ kind} (r : Ref Γ kind) : Ref (binding :: Γ) kind

/-- Zero-based numeric representation of a typed variable. -/
def Ref.index : {Γ : Ctx} → {kind : Atom} → Ref Γ kind → Nat
  | _, _, .here => 0
  | _, _, .there r => r.index + 1

/-- The resource selected by a typed variable. -/
def Ref.binding : {Γ : Ctx} → {kind : Atom} → Ref Γ kind → Binding
  | _, _, @Ref.here name kind _ => ⟨name, kind⟩
  | _, _, .there r => r.binding

/-- Typed positions always point to an existing resource of the required kind. -/
theorem Ref.lookup {Γ kind} (r : Ref Γ kind) : Γ[r.index]? = some r.binding := by
  induction r with
  | here => rfl
  | there r ih => exact ih

/-- No variable changes its resource kind during conversion to a numeric index. -/
theorem Ref.binding_kind {Γ kind} (r : Ref Γ kind) : r.binding.kind = kind := by
  induction r with
  | here => rfl
  | there r ih => exact ih

/-- Operational extraction of a positional reference, preserving the order of every other wire. -/
def Ref.extract : {Γ : Ctx} → {kind : Atom} → (r : Ref Γ kind) →
    Σ rest : Ctx, Routing Γ (r.binding :: rest)
  | _, _, .here => ⟨_, .refl _⟩
  | _, _, @Ref.there binding Γ kind r =>
    let ⟨rest, route⟩ := r.extract
    ⟨binding :: rest, (Routing.cons binding route).trans (.swap binding r.binding rest)⟩

/-- Resources left after consuming one positional variable. -/
def Ref.rest {Γ kind} (r : Ref Γ kind) : Ctx := r.extract.1

/-- Checked wiring that moves a positional variable to a gate's input slot. -/
def Ref.route {Γ kind} (r : Ref Γ kind) : Routing Γ (r.binding :: r.rest) := r.extract.2

/-- Pattern for exactly the resource selected by a positional variable. -/
def Ref.pattern : {Γ : Ctx} → {kind : Atom} → (r : Ref Γ kind) → Pat [r.binding] kind.wire
  | _, _, @Ref.here name .bit _ => .bit name
  | _, _, @Ref.here name .qubit _ => .qubit name
  | _, _, .there r => r.pattern

/-- Checked conversion from a raw numeric index. Bounds and expected resource kind are checked. -/
def Ref.ofIndex : (Γ : Ctx) → (kind : Atom) → Nat → Option (Ref Γ kind)
  | [], _, _ => none
  | binding :: _, kind, 0 =>
    if h : binding.kind = kind then
      some (by rcases binding with ⟨name, actual⟩; cases h; exact .here)
    else none
  | _ :: Γ, kind, n + 1 => (Ref.ofIndex Γ kind n).map Ref.there

/-- Successful numeric lookup returns precisely the requested de Bruijn position. -/
theorem Ref.ofIndex_sound {Γ kind index} (r : Ref Γ kind)
    (h : Ref.ofIndex Γ kind index = some r) : r.index = index := by
  induction Γ generalizing index with
  | nil => simp [Ref.ofIndex] at h
  | cons binding Γ ih =>
    cases index with
    | zero =>
      rcases binding with ⟨name, actual⟩
      by_cases hk : actual = kind
      · subst actual
        simp [Ref.ofIndex] at h
        subst r
        rfl
      · simp [Ref.ofIndex, hk] at h
    | succ n =>
      simp only [Ref.ofIndex] at h
      cases hx : Ref.ofIndex Γ kind n with
      | none => simp [hx] at h
      | some ref =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        subst r
        exact congrArg Nat.succ (ih ref hx)

/-- Every typed reference can be recovered by its numeric index and resource kind. -/
@[simp]
theorem Ref.ofIndex_complete {Γ kind} (r : Ref Γ kind) :
    Ref.ofIndex Γ kind r.index = some r := by
  induction r with
  | here => simp [Ref.ofIndex, Ref.index]
  | there r ih => simp [Ref.ofIndex, Ref.index, ih]

/-- Positional routing. Resource identities occur only in its type annotations. -/
inductive IndexRoute : Ctx → Ctx → Type where
  | refl {Γ} : IndexRoute Γ Γ
  | keep {binding Γ Δ} (r : IndexRoute Γ Δ) :
      IndexRoute (binding :: Γ) (binding :: Δ)
  | swap {x y Γ} : IndexRoute (x :: y :: Γ) (y :: x :: Γ)
  | trans {Γ Δ Θ} (r : IndexRoute Γ Δ) (s : IndexRoute Δ Θ) : IndexRoute Γ Θ

/-- Remove explicit names from a routing witness. -/
def Routing.erase : {Γ Δ : Ctx} → Routing Γ Δ → IndexRoute Γ Δ
  | _, _, .refl _ => .refl
  | _, _, .cons _ r => .keep r.erase
  | _, _, .swap _ _ _ => .swap
  | _, _, .trans r s => .trans r.erase s.erase

/-- Recover the checked named witness from positional routing. -/
def IndexRoute.named : {Γ Δ : Ctx} → IndexRoute Γ Δ → Routing Γ Δ
  | _, _, .refl => .refl _
  | _, _, @IndexRoute.keep binding _ _ r => .cons binding r.named
  | _, _, @IndexRoute.swap x y Γ => .swap x y Γ
  | _, _, .trans r s => .trans r.named s.named

/-- Routing erasure retains the complete structural wiring witness. -/
@[simp]
theorem Routing.named_erase {Γ Δ} (r : Routing Γ Δ) : r.erase.named = r := by
  induction r with
  | refl => rfl
  | cons x r ih => simp only [Routing.erase, IndexRoute.named, ih]
  | swap => rfl
  | trans r s ihr ihs => simp only [Routing.erase, IndexRoute.named, ihr, ihs]

/-- A first-order pattern carries no explicit names. -/
inductive IndexPat : Ctx → Wire → Type where
  | unit : IndexPat [] .unit
  | bit {name} : IndexPat [⟨name, .bit⟩] .bit
  | qubit {name} : IndexPat [⟨name, .qubit⟩] .qubit
  | pair {Γ Δ a b} (p : IndexPat Γ a) (q : IndexPat Δ b) :
      IndexPat (Γ ++ Δ) (.tensor a b)

/-- Erase the names carried by the term representation of a pattern. -/
def Pat.erase : {Γ : Ctx} → {w : Wire} → Pat Γ w → IndexPat Γ w
  | _, _, .unit => .unit
  | _, _, .bit _ => .bit
  | _, _, .qubit _ => .qubit
  | _, _, .pair p q => .pair p.erase q.erase

/-- Restore a named pattern from its context-annotated positional form. -/
def IndexPat.named : {Γ : Ctx} → {w : Wire} → IndexPat Γ w → Pat Γ w
  | _, _, .unit => .unit
  | _, _, @IndexPat.bit name => .bit name
  | _, _, @IndexPat.qubit name => .qubit name
  | _, _, .pair p q => .pair p.named q.named

/-- Pattern erasure preserves the exact input-resource selection. -/
@[simp]
theorem Pat.named_erase {Γ w} (p : Pat Γ w) : p.erase.named = p := by
  induction p with
  | unit => rfl
  | bit => rfl
  | qubit => rfl
  | pair p q ihp ihq => simp only [Pat.erase, IndexPat.named, ihp, ihq]

/-- First-order circuit syntax: every gate has a stored continuation rather than a host function.
Variables are implicit positional resources, and classical branches are explicit children. -/
inductive DBProgram : Ctx → Wire → Type where
  | output {Γ w} (linear : Γ.Linear) (p : IndexPat Γ w) : DBProgram Γ w
  | embed {Γ w} (linear : Γ.Linear) (c : Circuit (Ctx.shape Γ) w) : DBProgram Γ w
  | gate {Γ inputs outputs rest a b w}
      (linear : Γ.Linear) (route : IndexRoute Γ (inputs ++ rest))
      (input : IndexPat inputs a) (g : Gate a b) (bound : IndexPat outputs b)
      (next : DBProgram (outputs ++ rest) w) : DBProgram Γ w
  | lift {Γ rest w name} (linear : Γ.Linear)
      (route : IndexRoute Γ (⟨name, .bit⟩ :: rest))
      (zero one : DBProgram rest w) : DBProgram Γ w

/-- Eliminate all host binders, evaluating each gate continuation at its checked bound pattern. -/
def Program.toDB : {Γ : Ctx} → {w : Wire} → Program Γ w → DBProgram Γ w
  | _, _, .output p => .output p.linear p.pattern.erase
  | _, _, .embed linear c => .embed linear c
  | _, _, .gate linear route input g bound next =>
      .gate linear route.erase input.erase g bound.erase (next bound).toDB
  | _, _, .lift linear _ route zero one =>
      .lift linear route.erase zero.toDB one.toDB

/-- Every first-order program retains its live-resource linearity certificate. -/
theorem DBProgram.linear {Γ w} (p : DBProgram Γ w) : Γ.Linear := by
  cases p with
  | output linear => exact linear
  | embed linear => exact linear
  | gate linear => exact linear
  | lift linear => exact linear

/-- Lower the positional syntax directly to the core. -/
def DBProgram.lower : {Γ : Ctx} → {w : Wire} → DBProgram Γ w → Circuit (Ctx.shape Γ) w
  | _, _, .output _ p => .relabel p.named.iso
  | _, _, .embed _ c => c
  | _, _, @DBProgram.gate Γ _inputs _outputs rest _a _b w _ route input g bound next =>
    .seq (.relabel (inputIso route.named input.named))
      (.seq (.par (.gate g) (.id _))
        (.seq (.relabel (outputIso (rest := rest) bound.named)) next.lower))
  | _, _, .lift _ route zero one =>
    .seq (.relabel route.named.iso) (.lift zero.lower one.lower)

/-- Apply a gate to an actual de Bruijn position, with checked output binding and retained wires.
The position controls routing; it is not merely metadata attached to the target syntax. -/
def DBProgram.gateAt {Γ kind outputs b w} (linear : Γ.Linear) (ref : Ref Γ kind)
    (g : Gate kind.wire b) (bound : IndexPat outputs b)
    (next : DBProgram (outputs ++ ref.rest) w) : DBProgram Γ w :=
  .gate linear ref.route.erase ref.pattern.erase g bound next

/-- Named frontend counterpart of positional gate application. -/
def Program.gateAt {Γ kind outputs b w} (linear : Γ.Linear) (ref : Ref Γ kind)
    (g : Gate kind.wire b) (bound : Pat outputs b)
    (next : Pat outputs b → Program (outputs ++ ref.rest) w) : Program Γ w :=
  .gate linear ref.route ref.pattern g bound next

/-- Numeric gate application checks bounds and resource kind before constructing a program.
The continuation is supplied for each possible checked reference because removing different
positions leaves differently indexed residual contexts. -/
def Program.gateAtIndex {Γ kind outputs b w} (linear : Γ.Linear) (index : Nat)
    (g : Gate kind.wire b) (bound : Pat outputs b)
    (next : (ref : Ref Γ kind) → Pat outputs b → Program (outputs ++ ref.rest) w) :
    Option (Program Γ w) :=
  (Ref.ofIndex Γ kind index).map fun ref => Program.gateAt linear ref g bound (next ref)

/-- Positional gate application is preserved by host-binder elimination. -/
theorem Program.toDB_gateAt {Γ kind outputs b w} (linear : Γ.Linear) (ref : Ref Γ kind)
    (g : Gate kind.wire b) (bound : Pat outputs b)
    (next : Pat outputs b → Program (outputs ++ ref.rest) w) :
    (Program.gateAt linear ref g bound next).toDB =
      DBProgram.gateAt linear ref g bound.erase (next bound).toDB := rfl

/-- Host-binder elimination and direct first-order lowering commute exactly. -/
@[simp]
theorem Program.lower_toDB {Γ w} (p : Program Γ w) : p.toDB.lower = p.lower := by
  induction p with
  | embed linear c => rfl
  | output p => simp only [Program.toDB, DBProgram.lower, Program.lower, Pat.named_erase]
  | gate linear route input g bound next ih =>
    simp only [Program.toDB, DBProgram.lower, Program.lower, Routing.named_erase,
      Pat.named_erase, ih]
  | lift linear name route zero one ihzero ihone =>
    simp only [Program.toDB, DBProgram.lower, Program.lower, Routing.named_erase, ihzero, ihone]

/-- Matrix semantics of the first-order target. -/
noncomputable def DBProgram.denote (mode : Mode) {Γ w} (p : DBProgram Γ w) :
    MatrixMap (Ctx.shape Γ).Basis w.Basis ℂ := p.lower.denote mode

/-- Named host programs and their positional first-order translations have identical semantics
for both assertion modes, on every matrix (including entangled inputs routed across gates). -/
@[simp]
theorem Program.denote_toDB (mode : Mode) {Γ w} (p : Program Γ w) :
    p.toDB.denote mode = p.denote mode := by
  rw [DBProgram.denote, Program.lower_toDB, Program.denote_lower]

end LeanQWIRE.Frontend
