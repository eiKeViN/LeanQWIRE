/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Frontend.DeBruijn
public import LeanQWIRE.Frontend.Fresh
public import LeanQWIRE.Gates.Basic

/-! # Frontend resource and semantic regressions -/

@[expose] public section

namespace LeanQWIRE.Frontend.Regression

/-- Repeated names are rejected even when their resource kinds differ. -/
example : Ctx.checkLinear [⟨3, .bit⟩, ⟨3, .qubit⟩] = false := by decide

/-- A pattern cannot duplicate a live quantum wire. -/
example : (Pat.pair (.qubit 0) (.qubit 0)).check.isSome = false := by decide

/-- A valid reordered context is accepted by executable structural routing. -/
example : (Routing.check [⟨1, .qubit⟩, ⟨4, .bit⟩] [⟨4, .bit⟩, ⟨1, .qubit⟩]).isSome = true :=
  by decide

/-- A missing resource is rejected. -/
example : (Routing.check [⟨1, .qubit⟩] [⟨2, .qubit⟩]).isSome = false := by decide

/-- Resource kinds cannot change through wiring, even when names match. -/
example : (Routing.check [⟨1, .qubit⟩] [⟨1, .bit⟩]).isSome = false := by decide

/-- Unconsumed extra resources are rejected. -/
example : (Routing.check [⟨1, .qubit⟩, ⟨2, .qubit⟩] [⟨1, .qubit⟩]).isSome = false :=
  by decide

/-- Numeric variable lookup checks bounds. -/
example : (Ref.ofIndex [⟨0, .bit⟩] .bit 1).isSome = false := by decide

/-- Numeric variable lookup checks the selected resource kind. -/
example : (Ref.ofIndex [⟨0, .qubit⟩] .bit 0).isSome = false := by decide

abbrev bits : Ctx := [⟨0, .bit⟩, ⟨1, .bit⟩]

/-- Positional reference to the second live wire. -/
def second : Ref bits .bit := .there .here

/-- Extraction of the second wire really exchanges tensor factors. -/
example (a b : Bool) : second.route.iso.basis (a, (b, ())) = (b, (a, ())) := rfl

/-- A gate consumes the second positional bit, binds a fresh output, then returns both resources. -/
def negateSecond : Program bits (.tensor .bit .bit) :=
  Program.gateAt (by decide) second .notBit (.bit 2)
    (fun result => .output ⟨.pair result (.bit 0), by decide⟩)

/-- Binding elimination preserves this positional program's complete channel, in both modes. -/
example (mode : Mode) : negateSecond.toDB.denote mode = negateSecond.denote mode :=
  negateSecond.denote_toDB mode

/-- Both branches of dynamic lifting are independently resource checked. -/
def liftBit : Program [⟨0, .bit⟩, ⟨1, .bit⟩] .bit :=
  .lift (by decide) 0 (.refl _)
    (.output ⟨.bit 1, by decide⟩)
    (.gate (by decide) (.refl _) (.bit 1) .notBit (.bit 2)
      (fun result => .output ⟨result, by decide⟩))

/-- Dynamic lifting and named binding survive translation to first-order syntax. -/
example (mode : Mode) : liftBit.toDB.denote mode = liftBit.denote mode :=
  liftBit.denote_toDB mode

/-- A box may choose arbitrary internal names for its input pattern. -/
noncomputable def hadamard : Box .qubit .qubit :=
  Box.ofCircuit ⟨.qubit 73, by decide⟩ (Gates.circuit Gates.H)

/-- Composing reusable boxes cancels two Hadamards on arbitrary input matrices. -/
theorem hadamard_comp_self (mode : Mode) :
    (hadamard.comp hadamard).denote mode = (Circuit.id .qubit).denote mode := by
  rw [Box.denote_comp]
  simp only [hadamard, Box.denote_ofCircuit]
  exact Gates.hadamard_twice mode

/-- Unit patterns allocate no resources, even inside a tensor. -/
example : ((Pat.allocate (.tensor .unit (.tensor .qubit .bit)) 6).1.map Binding.name) = [6, 7] :=
  by decide

/-- Fresh allocation starts above every existing live name. -/
example : ((Pat.fresh [⟨4, .bit⟩, ⟨9, .qubit⟩] (.tensor .bit .qubit)).context.map
    Binding.name) = [10, 11] := by decide

/-- Fresh binders support complete circuit construction without caller-chosen names. -/
def freshNegation : Box .bit .bit :=
  Box.fresh (fun input pin =>
    Program.gateFresh (rest := []) input.linear
      (by simpa only [List.append_nil] using Routing.refl input.context) pin .notBit
      (fun output bound _linear => by
        simpa only [List.append_nil] using Program.output ⟨bound, output.linear⟩))

/-- Automatically allocated binders preserve both interpretations through unboxing. -/
example (mode : Mode) : freshNegation.unbox.denote mode = freshNegation.denote mode :=
  freshNegation.denote_unbox mode

#print axioms Pat.allocate_linear
#print axioms FreshPat.linear_append
#print axioms Program.denote_lower
#print axioms Program.denote_toDB
#print axioms Box.denote_unbox
#print axioms Box.denote_comp
#print axioms hadamard_comp_self

end LeanQWIRE.Frontend.Regression
