/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Frontend.Program
public import Mathlib.Data.List.Range

/-! # Verified fresh pattern allocation

Patterns are allocated by a counter threaded through their tensor structure. The exact name
sequence is a half-open interval, so allocation is linear, has the expected size, and remains
fresh relative to every retained live resource. This replaces the sparse-hole allocator of
QWIRE with a monotone allocator for this frontend's dense live contexts.
-/

@[expose] public section

namespace LeanQWIRE

/-- Number of atomic live resources in a wire shape; unit allocates no name. -/
def Wire.width : Wire → Nat
  | .unit => 0
  | .bit | .qubit => 1
  | .tensor a b => a.width + b.width

namespace Frontend

/-- Allocate names consecutively, retaining the exact wire-pattern shape. -/
def Pat.allocate : (w : Wire) → Nat → Σ Γ : Ctx, Pat Γ w
  | .unit, _ => ⟨[], .unit⟩
  | .bit, start => ⟨[⟨start, .bit⟩], .bit start⟩
  | .qubit, start => ⟨[⟨start, .qubit⟩], .qubit start⟩
  | .tensor a b, start =>
    let left := allocate a start
    let right := allocate b (start + a.width)
    ⟨left.1 ++ right.1, .pair left.2 right.2⟩

/-- The allocator produces exactly the consecutive names in the requested interval. -/
@[simp]
theorem Pat.allocate_names (w : Wire) (start : Nat) :
    ((Pat.allocate w start).1.map Binding.name) = List.range' start w.width := by
  induction w generalizing start with
  | unit => rfl
  | bit => simp [Pat.allocate, Wire.width]
  | qubit => simp [Pat.allocate, Wire.width]
  | tensor a b iha ihb =>
    simp only [Pat.allocate, Wire.width, List.map_append, iha, ihb]
    simpa only [Nat.one_mul] using (List.range'_append (s := start) (m := a.width) (n := b.width) (step := 1))

/-- Every allocated pattern has exactly one resource per atomic wire. -/
@[simp]
theorem Pat.allocate_length (w : Wire) (start : Nat) :
    (Pat.allocate w start).1.length = w.width := by
  have h := congrArg List.length (Pat.allocate_names w start)
  simpa only [List.length_map, List.length_range'] using h

/-- Fresh allocation never duplicates a name, including across tensor components. -/
theorem Pat.allocate_linear (w : Wire) (start : Nat) : (Pat.allocate w start).1.Linear := by
  unfold Ctx.Linear
  rw [Pat.allocate_names]
  exact List.nodup_range'

/-- Allocated resources lie in the exact half-open interval `[start,start+width)`. -/
theorem Pat.allocate_mem_iff (w : Wire) (start name : Nat) :
    name ∈ (Pat.allocate w start).1.map Binding.name ↔ start ≤ name ∧ name < start + w.width := by
  rw [Pat.allocate_names, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Nat.one_mul]
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨name - start, ?_, ?_⟩ <;> omega

/-- An executable upper bound strictly above every live resource name. -/
def Ctx.nextName : Ctx → Nat
  | [] => 0
  | x :: Γ => max (x.name + 1) (Ctx.nextName Γ)

/-- Every current resource is strictly below the allocator's next counter. -/
theorem Ctx.name_lt_nextName {Γ : Ctx} {name : Nat}
    (h : name ∈ Γ.map Binding.name) : name < Γ.nextName := by
  induction Γ with
  | nil => simp at h
  | cons x Γ ih =>
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · subst name
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hmem) (Nat.le_max_right _ _)

/-- A newly allocated checked pattern with an explicit freshness certificate. -/
structure FreshPat (retained : Ctx) (w : Wire) where
  context : Ctx
  pattern : Pat context w
  linear : context.Linear
  fresh : ∀ name ∈ context.map Binding.name, name ∉ retained.map Binding.name

/-- Allocate a complete pattern above all names in the retained context. -/
def Pat.fresh (retained : Ctx) (w : Wire) : FreshPat retained w where
  context := (Pat.allocate w retained.nextName).1
  pattern := (Pat.allocate w retained.nextName).2
  linear := Pat.allocate_linear w retained.nextName
  fresh := by
    intro name hnew hold
    have hlo := ((Pat.allocate_mem_iff w retained.nextName name).mp hnew).1
    have hhi := Ctx.name_lt_nextName hold
    omega

/-- Extending a linear live context with an allocated pattern preserves linearity. -/
theorem FreshPat.linear_append {Γ w} (p : FreshPat Γ w) (hΓ : Γ.Linear) :
    (p.context ++ Γ).Linear := by
  unfold Ctx.Linear at *
  rw [List.map_append, List.nodup_append]
  refine ⟨p.linear, hΓ, ?_⟩
  intro name hnew old hold heq
  subst old
  exact p.fresh name hnew hold

/-- A checked view of the allocated pattern for APIs taking `LinearPat`. -/
def FreshPat.checked {Γ w} (p : FreshPat Γ w) : LinearPat p.context w :=
  ⟨p.pattern, p.linear⟩

/-- The untouched part of a checked gate context remains linear. -/
theorem Routing.retained_linear {Γ inputs rest} (route : Routing Γ (inputs ++ rest))
    (linear : Γ.Linear) : rest.Linear := by
  have h : (inputs.map Binding.name ++ rest.map Binding.name).Nodup := by
    simpa only [Ctx.Linear, List.map_append] using route.linear_iff.mp linear
  exact (List.nodup_append.mp h).2.1

/-- Freshness relative to retained resources, plus exact input routing, makes gate construction
hygienic without requiring callers to guess unused numeric names. -/
def Program.gateFresh {Γ inputs rest a b w} (linear : Γ.Linear)
    (route : Routing Γ (inputs ++ rest)) (input : Pat inputs a) (g : Gate a b)
    (next : (output : FreshPat rest b) →
      Pat output.context b → (output.context ++ rest).Linear →
        Program (output.context ++ rest) w) : Program Γ w :=
  let output := Pat.fresh rest b
  .gate linear route input g output.pattern
    (fun bound => next output bound (output.linear_append (route.retained_linear linear)))

/-- A closed box can allocate its input binder automatically from an empty live context. -/
def Box.fresh {a b} (body : (input : FreshPat [] a) →
    Pat input.context a → Program input.context b) : Box a b where
  inputContext := (Pat.fresh [] a).context
  input := (Pat.fresh [] a).checked
  body := body (Pat.fresh [] a)

end Frontend
end LeanQWIRE
