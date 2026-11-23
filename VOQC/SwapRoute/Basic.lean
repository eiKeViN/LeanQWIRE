/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingValidation.Basic

/-! # Executable SWAP routing with exact evolving-layout semantics

A path moves the first operand until the last path edge remains. Paths of fewer than two nodes,
repeated adjacent positions, rejected paths and failed path-finder calls produce no routed result.
The physical output and the final logical-to-physical layout are both returned.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false
variable {U : Type}

/-- Convert all but the last edge of a path to physical SWAPs, tracking every layout change. -/
def pathToSwaps {n : Nat} : List (Fin n) → Layout n → Option (Mapped U n)
  | [a,b],lay => if a ≠ b then some ⟨[],lay⟩ else none
  | a::b::c::rest,lay =>
      if h : a ≠ b then do
        let r ← pathToSwaps (b::c::rest) (Layout.swapPhysical lay a b)
        pure ⟨MapGate.swap a b h :: r.gates,r.layout⟩
      else none
  | _,_ => none

theorem pathToSwaps_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (p : List (Fin n)) (lay : Layout n) (r : Mapped U n)
    (h : pathToSwaps p lay = some r) :
    r.gates.matrix eval * Layout.matrix lay = Layout.matrix r.layout := by
  induction p generalizing lay r with
  | nil => simp [pathToSwaps] at h
  | cons a tail ih =>
    cases tail with
    | nil => simp [pathToSwaps] at h
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [pathToSwaps] at h
        split_ifs at h with hab
        · cases h
          simp
      | cons c rest =>
        simp only [pathToSwaps] at h
        split_ifs at h with hab
        · cases hr : pathToSwaps (U := U) (b::c::rest) (Layout.swapPhysical lay a b) with
          | none => simp [hr,Option.bind_eq_bind] at h
          | some t =>
            simp only [hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
            cases h
            simpa only [MapCircuit.matrix_cons,MapGate.matrix,
              Layout.matrix_swapPhysical,mul_assoc] using ih _ _ hr

/-- Route one two-wire instruction after executing a client-supplied, independently checked path. -/
def routePair {n : Nat} (findPath : Fin n → Fin n → Option (List (Fin n)))
    (checkPath : Fin n → Fin n → List (Fin n) → Bool)
    (a b : Fin n) (g : MapGate U n) (lay : Layout n) : Option (Mapped U n) := do
  let p ← findPath (lay a) (lay b)
  if checkPath (lay a) (lay b) p then do
    let r ← pathToSwaps p lay
    pure ⟨r.gates ++ [g.map r.layout],r.layout⟩
  else none

theorem routePair_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (checkPath : Fin n → Fin n → List (Fin n) → Bool)
    (a b : Fin n) (g : MapGate U n) (lay : Layout n) (out : Mapped U n)
    (h : routePair findPath checkPath a b g lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout * g.matrix eval := by
  unfold routePair at h
  cases hp : findPath (lay a) (lay b) with
  | none => simp [hp,Option.bind_eq_bind] at h
  | some p =>
    simp only [hp,Option.bind_eq_bind,Option.bind_some] at h
    split_ifs at h with hc
    · cases hr : pathToSwaps (U := U) p lay with
      | none => simp [hr] at h
      | some r =>
        simp only [hr,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        cases h
        simp only [MapCircuit.matrix_append,MapCircuit.matrix_cons,
          MapCircuit.matrix_nil,one_mul]
        rw [mul_assoc,pathToSwaps_sound eval p lay r hr,MapGate.map_frame]

def routeGate {n : Nat} (findPath : Fin n → Fin n → Option (List (Fin n)))
    (checkPath : Fin n → Fin n → List (Fin n) → Bool)
    (g : MapGate U n) (lay : Layout n) : Option (Mapped U n) :=
  match g with
  | .single _ _ => some ⟨[g.map lay],lay⟩
  | .cx a b _ | .swap a b _ => routePair findPath checkPath a b g lay

theorem routeGate_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (checkPath : Fin n → Fin n → List (Fin n) → Bool)
    (g : MapGate U n) (lay : Layout n) (out : Mapped U n)
    (h : routeGate findPath checkPath g lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout * g.matrix eval := by
  cases g with
  | single u q =>
    simp only [routeGate,Option.some.injEq] at h
    cases h
    simp only [MapCircuit.matrix_cons,MapCircuit.matrix_nil,one_mul]
    exact MapGate.map_frame eval lay _
  | cx a b hab => exact routePair_sound eval findPath checkPath a b _ lay out h
  | swap a b hab => exact routePair_sound eval findPath checkPath a b _ lay out h

/-- Route the concrete instruction list in order, feeding each returned layout into the next step. -/
def swapRouteUsing {n : Nat} (findPath : Fin n → Fin n → Option (List (Fin n)))
    (checkPath : Fin n → Fin n → List (Fin n) → Bool) :
    MapCircuit U n → Layout n → Option (Mapped U n)
  | [],lay => some ⟨[],lay⟩
  | g::tail,lay => do
      let r ← routeGate findPath checkPath g lay
      let t ← swapRouteUsing findPath checkPath tail r.layout
      pure ⟨r.gates++t.gates,t.layout⟩

/-- Exact full-register routing contract, without any basis-state or initialization restriction. -/
theorem swapRouteUsing_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (checkPath : Fin n → Fin n → List (Fin n) → Bool)
    (input : MapCircuit U n) (lay : Layout n) (out : Mapped U n)
    (h : swapRouteUsing findPath checkPath input lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout * input.matrix eval := by
  induction input generalizing lay out with
  | nil => simp only [swapRouteUsing,Option.some.injEq] at h;cases h;simp
  | cons g tail ih =>
    simp only [swapRouteUsing] at h
    cases hr : routeGate findPath checkPath g lay with
    | none => simp [hr,Option.bind_eq_bind] at h
    | some r =>
      simp only [hr,Option.bind_eq_bind,Option.bind_some] at h
      cases ht : swapRouteUsing findPath checkPath tail r.layout with
      | none => simp [ht] at h
      | some t =>
        simp only [ht,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        cases h
        simp only [MapCircuit.matrix_append,MapCircuit.matrix_cons]
        calc
          _ = t.gates.matrix eval * (r.gates.matrix eval * Layout.matrix lay) := by simp only [mul_assoc]
          _ = t.gates.matrix eval * (Layout.matrix r.layout * g.matrix eval) := by
            rw [routeGate_sound eval findPath checkPath g lay r hr]
          _ = _ := by rw [← mul_assoc,ih r.layout t ht];simp only [mul_assoc]

end VOQC
