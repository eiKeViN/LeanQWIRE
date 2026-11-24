/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Values
public import VQO.OQIMP.Typing

/-! # Source expression evaluation

`none` means that an environment lookup or a store history is unavailable.
`some .error` is the source's explicit array-bounds error. These outcomes are
kept distinct throughout the interpreter and partial evaluator.
-/

@[expose] public section
namespace VQO.OQIMP

def makeValue (size : Nat) (b : BType) (c : Option Bits) : Option Bits := do
  let v ← c
  pure <| match b with
    | .bl => cut v 1
    | .nat => cut v size
    | .fixedP => reverseBits size (cut v size)

def semFactor (size : Nat) (r : Store) : Factor → Option Bits
  | .var x => do let vals ← FMap.find (x, 0) r; vals.head?
  | .num b n => makeValue size b (some n)

def evalVar (smap : QVar → Nat) (size : Nat) (r : Store) : CFac → Option (Value (QVar × Nat))
  | .index x n => do
      let v ← semFactor size r n
      pure <| if bitsToNat v size < smap x then .value (x, bitsToNat v size) else .error
  | .nor (.var x) => some (.value (x, 0))
  | .nor (.num _ _) => none

def semCFac (smap : QVar → Nat) (size : Nat) (r : Store) : CFac → Option (Value Bits)
  | .index x n => do
      let v ← semFactor size r n
      if bitsToNat v size < smap x then
        let l ← FMap.find (x, bitsToNat v size) r
        let val ← l.head?
        pure (.value val)
      else pure .error
  | .nor x => do let v ← semFactor size r x; pure (.value v)

def qvarEqEval (smap : QVar → Nat) (size : Nat) (r : Store) (x y : CFac) :
    Option (Value Bool) := do
  let a ← evalVar smap size r x
  let b ← evalVar smap size r y
  match a, b with
  | .value a, .value b => pure (.value (a == b))
  | _, _ => pure .error

def semCExp (smap : QVar → Nat) (bv : BEnv) (size : Nat) (r : Store) :
    CExp → Option (Value Bool)
  | .lt x y => do
      let t ← typeFactor bv x
      let v₁ ← semCFac smap size r x
      let v₂ ← semCFac smap size r y
      match v₁, v₂ with
      | .value a, .value b => pure (.value (bitsToNat a (getSize size t.2) < bitsToNat b (getSize size t.2)))
      | _, _ => pure .error
  | .eq x y => do
      let t ← typeFactor bv x
      let v₁ ← semCFac smap size r x
      let v₂ ← semCFac smap size r y
      match v₁, v₂ with
      | .value a, .value b => pure (.value (bitsToNat a (getSize size t.2) == bitsToNat b (getSize size t.2)))
      | _, _ => pure .error
  | .isEven x => do
      let t ← typeFactor bv x
      let v ← semCFac smap size r x
      match v with
      | .value a => pure (.value (bitsToNat a (getSize size t.2) % 2 == 0))
      | .error => pure .error

def semCFacs (smap : QVar → Nat) (size : Nat) (r : Store) : List CFac → Option (Value (List Bits))
  | [] => some (.value [])
  | v :: vs => do
      let newv ← semCFac smap size r v
      let rest ← semCFacs smap size r vs
      match newv, rest with
      | .value v, .value vs => pure (.value (v :: vs))
      | _, _ => pure .error

theorem evalVar_error_semCFac (smap : QVar → Nat) (size : Nat) (r : Store) (x : CFac)
    (h : evalVar smap size r x = some .error) : semCFac smap size r x = some .error := by
  cases x with
  | nor f => cases f <;> simp [evalVar] at h
  | index x n =>
    simp only [evalVar] at h
    cases e : semFactor size r n with
    | none => simp [e] at h
    | some v =>
      simp [e] at h
      simp [semCFac, e, Nat.not_lt.mpr h]

theorem semCFac_error_evalVar (smap : QVar → Nat) (size : Nat) (r : Store) (x : CFac)
    (h : semCFac smap size r x = some .error) : evalVar smap size r x = some .error := by
  cases x with
  | nor f =>
    cases e : semFactor size r f <;> simp [semCFac, e] at h
  | index x n =>
    cases e : semFactor size r n with
    | none => simp [semCFac, e] at h
    | some v =>
      by_cases hb : bitsToNat v size < smap x
      · cases hr : FMap.find (x, bitsToNat v size) r with
        | none => simp [semCFac, e, hb, hr] at h
        | some l => cases l <;> simp [semCFac, e, hb, hr] at h
      · simp [evalVar, e, hb]

@[simp] theorem semCFac_num (smap : QVar → Nat) (size : Nat) (r : Store) (b : BType) (v : Bits) :
    semCFac smap size r (.nor (.num b v)) = (makeValue size b (some v)).map Value.value := by
  cases b <;> rfl

end VQO.OQIMP
