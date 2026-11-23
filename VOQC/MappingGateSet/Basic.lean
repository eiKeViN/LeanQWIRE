/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeEmbedding
public import SQIR.Syntax.ProgramGates
public import SQIR.Equivalences.HadamardDuality
public import VOQC.Layouts.Basic

/-! # Mapping-stage gate syntax

Unary gates retain the client's gate payload; CNOT and SWAP remain distinct native mapping
operations. This separation permits independent swap-removal translation validation before
SWAP decomposition. Local semantics are supplied once for the client's unary alphabet.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

inductive MapGate (U : Type) (n : Nat) where
  | single (u : U) (q : Fin n)
  | cx (control target : Fin n) (distinct : control ≠ target)
  | swap (left right : Fin n) (distinct : left ≠ right)

abbrev MapCircuit (U : Type) (n : Nat) := List (MapGate U n)

variable {U : Type}

/-- Exact operator semantics for a client-supplied unary gate alphabet. -/
noncomputable def MapGate.matrix (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat} :
    MapGate U n → Matrix.unitaryGroup (Register n) ℂ
  | .single u q => Matrix.unitaryAt q (eval u)
  | .cx c t h => Matrix.unitaryPerm (Register.cnot c t h)
  | .swap a b _ => Layout.matrix (Equiv.swap a b)

noncomputable def MapCircuit.matrix (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat} :
    MapCircuit U n → Matrix.unitaryGroup (Register n) ℂ
  | [] => 1
  | g :: tail => MapCircuit.matrix eval tail * g.matrix eval

@[simp] theorem MapCircuit.matrix_nil (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat} :
    matrix eval ([] : MapCircuit U n) = 1 := rfl
@[simp] theorem MapCircuit.matrix_cons (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (g : MapGate U n) (tail : MapCircuit U n) :
    matrix eval (g::tail) = matrix eval tail * g.matrix eval := rfl

theorem MapCircuit.matrix_append (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : MapCircuit U n) : matrix eval (a++b) = matrix eval b * matrix eval a := by
  induction a with
  | nil => simp
  | cons g tail ih => simp only [List.cons_append,matrix_cons,ih,mul_assoc]

/-- Rewriting all operands of a mapping-stage gate along a bijective layout. -/
def MapGate.map {n : Nat} (e : Layout n) : MapGate U n → MapGate U n
  | .single u q => .single u (e q)
  | .cx c t h => .cx (e c) (e t) (fun he => h (e.injective he))
  | .swap a b h => .swap (e a) (e b) (fun he => h (e.injective he))

def MapCircuit.map {n : Nat} (e : Layout n) (l : MapCircuit U n) : MapCircuit U n := List.map (MapGate.map e) l

@[simp] theorem MapGate.map_inv {n : Nat} (e : Layout n) (g : MapGate U n) :
    (g.map e).map e⁻¹ = g := by cases g <;> simp [map]

/-- SWAP is the actual three-CNOT operator, independent of the client's unary alphabet. -/
theorem MapGate.swap_matrix (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : Fin n) (h : a ≠ b) :
    (MapGate.swap a b h : MapGate U n).matrix eval =
      (MapGate.cx a b h).matrix eval * (MapGate.cx b a h.symm).matrix eval *
        (MapGate.cx a b h).matrix eval := by
  have he := UnitaryProgram.SWAP_matrix a b h
  simpa only [UnitaryProgram.SWAP,Circuit.toProgram_matrix,Circuit.matrix_cons,
    Circuit.matrix_nil,one_mul,Gate.matrix,MapGate.matrix,Layout.matrix] using he.symm

/-- Mapping physical operands is exact conjugation by the register-layout permutation. -/
theorem MapGate.matrix_map (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (e : Layout n) (g : MapGate U n) :
    (g.map e).matrix eval = Layout.matrix e * g.matrix eval * (Layout.matrix e)⁻¹ := by
  rw [← Layout.matrix_conjugation]
  cases g with
  | single u q => exact (Register.unitaryAt_relabel e q (eval u)).symm
  | cx c t h => exact (Register.unitaryCnot_relabel e c t h).symm
  | swap a b h =>
    rw [MapGate.map,MapGate.swap_matrix,MapGate.swap_matrix,
      Matrix.unitaryTransport_mul,Matrix.unitaryTransport_mul]
    simp only [MapGate.matrix]
    rw [← Register.unitaryCnot_relabel e a b h,← Register.unitaryCnot_relabel e b a h.symm]

/-- A mapped gate intertwines the logical and physical input frames. -/
theorem MapGate.map_frame (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (e : Layout n) (g : MapGate U n) :
    (g.map e).matrix eval * Layout.matrix e = Layout.matrix e * g.matrix eval := by
  rw [matrix_map]
  simp [mul_assoc]

def MapGate.support {n : Nat} : MapGate U n → Finset (Fin n)
  | .single _ q => {q}
  | .cx a b _ | .swap a b _ => {a,b}

end VOQC
