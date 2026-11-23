/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.BooleanCompilation.Compiler
public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.UnitaryOps.Projectors

/-! # Boolean compiler instructions realize an actual native SQIR permutation

Primitive X and CNOT retain their indexed operands; CCX expands into the checked fifteen-gate
native H/CNOT/phase word. The exact matrix theorem applies at every register width and every
matrix entry. The separate classical contract establishes the clean-workspace oracle action.
-/

@[expose] public section
namespace VOQC.BooleanCompilation
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem fin_ne {dim a b : Nat} (ha : a < dim) (hb : b < dim) (h : a ≠ b) :
    (⟨a,ha⟩ : Fin dim) ≠ ⟨b,hb⟩ := fun he => h (congrArg Fin.val he)

def Instruction.permutation {dim} : (g : Instruction) → g.WellTyped dim →
    Equiv.Perm (Register dim)
  | .x t,h => Measurement.flipPerm ⟨t,h⟩
  | .cx c t,h => Register.cnot ⟨c,h.1⟩ ⟨t,h.2.1⟩ (fin_ne _ _ h.2.2)
  | .ccx a b t,h => Register.toffoli ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨t,h.2.2.1⟩
      (fin_ne _ _ h.2.2.2.1) (fin_ne _ _ h.2.2.2.2.1) (fin_ne _ _ h.2.2.2.2.2)

def Instruction.toCircuit {dim} : (g : Instruction) → g.WellTyped dim → Circuit dim
  | .x t,h => [.x ⟨t,h⟩]
  | .cx c t,h => [.cx ⟨c,h.1⟩ ⟨t,h.2.1⟩ (fin_ne _ _ h.2.2)]
  | .ccx a b t,h => nativeToffoli ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨t,h.2.2.1⟩
      (fin_ne _ _ h.2.2.2.1) (fin_ne _ _ h.2.2.2.2.1) (fin_ne _ _ h.2.2.2.2.2)

theorem Instruction.toCircuit_matrix {dim} (g : Instruction) (h : g.WellTyped dim) :
    (g.toCircuit h).matrix = Matrix.unitaryPerm (g.permutation h) := by
  cases g with
  | x t =>
    simpa only [toCircuit,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,permutation,
      Measurement.flip] using Measurement.flip_matrix (⟨t,h⟩ : Fin dim)
  | cx c t => simp only [toCircuit,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,permutation,Gate.matrix]
  | ccx a b t => exact nativeToffoli_matrix _ _ _ _ _ _

/-- Restrict a total classical assignment to the finite computational basis. -/
def restrict (dim : Nat) (f : Nat → Bool) : Register dim := fun q => f q.val

theorem Instruction.permutation_restrict {dim} (g : Instruction) (h : g.WellTyped dim)
    (f : Nat → Bool) : g.permutation h (restrict dim f) = restrict dim (g.eval f) := by
  cases g <;> funext q <;>
    simp [permutation,restrict,Instruction.eval,Measurement.flipPerm,Register.cnot,
      Register.toffoli,Function.update_apply,Fin.ext_iff]

def permutation {dim} : (p : List Instruction) → InstructionsWellTyped dim p →
    Equiv.Perm (Register dim)
  | [],_ => 1
  | g :: tail,h => permutation tail (fun a ha => h a (List.mem_cons_of_mem g ha)) *
      g.permutation (h g List.mem_cons_self)

def toCircuit {dim} : (p : List Instruction) → InstructionsWellTyped dim p → Circuit dim
  | [],_ => []
  | g :: tail,h => g.toCircuit (h g List.mem_cons_self) ++
      toCircuit tail (fun a ha => h a (List.mem_cons_of_mem g ha))

/-- The assembled native circuit has the exact complete-basis permutation matrix. -/
theorem toCircuit_matrix {dim} (p : List Instruction) (h : InstructionsWellTyped dim p) :
    (toCircuit p h).matrix = Matrix.unitaryPerm (permutation p h) := by
  induction p with
  | nil => simp [toCircuit,permutation,Matrix.unitaryPerm_one]
  | cons g tail ih =>
    simp only [toCircuit,Circuit.matrix_append,ih,Instruction.toCircuit_matrix,permutation,
      Matrix.unitaryPerm_mul]

theorem permutation_restrict {dim} (p : List Instruction) (h : InstructionsWellTyped dim p)
    (f : Nat → Bool) : permutation p h (restrict dim f) = restrict dim (run p f) := by
  induction p generalizing f with
  | nil => rfl
  | cons g tail ih =>
    change permutation tail _ (g.permutation _ (restrict dim f)) = _
    rw [Instruction.permutation_restrict,ih]
    rfl

/-- Exact matrix columns of the actual emitted native circuit agree with classical execution. -/
theorem toCircuit_column {dim} (p : List Instruction) (h : InstructionsWellTyped dim p)
    (f : Nat → Bool) (out : Register dim) :
    (toCircuit p h).matrix.val out (restrict dim f) =
      if out = restrict dim (run p f) then 1 else 0 := by
  rw [toCircuit_matrix,Matrix.unitaryPerm_apply]
  have he : (permutation p h).symm out = restrict dim f ↔ out = restrict dim (run p f) := by
    rw [←permutation_restrict p h f]
    constructor
    · intro h'; rw [←h']; simp
    · intro h'; rw [h']; simp
  simp only [he]

/-- The full channel permutes both indices; coherences are retained, not measured away. -/
theorem toCircuit_channel_apply {dim} (p : List Instruction) (h : InstructionsWellTyped dim p)
    (ρ : Matrix (Register dim) (Register dim) ℂ) (a b : Register dim) :
    (toCircuit p h).channel ρ a b = ρ ((permutation p h).symm a) ((permutation p h).symm b) := by
  have hc : (toCircuit p h).channel = MatrixMap.submatrix ℂ (permutation p h).symm := by
    ext1 σ
    simp [Circuit.channel,toCircuit_matrix,Matrix.unitaryPerm,MatrixMap.conj,
      MatrixMap.submatrix,σ.submatrix_eq_mul_mul]
  rw [hc]
  rfl

/-- Native refinement of the eager Boolean compiler, at arbitrary valid target/workspace indices. -/
def compileAt {n dim} (e : Expr n) (i j : Nat) (hni : n ≤ i) (hij : i < j)
    (hj : j + e.ancillae ≤ dim) : Circuit dim :=
  toCircuit (compileInstructions e i j) (compileInstructions_wellTyped e i j hni hij hj)

/-- Clean-workspace oracle action is established for the actual native-gate matrix columns. -/
theorem compileAt_column {n dim} (e : Expr n) (i j : Nat) (hni : n ≤ i) (hij : i < j)
    (hj : j + e.ancillae ≤ dim) (f : Nat → Bool) (hc : CleanFrom j f) (out : Register dim) :
    (compileAt e i j hni hij hj).matrix.val out (restrict dim f) =
      if out = restrict dim (Function.update f i (f i ^^ e.interpret f)) then 1 else 0 := by
  rw [compileAt,toCircuit_column,compileInstructions_correct e f i j hni hij hc]

end VOQC.BooleanCompilation
