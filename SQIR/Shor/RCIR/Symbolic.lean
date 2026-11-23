/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.RCIR.Native
public import SQIR.Shor.ExtrShor.SymbolicNative

/-! # Executable reversible compilation with exact symbolic angles

The returned data contains rational coefficients of pi and bounded wire labels.
Its real-angle realization is exactly the native compiler already verified at
the matrix and computational-basis levels; no numerical-angle approximation is
part of circuit construction.
-/

@[expose] public section
namespace SQIR.Shor.Reversible.Circuit
set_option backward.isDefEq.respectTransparency false

def compileSymbolicWithSupport {n : Nat} : (p : Circuit n) → p.Valid →
    {c : SymbolicNative.Circuit n //
      ∀ q, q ∉ p.support → SymbolicNative.Circuit.Fresh q c}
  | .skip, _ => ⟨[], by intro q _; simp [SymbolicNative.Circuit.Fresh]⟩
  | .x t, _ => ⟨[.single t 1 0 1], by
      intro q hq
      simpa only [support, SymbolicNative.Circuit.Fresh, List.mem_singleton,
        forall_eq, SymbolicNative.Gate.Fresh, SymbolicNative.Gate.support,
        Finset.mem_singleton] using hq⟩
  | .swap a b, _ =>
      if h : a=b then ⟨[], by intro q _; simp [SymbolicNative.Circuit.Fresh]⟩
      else ⟨[.cnot a b h, .cnot b a (Ne.symm h), .cnot a b h], by
        intro q hq
        have hs : q ≠ a ∧ q ≠ b := by simpa [support] using hq
        simp [SymbolicNative.Circuit.Fresh, SymbolicNative.Gate.Fresh,
          SymbolicNative.Gate.support, hs.1, hs.2]⟩
  | .controlled c p, hp =>
      let body := compileSymbolicWithSupport p hp.2
      ⟨SymbolicNative.Circuit.controlAt c body.val (body.property c hp.1), by
        intro q hq
        have hs : q ≠ c ∧ q ∉ p.support := by simpa [support] using hq
        apply (SymbolicNative.Circuit.fresh_realize q _).mp
        rw [SymbolicNative.Circuit.realize_controlAt]
        exact NativeCircuit.controlAt_fresh c q _ _
          ((SymbolicNative.Circuit.fresh_realize q body.val).mpr (body.property q hs.2)) hs.1⟩
  | .seq p q, hp =>
      let left := compileSymbolicWithSupport p hp.1
      let right := compileSymbolicWithSupport q hp.2
      ⟨left.val ++ right.val, by
        intro r hr
        have hs : r ∉ p.support ∧ r ∉ q.support := by simpa [support] using hr
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact left.property r hs.1 g hg
        · exact right.property r hs.2 g hg⟩

/-- Executable circuit generation, with exact rational symbolic U3 angles. -/
def compileSymbolic {n : Nat} (p : Circuit n) (hp : p.Valid) : SymbolicNative.Circuit n :=
  (compileSymbolicWithSupport p hp).val

theorem compileSymbolic_fresh {n : Nat} (p : Circuit n) (hp : p.Valid) (q : Fin n)
    (hq : q ∉ p.support) : SymbolicNative.Circuit.Fresh q (p.compileSymbolic hp) :=
  (compileSymbolicWithSupport p hp).property q hq

@[simp] theorem compileSymbolic_skip {n : Nat} (h : (Circuit.skip : Circuit n).Valid) :
    (Circuit.skip : Circuit n).compileSymbolic h = [] := rfl

@[simp] theorem compileSymbolic_x {n : Nat} (q : Fin n) (h : (Circuit.x q).Valid) :
    (Circuit.x q).compileSymbolic h = [.single q 1 0 1] := rfl

theorem compileSymbolic_swap {n : Nat} (a b : Fin n) (hp : (Circuit.swap a b).Valid) :
    (Circuit.swap a b).compileSymbolic hp =
      if h : a=b then [] else [.cnot a b h, .cnot b a (Ne.symm h), .cnot a b h] := by
  by_cases hab : a=b <;> simp [compileSymbolic, compileSymbolicWithSupport, hab]

@[simp] theorem compileSymbolic_seq {n : Nat} (p q : Circuit n) (hp : (p.seq q).Valid) :
    (p.seq q).compileSymbolic hp = p.compileSymbolic hp.1 ++ q.compileSymbolic hp.2 := rfl

@[simp] theorem compileSymbolic_controlled {n : Nat} (c : Fin n) (p : Circuit n)
    (hp : (Circuit.controlled c p).Valid) :
    (Circuit.controlled c p).compileSymbolic hp =
      SymbolicNative.Circuit.controlAt c (p.compileSymbolic hp.2)
        (compileSymbolic_fresh p hp.2 c hp.1) := rfl

private theorem native_control_congr {n : Nat} (c : Fin n) (p q : NativeCircuit n)
    (he : p=q) (hp : p.Fresh c) (hq : q.Fresh c) :
    p.controlAt c hp = q.controlAt c hq := by
  subst q
  rfl

/-- Symbolic extraction and mathematical native compilation commute exactly. -/
@[simp] theorem realize_compileSymbolic {n : Nat} (p : Circuit n) (hp : p.Valid) :
    (p.compileSymbolic hp).realize = p.compile hp := by
  induction p with
  | skip => rfl
  | x t => simp [SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
      nativeGateOfGate, SymbolicNative.angle]
  | swap a b =>
    by_cases hab : a=b <;> simp [compileSymbolic_swap, compile_swap, hab,
      SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize]
  | controlled c p ih =>
    rw [compileSymbolic_controlled, SymbolicNative.Circuit.realize_controlAt,
      compile_controlled]
    exact native_control_congr c _ _ (ih hp.2) _ _
  | seq p q ihp ihq =>
    simp only [compileSymbolic_seq, SymbolicNative.Circuit.realize_append,
      ihp hp.1, ihq hp.2, compile_seq]

theorem compileSymbolic_basis {n : Nat} (p : Circuit n) (hp : p.Valid) (x : Register n) :
    (p.compileSymbolic hp).realize.matrix.val.mulVec (Pi.single x 1) =
      Pi.single (p.eval x) 1 := by
  rw [realize_compileSymbolic]
  exact compile_basis p hp x

/-- The resource bound applies directly to the executable emitted instruction list. -/
theorem compileSymbolic_length_le {n : Nat} (p : Circuit n) (hp : p.Valid) :
    (p.compileSymbolic hp).length ≤ p.nativeBound := by
  rw [← SymbolicNative.Circuit.length_realize, realize_compileSymbolic]
  exact compile_length_le p hp

end SQIR.Shor.Reversible.Circuit
