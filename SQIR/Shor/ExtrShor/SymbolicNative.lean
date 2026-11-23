/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeControlAt
public import SQIR.UnitaryOps.NativeLowering

/-! # Executable exact-angle native circuits

Shor uses rational multiples of pi. Keeping those coefficients as rationals makes
gate construction, inversion, control and serialization executable; realization
is proved equal to the existing mathematical real-angle native compiler.
-/

@[expose] public section
namespace SQIR.Shor.SymbolicNative
set_option backward.isDefEq.respectTransparency false

inductive Gate (n : Nat) where
  | single (q : Fin n) (theta phi lambda : ℚ)
  | cnot (control target : Fin n) (distinct : control ≠ target)
  deriving DecidableEq, Repr

abbrev Circuit (n : Nat) := List (Gate n)

/-- Exact rational coefficient of pi, interpreted in the real semantic domain. -/
noncomputable def angle (a : ℚ) : ℝ := (a : ℝ)*Real.pi

@[simp] theorem angle_zero : angle 0 = 0 := by simp [angle]
@[simp] theorem angle_one : angle 1 = Real.pi := by simp [angle]
@[simp] theorem angle_add (a b : ℚ) : angle (a+b) = angle a+angle b := by
  simp [angle, add_mul]
@[simp] theorem angle_sub (a b : ℚ) : angle (a-b) = angle a-angle b := by
  simp [angle, sub_mul]
@[simp] theorem angle_neg (a : ℚ) : angle (-a) = -angle a := by simp [angle]
@[simp] theorem angle_half (a : ℚ) : angle (a/2) = angle a/2 := by
  simp [angle]; ring

noncomputable def Gate.realize {n : Nat} : Gate n → NativeGate n
  | .single q a b c => .single q (angle a) (angle b) (angle c)
  | .cnot c t h => .cnot c t h

noncomputable def Circuit.realize {n : Nat} (c : Circuit n) : NativeCircuit n :=
  List.map Gate.realize c

@[simp] theorem Circuit.realize_nil {n : Nat} : realize ([] : Circuit n) = [] := rfl
@[simp] theorem Circuit.realize_cons {n : Nat} (g : Gate n) (c : Circuit n) :
    realize (g::c) = g.realize :: c.realize := rfl
@[simp] theorem Circuit.realize_append {n : Nat} (c d : Circuit n) :
    realize (c++d) = c.realize++d.realize := by simp [realize]
@[simp] theorem Circuit.length_realize {n : Nat} (c : Circuit n) :
    c.realize.length = c.length := List.length_map _

def Gate.support {n : Nat} : Gate n → Finset (Fin n)
  | .single q .. => {q}
  | .cnot c t _ => {c,t}

def Gate.Fresh {n : Nat} (q : Fin n) (g : Gate n) : Prop := q ∉ g.support
def Circuit.Fresh {n : Nat} (q : Fin n) (c : Circuit n) : Prop := ∀ g ∈ c, g.Fresh q

@[simp] theorem Gate.support_realize {n : Nat} (g : Gate n) :
    g.realize.support = g.support := by cases g <;> rfl
@[simp] theorem Gate.fresh_realize {n : Nat} (q : Fin n) (g : Gate n) :
    g.realize.Fresh q ↔ g.Fresh q := by simp only [NativeGate.Fresh, Gate.Fresh, support_realize]
@[simp] theorem Circuit.fresh_realize {n : Nat} (q : Fin n) (c : Circuit n) :
    c.realize.Fresh q ↔ c.Fresh q := by
  simp only [NativeCircuit.Fresh, realize, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h g hg; exact (Gate.fresh_realize q g).mp (h _ g hg rfl)
  · intro h _ g hg he; subst he; exact (Gate.fresh_realize q g).mpr (h g hg)

/-- The existing rational H/X/phase/CNOT syntax embeds without numerical approximation. -/
def Gate.ofNamed {n : Nat} : SQIR.Gate n → Gate n
  | .h q => .single q (1/2) 0 1
  | .x q => .single q 1 0 1
  | .z q => .single q 0 0 1
  | .phase a q => .single q 0 0 a
  | .cx c t h => .cnot c t h

def Circuit.ofNamed {n : Nat} (c : SQIR.Circuit n) : Circuit n := c.map Gate.ofNamed

@[simp] theorem Gate.realize_ofNamed {n : Nat} (g : SQIR.Gate n) :
    (Gate.ofNamed g).realize = nativeGateOfGate g := by
  cases g <;> simp [ofNamed, realize, nativeGateOfGate, angle, div_eq_mul_inv, mul_comm]

@[simp] theorem Circuit.realize_ofNamed {n : Nat} (c : SQIR.Circuit n) :
    (ofNamed c).realize = c.toNative := by
  simp [ofNamed, realize, SQIR.Circuit.toNative, List.map_map, Function.comp_def]

/-- The exact executable six-gate controlled U3 recipe. -/
def Gate.controlAt {n : Nat} (q : Fin n) : (g : Gate n) → g.Fresh q → Circuit n
  | .single t theta phi lambda, h =>
    let hqt : q ≠ t := (by simpa [Fresh, support] using h);
    [.single q 0 0 ((lambda+phi)/2), .single t 0 0 ((lambda-phi)/2),
     .cnot q t hqt, .single t (-theta/2) 0 (-(phi+lambda)/2),
     .cnot q t hqt, .single t (theta/2) phi 0]
  | .cnot c t hct, h =>
    let hs : q ≠ c ∧ q ≠ t := (by simpa [Fresh,support] using h);
    Circuit.ofNamed (nativeToffoli q c t hs.1 hs.2 hct)

/-- Executable synthesis denotes precisely the existing real-angle native control. -/
theorem Gate.realize_controlAt {n : Nat} (q : Fin n) (g : Gate n) (h : g.Fresh q) :
    (g.controlAt q h).realize =
      g.realize.controlAt q ((fresh_realize q g).mpr h) := by
  cases g with
  | single t theta phi lambda =>
    simp [controlAt, Circuit.realize, realize, NativeGate.controlAt, nativeCU]
  | cnot c t hct =>
    simp only [controlAt, Circuit.realize_ofNamed, realize, NativeGate.controlAt]

/-- Control the actual symbolic instruction sequence at an existing fresh coordinate. -/
def Circuit.controlAt {n : Nat} (q : Fin n) :
    (c : Circuit n) → c.Fresh q → Circuit n
  | [], _ => []
  | g::c, h => g.controlAt q (h g (by simp)) ++
      controlAt q c (fun g hg => h g (by simp [hg]))

theorem Circuit.realize_controlAt {n : Nat} (q : Fin n) (c : Circuit n) (h : c.Fresh q) :
    (c.controlAt q h).realize =
      c.realize.controlAt q ((fresh_realize q c).mpr h) := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    change (g.controlAt q _ ++ Circuit.controlAt q c _).realize = _
    rw [realize_append, Gate.realize_controlAt, ih]
    rfl

def Gate.map {m n : Nat} (e : Fin m ↪ Fin n) : Gate m → Gate n
  | .single q a b c => .single (e q) a b c
  | .cnot q t h => .cnot (e q) (e t) (fun he => h (e.injective he))

def Circuit.map {m n : Nat} (e : Fin m ↪ Fin n) (c : Circuit m) : Circuit n :=
  List.map (Gate.map e) c

@[simp] theorem Gate.realize_map {m n : Nat} (e : Fin m ↪ Fin n) (g : Gate m) :
    (g.map e).realize = g.realize.map e := by cases g <;> rfl

@[simp] theorem Circuit.realize_map {m n : Nat} (e : Fin m ↪ Fin n) (c : Circuit m) :
    (c.map e).realize = c.realize.map e := by
  simp [Circuit.map, Circuit.realize, NativeCircuit.map, List.map_map, Function.comp_def]

@[simp] theorem Circuit.length_map {m n : Nat} (e : Fin m ↪ Fin n) (c : Circuit m) :
    (c.map e).length = c.length := List.length_map _

def Circuit.cast {m n : Nat} (h : m=n) (c : Circuit m) : Circuit n := h ▸ c

@[simp] theorem Circuit.realize_cast {m n : Nat} (h : m=n) (c : Circuit m) :
    (c.cast h).realize = h ▸ c.realize := by subst n; rfl

@[simp] theorem Circuit.length_cast {m n : Nat} (h : m=n) (c : Circuit m) :
    (c.cast h).length = c.length := by subst n; rfl

def Gate.dagger {n : Nat} : Gate n → Gate n
  | .single q a b c => .single q (-a) (-c) (-b)
  | .cnot c t h => .cnot c t h

def Circuit.dagger {n : Nat} (c : Circuit n) : Circuit n :=
  c.reverse.map Gate.dagger

@[simp] theorem Circuit.dagger_nil {n : Nat} : dagger ([] : Circuit n) = [] := rfl
@[simp] theorem Circuit.dagger_cons {n : Nat} (g : Gate n) (c : Circuit n) :
    dagger (g::c) = dagger c ++ [g.dagger] := by simp [dagger]
@[simp] theorem Circuit.length_dagger {n : Nat} (c : Circuit n) :
    c.dagger.length = c.length := by simp [dagger]

theorem Gate.dagger_matrix {n : Nat} (g : Gate n) :
    g.dagger.realize.matrix = g.realize.matrix⁻¹ := by
  have h : g.dagger.realize.toProgram = g.realize.toProgram.dagger := by
    cases g <;> simp [dagger, realize, NativeGate.toProgram, UnitaryProgram.dagger]
  rw [← NativeGate.toProgram_matrix, h, UnitaryProgram.matrix_dagger,
    NativeGate.toProgram_matrix]

/-- The executable symbolic adjoint denotes the genuine matrix inverse. -/
theorem Circuit.dagger_matrix {n : Nat} (c : Circuit n) :
    c.dagger.realize.matrix = c.realize.matrix⁻¹ := by
  induction c with
  | nil => simp
  | cons g c ih =>
    simp only [dagger_cons, realize_append, realize_cons, realize_nil,
      NativeCircuit.matrix_append, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil,
      one_mul, ih, Gate.dagger_matrix, mul_inv_rev]

end SQIR.Shor.SymbolicNative
