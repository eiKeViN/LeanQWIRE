/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.VerifiedClassicalUnaryCircuit
public import VQO.OQIMP.ClassicalCorrespondence

/-! # Actual classical constant unary arithmetic

The source selector prepares its actual temporary word, executes the verified
ripple circuit, and reverses that same preparation. The target arithmetic and
complete non-target restoration follow from input cleanliness and structural
placement. Native conclusions use the emitted checked OQASM circuit.
-/

@[expose] public section
namespace VQO.OQIMP
open SQIR SQIR.Shor SQIR.Shor.Arithmetic OQASM ClassicalCorrespondence QuantumConditions
set_option backward.isDefEq.respectTransparency false

private theorem constant_word_injective {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n temp target : Nat) (c : RZArith.Raw.Position)
    (hv : (sourceLayout wire n temp target c).Valid) :
    ∀ i j, i < n → j < n → wire (temp,i) = wire (temp,j) → i = j := by
  have h := (List.nodup_ofFn.mp (CLArith.AdderLayout.addend_nodup _ hv))
  intro i j hi hj he
  have eq : (⟨i,hi⟩ : Fin n) = ⟨j,hj⟩ := h he
  exact congrArg Fin.val eq

private theorem constant_words_disjoint {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n temp target : Nat) (c : RZArith.Raw.Position)
    (hv : (sourceLayout wire n temp target c).Valid) :
    ∀ i j, i < n → j < n → wire (target,i) ≠ wire (temp,j) := by
  have hd := CLArith.AdderLayout.disjoint_words (sourceLayout wire n temp target c) hv
  intro i j hi hj he
  apply List.disjoint_left.mp hd
  · exact List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩
  · exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,he⟩

private theorem constant_read_congr {m n : Nat} (word : Fin n → Fin m)
    (s t : Register m) (h : ∀ i, s (word i) = t (word i)) :
    CLArith.read word s = CLArith.read word t := by
  unfold CLArith.read
  congr 1
  congr 1
  funext i
  exact h i

/-- An X-only preparation acts pointwise; its output at a wire depends only on
that input wire. This allows complete frame restoration after unpreparation. -/
private theorem constant_init_congr {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (n temp : Nat) (bits : Bits) (s t : Register m) (q : Fin m) (h : s q = t q) :
    (mapCircuit wire (Classical.initV n temp bits)).eval s q =
      (mapCircuit wire (Classical.initV n temp bits)).eval t q := by
  induction n with
  | zero => exact h
  | succ n ih =>
    cases hb : bits n <;> by_cases hq : q = wire (temp,n) <;>
      simp_all [Classical.initV, mapCircuit, Reversible.Circuit.eval]

def classicalConstantResult {m : Nat} (sub : Bool) (wire : RZArith.Raw.Position → Fin m)
    (n temp target : Nat) (c : RZArith.Raw.Position) (bits : Bits) (s : Register m) : Register m :=
  let pre := mapCircuit wire (Classical.initV n temp bits)
  let layout := sourceLayout wire n temp target c
  let body := if sub then CLArith.subtractor01 layout else CLArith.adder01 layout
  pre.inverse.eval (body.eval (pre.eval s))

/-- The actual constant selector is exactly preparation, the verified arithmetic
backend, and inverse preparation, with the source operand order preserved. -/
theorem unaryCircuitLeft_classic_eval {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (bits : Bits) (stack temp sn n : Nat) (hn : 0 < n)
    (raw : RawExpr)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat n .classic
      vmap key bits stack temp sn = some raw) (s : Register m) :
    (mapCircuit wire raw).eval s =
      classicalConstantResult sub wire n temp (vmap key) (stack,sn) bits s := by
  cases sub
  · simp [unaryCircuitLeft] at hcompile
    subst raw
    simp only [RZArith.Raw.sequence, List.foldl_cons, List.foldl_nil,
      mapCircuit, Reversible.Circuit.eval, mapCircuit_inverse,
      unaryCircuitLeftCoreCl, classicalConstantResult, Bool.false_eq_true, ite_false]
    rw [adder01_eval wire n temp (vmap key) (stack,sn) hn]
  · simp [unaryCircuitLeft] at hcompile
    subst raw
    simp only [RZArith.Raw.sequence, List.foldl_cons, List.foldl_nil,
      mapCircuit, Reversible.Circuit.eval, mapCircuit_inverse,
      unaryCircuitLeftCoreCl, classicalConstantResult, ite_true]
    rw [subtractor01_eval wire n temp (vmap key) (stack,sn) hn]

private theorem classicalConstantResult_frame {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (n temp target : Nat)
    (c : RZArith.Raw.Position) (bits : Bits)
    (hv : (sourceLayout wire n temp target c).Valid) (s : Register m)
    (q : Fin m) (hq : ∀ i : Fin n, q ≠ wire (target,i.val)) :
    classicalConstantResult sub wire n temp target c bits s q = s q := by
  let pre := mapCircuit wire (Classical.initV n temp bits)
  let layout := sourceLayout wire n temp target c
  let body := if sub then CLArith.subtractor01 layout else CLArith.adder01 layout
  have hi := constant_word_injective wire n temp target c hv
  have hb : body.eval (pre.eval s) q = pre.eval s q := by
    cases sub
    · exact CLArith.adder01_frame layout hv _ q hq
    · exact CLArith.subtractor01_frame layout hv _ q hq
  change pre.inverse.eval (body.eval (pre.eval s)) q = _
  rw [initV_inverse_eval wire n temp bits hi]
  have he := constant_init_congr wire n temp bits (body.eval (pre.eval s)) (pre.eval s) q hb
  rw [he]
  exact congrFun (initV_self_inverse wire n temp bits hi s) q

/-- Every non-target coordinate is restored, including arbitrary dirty temporary
bits, carry, and spectators. Cleanliness is needed only for the numeric result. -/
theorem unaryCircuitLeft_classic_frame {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (bits : Bits) (stack temp sn n : Nat) (hn : 0 < n)
    (raw : RawExpr)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat n .classic
      vmap key bits stack temp sn = some raw)
    (hv : (sourceLayout wire n temp (vmap key) (stack,sn)).Valid)
    (s : Register m) (q : Fin m) (hq : ∀ i : Fin n, q ≠ wire (vmap key,i.val)) :
    (mapCircuit wire raw).eval s q = s q := by
  rw [unaryCircuitLeft_classic_eval sub wire vmap key bits stack temp sn n hn raw hcompile]
  exact classicalConstantResult_frame sub wire n temp (vmap key) (stack,sn) bits hv s q hq

private theorem classicalConstantResult_value {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (n temp target : Nat)
    (c : RZArith.Raw.Position) (bits : Bits)
    (hv : (sourceLayout wire n temp target c).Valid) (s : Register m)
    (hcarry : s (wire c) = false)
    (hclean : ∀ i, i < n → s (wire (temp,i)) = false) :
    CLArith.read (fun i : Fin n => wire (target,i.val))
      (classicalConstantResult sub wire n temp target c bits s) =
      (if sub then
        (CLArith.read (fun i : Fin n => wire (target,i.val)) s + 2^n - bitsToNat bits n) % 2^n
       else (bitsToNat bits n + CLArith.read (fun i : Fin n => wire (target,i.val)) s) % 2^n) := by
  let pre := mapCircuit wire (Classical.initV n temp bits)
  let layout := sourceLayout wire n temp target c
  let body := if sub then CLArith.subtractor01 layout else CLArith.adder01 layout
  have hi := constant_word_injective wire n temp target c hv
  have hd := constant_words_disjoint wire n temp target c hv
  have hpost (t : Register m) :
      CLArith.read layout.target (pre.inverse.eval t) = CLArith.read layout.target t := by
    rw [initV_inverse_eval wire n temp bits hi]
    apply constant_read_congr
    intro i
    exact initV_frame wire n temp bits t _ (fun j hj => hd i.val j i.isLt hj)
  have htarget : CLArith.read layout.target (pre.eval s) = CLArith.read layout.target s := by
    apply constant_read_congr
    intro i
    exact initV_frame wire n temp bits s _ (fun j hj => hd i.val j i.isLt hj)
  have haddend : CLArith.read layout.addend (pre.eval s) = bitsToNat bits n :=
    initV_read wire n temp bits hi s hclean
  have hcar : pre.eval s (wire c) = false := by
    rw [initV_frame wire n temp bits s]
    · exact hcarry
    · intro i hi
      exact fun he => (CLArith.AdderLayout.carry_not_addend layout hv)
        (List.mem_ofFn.mpr ⟨⟨i,hi⟩,he.symm⟩)
  change CLArith.read layout.target (pre.inverse.eval (body.eval (pre.eval s))) = _
  rw [hpost]
  cases sub
  · simp only [body, Bool.false_eq_true, ite_false]
    rw [CLArith.adder01_value_carry0 layout hv _ hcar, haddend, htarget]
    rfl
  · simp only [body, ite_true]
    rw [CLArith.subtractor01_value layout hv _ hcar, haddend, htarget]
    rfl

/-- Universal target arithmetic for the actual source constant selector. The
constant is truncated by its finite bit-function interpretation. -/
theorem unaryCircuitLeft_classic_value {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (bits : Bits) (stack temp sn n : Nat) (hn : 0 < n)
    (raw : RawExpr)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat n .classic
      vmap key bits stack temp sn = some raw)
    (hv : (sourceLayout wire n temp (vmap key) (stack,sn)).Valid)
    (s : Register m) (hcarry : s (wire (stack,sn)) = false)
    (hclean : ∀ i, i < n → s (wire (temp,i)) = false) :
    CLArith.read (fun i : Fin n => wire (vmap key,i.val)) ((mapCircuit wire raw).eval s) =
      (if sub then
        (CLArith.read (fun i : Fin n => wire (vmap key,i.val)) s + 2^n - bitsToNat bits n) % 2^n
       else (bitsToNat bits n + CLArith.read (fun i : Fin n => wire (vmap key,i.val)) s) % 2^n) := by
  rw [unaryCircuitLeft_classic_eval sub wire vmap key bits stack temp sn n hn raw hcompile]
  exact classicalConstantResult_value sub wire n temp (vmap key) (stack,sn) bits hv s hcarry hclean

theorem unaryCircuitLeft_classic_isClassical (sub : Bool) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (bits : Bits) (stack temp sn n : Nat) (raw : RawExpr)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat n .classic
      vmap key bits stack temp sn = some raw) : IsClassical raw := by
  cases sub <;> simp [unaryCircuitLeft] at hcompile <;> subst raw
  all_goals simp [RZArith.Raw.sequence, IsClassical, unaryCircuitLeftCoreCl,
    initV_isClassical, adder01_isClassical, subtractor01_isClassical]

/-- The actual emitted U3/CNOT circuit has the proved arithmetic output and
complete workspace restoration, for arbitrary retained input scalar phases. -/
theorem unaryCircuitLeft_classic_native {k r : Nat} {sizes : Fin r → Nat}
    (sub : Bool) (vmap : (QVar × Nat) → Nat) (key : QVar × Nat) (bits : Bits)
    (stack temp sn n : Nat) (hn : 0 < n) (raw : RawExpr)
    (hcompile : unaryCircuitLeft (if sub then .nsub else .nadd) .nat n .classic
      vmap key bits stack temp sn = some raw)
    (cert : RZArith.Raw.Checked sizes (fun _ => .nor) raw)
    (layout : Layout sizes) (fallback : Pos sizes)
    (hv : (sourceLayout (wireOf layout fallback) n temp (vmap key) (stack,sn)).Valid)
    (s : Register (width sizes)) (hcarry : s (wireOf layout fallback (stack,sn)) = false)
    (hclean : ∀ i, i < n → s (wireOf layout fallback (temp,i)) = false)
    (phases : Pos sizes → Phase k) :
    let out := (mapCircuit (wireOf layout fallback) raw).eval s
    (cert.compile layout).gates.realize.matrix.val.mulVec
        (State.denote layout (State.ofBits layout s phases)) =
      State.denote layout (State.ofBits layout out phases) ∧
    CLArith.read (fun i : Fin n => wireOf layout fallback (vmap key,i.val)) out =
      (if sub then
        (CLArith.read (fun i : Fin n => wireOf layout fallback (vmap key,i.val)) s +
          2^n - bitsToNat bits n) % 2^n
       else (bitsToNat bits n +
          CLArith.read (fun i : Fin n => wireOf layout fallback (vmap key,i.val)) s) % 2^n) ∧
    (∀ q, (∀ i : Fin n, q ≠ wireOf layout fallback (vmap key,i.val)) → out q = s q) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact checkedClassicalNative layout fallback raw
      (unaryCircuitLeft_classic_isClassical sub vmap key bits stack temp sn n raw hcompile) cert s phases
  · exact unaryCircuitLeft_classic_value sub (wireOf layout fallback) vmap key bits
      stack temp sn n hn raw hcompile hv s hcarry hclean
  · exact unaryCircuitLeft_classic_frame sub (wireOf layout fallback) vmap key bits
      stack temp sn n hn raw hcompile hv s

end VQO.OQIMP
