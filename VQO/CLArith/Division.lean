/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.CLArith.Compare

/-! # Classical constant division and remainder circuits

The source long-division stage loads a shifted constant into a clean workword,
compares it with the remainder, records the decision, conditionally subtracts,
and unloads the workword. Descending powers give a quadratic ripple construction.
Thresholds outside the finite word are skipped rather than truncated; division
by zero follows Lean's natural-number convention and executes the empty circuit.
-/

@[expose] public section
namespace VQO.CLArith
open SQIR SQIR.Shor SQIR.Shor.Arithmetic
set_option backward.isDefEq.respectTransparency false

namespace AdderLayout

theorem comparatorValid_of_fresh {m n : Nat} (r : AdderLayout m n) (h : r.Valid)
    (flag : Fin m) (hf : r.Fresh flag) : ComparatorValid r flag := by
  change (flag :: r.carry :: Ripple.wires r.pairs).Nodup
  rw [List.nodup_cons]
  refine ⟨?_, h⟩
  simp only [List.mem_cons, not_or]
  exact ⟨hf.1, r.fresh_not_wires flag hf⟩

end AdderLayout

private theorem init_v_fresh {m n : Nat} (word : Fin n → Fin m) (k : Nat)
    (q : Fin m) (hq : ∀ i, q ≠ word i) : q ∉ (init_v word k).support := by
  intro hp
  have hm := WordOps.support_prepare (List.ofFn word) k hp
  have hh : q ∉ List.ofFn word := by
    simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hq i)
  exact hh (by simpa only [List.mem_toFinset] using hm)

private theorem read_eval_fresh {m n : Nat} (word : Fin n → Fin m)
    (p : Reversible.Circuit m) (x : Register m) (hf : ∀ i, word i ∉ p.support) :
    read word (p.eval x)=read word x := by
  rw [read_eq_value, read_eq_value]
  apply WordOps.value_fresh
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact hf i

/-- One source compare/subtract stage, retaining the quotient decision in `flag`. -/
def divisionStage {m n : Nat} (r : AdderLayout m n) (flag : Fin m) (threshold : Nat) :
    Reversible.Circuit m :=
  let p := init_v r.addend threshold
  .seq p (.seq (.x flag) (.seq (comparator01 r flag)
    (.seq (.controlled flag (subtractor01 r)) p.inverse)))

theorem divisionStage_valid {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (flag : Fin m) (hf : r.Fresh flag) (threshold : Nat) :
    (divisionStage r flag threshold).Valid := by
  have hs : flag ∉ (subtractor01 r).support :=
    Compare.subtractor_fresh r.carry r.pairs flag hf.1 (r.fresh_not_wires flag hf)
  exact ⟨init_v_valid _ _, trivial,
    comparator01_valid r flag (r.comparatorValid_of_fresh hr flag hf),
    ⟨hs, subtractor01_valid r hr⟩,
    (Reversible.Circuit.valid_inverse _).mpr (init_v_valid _ _)⟩

/-- Every spectator and the entire prepared threshold word are restored. -/
theorem divisionStage_frame {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (flag : Fin m) (hf : r.Fresh flag) (threshold : Nat) (x : Register m)
    (hc : x r.carry=false) (q : Fin m) (hq : q≠flag) (ht : ∀ i, q≠r.target i) :
    (divisionStage r flag threshold).eval x q=x q := by
  let p := init_v r.addend threshold
  let y := p.eval x
  let z := (Reversible.Circuit.x flag).eval y
  have hyc : y r.carry=false := by
    exact (Reversible.Circuit.eval_fresh p x r.carry
      (init_v_fresh _ _ _ (fun i hi => r.carry_not_addend hr
        (List.mem_ofFn.mpr ⟨i,hi.symm⟩)))).trans hc
  have hzc : z r.carry=false := by
    simpa only [z, Reversible.Circuit.eval, Function.update_of_ne hf.1.symm] using hyc
  have hzq : z q=y q := by simp [z, Reversible.Circuit.eval, hq]
  have hcmp := comparator01_frame r flag (r.comparatorValid_of_fresh hr flag hf) z hzc q hq
  have hbody : (Reversible.Circuit.controlled flag (subtractor01 r)).eval
      ((comparator01 r flag).eval z) q = y q := by
    simp only [Reversible.Circuit.eval]
    split
    · exact (subtractor01_frame r hr _ q ht).trans (hcmp.trans hzq)
    · exact hcmp.trans hzq
  change p.inverse.eval ((Reversible.Circuit.controlled flag (subtractor01 r)).eval
    ((comparator01 r flag).eval z)) q=x q
  calc
    _ = p.inverse.eval y q := prepare_inverse_congr _ _ _ _ _ hbody
    _ = x q := congrFun (Reversible.Circuit.eval_inverse p (init_v_valid _ _) x) q

/-- Each recorded true bit subtracts exactly its loaded threshold. -/
theorem divisionStage_value {m n : Nat} (r : AdderLayout m n) (hr : r.Valid)
    (flag : Fin m) (hf : r.Fresh flag) (threshold : Nat) (hk : threshold<2^n)
    (x : Register m) (hc : x r.carry=false) (hflag : x flag=false)
    (ha : ∀ i, x (r.addend i)=false) :
    read r.target ((divisionStage r flag threshold).eval x) =
      if threshold ≤ read r.target x then read r.target x-threshold else read r.target x := by
  let p := init_v r.addend threshold
  let y := p.eval x
  let z := (Reversible.Circuit.x flag).eval y
  let w := (comparator01 r flag).eval z
  have hAc : ∀ i, r.carry ≠ r.addend i := by
    exact fun i hi => r.carry_not_addend hr (List.mem_ofFn.mpr ⟨i,hi.symm⟩)
  have hAB : ∀ i j, r.target i ≠ r.addend j := by
    intro i j hij
    exact List.disjoint_left.mp (r.disjoint_words hr)
      (List.mem_ofFn.mpr ⟨j,rfl⟩) (List.mem_ofFn.mpr ⟨i,hij⟩)
  have hyc : y r.carry=false :=
    (Reversible.Circuit.eval_fresh p x _ (init_v_fresh _ _ _ hAc)).trans hc
  have hyf : y flag=false :=
    (Reversible.Circuit.eval_fresh p x _ (init_v_fresh _ _ _ hf.2.1)).trans hflag
  have hyA : read r.addend y=threshold := by
    exact (init_v_value r.addend (r.addend_nodup hr) x ha threshold).trans
      (Nat.mod_eq_of_lt hk)
  have hyB : read r.target y=read r.target x :=
    read_eval_fresh _ p x (fun i => init_v_fresh _ _ _ (hAB i))
  have hzc : z r.carry=false := by
    simpa only [z, Reversible.Circuit.eval, Function.update_of_ne hf.1.symm] using hyc
  have hzA : read r.addend z=threshold := by
    simp only [read_eq_value] at hyA ⊢
    exact (WordOps.value_update_fresh _ _ flag _ (by
      simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hf.2.1 i))).trans hyA
  have hzB : read r.target z=read r.target x := by
    simp only [read_eq_value] at hyB ⊢
    exact (WordOps.value_update_fresh _ _ flag _ (by
      simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hf.2.2 i))).trans hyB
  have hzflag : z flag=true := by simp [z, Reversible.Circuit.eval, hyf]
  have hw : w=Function.update z flag (decide (threshold≤read r.target x)) := by
    dsimp only [w]
    rw [comparator01_eval r flag (r.comparatorValid_of_fresh hr flag hf) z hzc,
      hzflag, hzA, hzB]
    congr 1
    by_cases h : threshold≤read r.target x
    · simp [h]
    · simp [h]
      omega
  have hwc : w r.carry=false := by
    rw [hw, Function.update_of_ne hf.1.symm]
    exact hzc
  have hwB : read r.target w=read r.target x := by
    rw [hw, read_eq_value, WordOps.value_update_fresh _ _ flag _ (by
      simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hf.2.2 i))]
    simpa only [read_eq_value] using hzB
  have hwA : read r.addend w=threshold := by
    rw [hw, read_eq_value, WordOps.value_update_fresh _ _ flag _ (by
      simpa only [List.mem_ofFn, not_exists] using fun i => Ne.symm (hf.2.1 i))]
    simpa only [read_eq_value] using hzA
  have hunload (v : Register m) : read r.target (p.inverse.eval v)=read r.target v := by
    apply read_eval_fresh
    intro i
    simpa only [Reversible.Circuit.support_inverse] using init_v_fresh r.addend threshold _ (hAB i)
  change read r.target (p.inverse.eval
    ((Reversible.Circuit.controlled flag (subtractor01 r)).eval w))=_
  rw [hunload]
  by_cases h : threshold≤read r.target x
  · have hwf : w flag=true := by simp [hw,h]
    simp only [Reversible.Circuit.eval, hwf, ite_true]
    rw [subtractor01_value r hr w hwc, hwA, hwB, ite_eq_left h,
      Nat.add_comm (read r.target x) (2^n), Nat.add_sub_assoc h, Nat.add_mod_left,
      Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (read_lt r.target x))]
  · have hwf : w flag=false := by simp [hw,h]
    simp only [Reversible.Circuit.eval, hwf, Bool.false_eq_true, ite_false, ite_eq_right h]
    exact hwB

structure DivisionLayout (m n : Nat) where
  work : AdderLayout m n
  quotient : Fin n → Fin m

namespace DivisionLayout

def Valid {m n : Nat} (r : DivisionLayout m n) : Prop :=
  r.work.Valid ∧ (∀ i, r.work.Fresh (r.quotient i)) ∧ Function.Injective r.quotient

instance {m n : Nat} (r : DivisionLayout m n) : Decidable r.Valid := by
  unfold Valid Function.Injective
  infer_instance

end DivisionLayout

/-- Descending shifted constants; out-of-capacity thresholds cannot be subtracted. -/
def divModPrefix {m n : Nat} (r : DivisionLayout m n) (M : Nat) :
    (k : Nat) → k≤n → Reversible.Circuit m
  | 0, _ => .skip
  | k+1, hk => .seq
      (if M*2^k<2^n then divisionStage r.work (r.quotient ⟨k,by omega⟩) (M*2^k)
        else .skip)
      (divModPrefix r M k (by omega))

/-- Source division/remainder endpoint, with the remainder in the input word. -/
def cl_div_mod {m n : Nat} (r : DivisionLayout m n) (M : Nat) : Reversible.Circuit m :=
  if M=0 then .skip else divModPrefix r M n (Nat.le_refl _)

theorem divModPrefix_valid {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (M k : Nat) (hk : k≤n) : (divModPrefix r M k hk).Valid := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_, ih (by omega)⟩
    split
    · exact divisionStage_valid r.work hr.1 _ (hr.2.1 _) _
    · trivial

theorem cl_div_mod_valid {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid) (M : Nat) :
    (cl_div_mod r M).Valid := by
  unfold cl_div_mod
  split
  · trivial
  · exact divModPrefix_valid r hr M n (Nat.le_refl _)

/-- The division loop restores the complete workword, carry and every spectator. -/
theorem divModPrefix_frame {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (M k : Nat) (hk : k≤n) (x : Register m) (hc : x r.work.carry=false)
    (q : Fin m) (hq : ∀ i, q≠r.quotient i) (ht : ∀ i, q≠r.work.target i) :
    (divModPrefix r M k hk).eval x q=x q := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [divModPrefix, Reversible.Circuit.eval]
    split
    · let i : Fin n := ⟨k,by omega⟩
      have hcf := divisionStage_frame r.work hr.1 (r.quotient i) (hr.2.1 i) (M*2^k) x hc
        r.work.carry (hr.2.1 i).1.symm (by
          exact fun i hi => r.work.carry_not_target hr.1 (List.mem_ofFn.mpr ⟨i,hi.symm⟩))
      exact (ih (by omega) _ (hcf.trans hc)).trans
        (divisionStage_frame r.work hr.1 (r.quotient i) (hr.2.1 i) (M*2^k) x hc q (hq i) ht)
    · exact ih (by omega) x hc

theorem cl_div_mod_frame {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (M : Nat) (x : Register m) (hc : x r.work.carry=false) (q : Fin m)
    (hq : ∀ i, q≠r.quotient i) (ht : ∀ i, q≠r.work.target i) :
    (cl_div_mod r M).eval x q=x q := by
  unfold cl_div_mod
  split
  · rfl
  · exact divModPrefix_frame r hr M n (Nat.le_refl _) x hc q hq ht

/-- Independent natural long division: visit the shifted divisors from high to low. -/
def remainderLoop (M : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => remainderLoop M k (if M*2^k≤a then a-M*2^k else a)

theorem remainderLoop_eq_mod (M k a : Nat) (_hM : 0<M) (ha : a<M*2^k) :
    remainderLoop M k a=a%M := by
  induction k generalizing a with
  | zero => simpa only [remainderLoop, pow_zero, Nat.mul_one] using
      (Nat.mod_eq_of_lt (by simpa using ha)).symm
  | succ k ih =>
    simp only [remainderLoop]
    by_cases h : M*2^k≤a
    · have habound : a<2*(M*2^k) := by
        simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ha
      rw [ite_eq_left h, ih _ (by omega)]
      have he : a=(a-M*2^k)+M*2^k := by omega
      conv_rhs => rw [he, Nat.add_mul_mod_self_left]
    · rw [ite_eq_right h, ih _ (by omega)]

/-- The full physical loop has the independent natural long-division remainder. -/
theorem divModPrefix_value {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (M k : Nat) (hk : k≤n) (x : Register m) (hc : x r.work.carry=false)
    (ha : ∀ i, x (r.work.addend i)=false)
    (hq : ∀ i, i.val<k → x (r.quotient i)=false) :
    read r.work.target ((divModPrefix r M k hk).eval x)=
      remainderLoop M k (read r.work.target x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    simp only [divModPrefix, Reversible.Circuit.eval]
    split
    · rename_i hfit
      let y := (divisionStage r.work (r.quotient i) (M*2^k)).eval x
      have hyc : y r.work.carry=false := by
        exact (divisionStage_frame r.work hr.1 _ (hr.2.1 i) _ x hc _
          (hr.2.1 i).1.symm (fun j hj => r.work.carry_not_target hr.1
            (List.mem_ofFn.mpr ⟨j,hj.symm⟩))).trans hc
      have hya : ∀ j, y (r.work.addend j)=false := by
        intro j
        refine (divisionStage_frame r.work hr.1 _ (hr.2.1 i) _ x hc _
          ((hr.2.1 i).2.1 j).symm ?_).trans (ha j)
        intro t ht
        exact List.disjoint_left.mp (r.work.disjoint_words hr.1)
          (List.mem_ofFn.mpr ⟨j,rfl⟩) (List.mem_ofFn.mpr ⟨t,ht.symm⟩)
      have hyq : ∀ j, j.val<k → y (r.quotient j)=false := by
        intro j hj
        have hji : r.quotient j≠r.quotient i := by
          intro he
          have hh := congrArg Fin.val (hr.2.2 he)
          dsimp [i] at hh
          omega
        exact (divisionStage_frame r.work hr.1 _ (hr.2.1 i) _ x hc _ hji
          (hr.2.1 j).2.2).trans (hq j (by omega))
      have hiq : x (r.quotient i)=false := hq i (by dsimp [i]; omega)
      rw [ih (by omega) y hyc hya hyq,
        divisionStage_value r.work hr.1 _ (hr.2.1 i) _ hfit x hc hiq ha]
      rfl
    · rename_i hfit
      change read r.work.target ((divModPrefix r M k (by omega)).eval x)=_
      rw [ih (by omega) x hc ha (fun j hj => hq j (by omega))]
      have hnot : ¬M*2^k≤read r.work.target x := by
        have hx := read_lt r.work.target x
        omega
      simp only [remainderLoop, hnot, ite_false]

/-- Arbitrary-width remainder, including Lean's exact division-by-zero convention. -/
theorem cl_div_mod_remainder {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (M : Nat) (x : Register m) (hc : x r.work.carry=false)
    (ha : ∀ i, x (r.work.addend i)=false) (hq : ∀ i, x (r.quotient i)=false) :
    read r.work.target ((cl_div_mod r M).eval x)=read r.work.target x%M := by
  unfold cl_div_mod
  split
  · rename_i hM
    simp only [Reversible.Circuit.eval, hM, Nat.mod_zero]
  · rename_i hM
    rw [divModPrefix_value r hr M n (Nat.le_refl _) x hc ha (fun i _ => hq i)]
    apply remainderLoop_eq_mod M n _ (by omega)
    have hx := read_lt r.work.target x
    have hm : 1≤M := by omega
    exact hx.trans_le (by simpa using Nat.mul_le_mul_right (2^n) hm)

def copyList {m n : Nat} (source target : Fin n → Fin m) (is : List (Fin n)) :
    Reversible.Circuit m :=
  is.foldr (fun i rest => .seq (.cnot (source i) (target i)) rest) .skip

/-- Actual bitwise XOR copying, used between computation and its inverse. -/
def copyto {m n : Nat} (source target : Fin n → Fin m) : Reversible.Circuit m :=
  copyList source target (List.finRange n)

theorem copyto_valid {m n : Nat} (source target : Fin n → Fin m)
    (h : ∀ i, source i≠target i) : (copyto source target).Valid := by
  have aux (is : List (Fin n)) :
      (is.foldr (fun i rest => Reversible.Circuit.seq (.cnot (source i) (target i)) rest)
        .skip).Valid := by
    induction is with
    | nil => trivial
    | cons i is ih => exact ⟨(Reversible.Circuit.valid_cnot _ _).mpr (h i), ih⟩
  exact aux _

theorem copyList_frame {m n : Nat} (source target : Fin n → Fin m)
    (h : ∀ i, source i≠target i) (is : List (Fin n)) (x : Register m)
    (q : Fin m) (hq : ∀ i∈is, q≠target i) : (copyList source target is).eval x q=x q := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [copyList, List.foldr_cons, Reversible.Circuit.eval,
      Reversible.Circuit.eval_cnot _ _ (h i)]
    exact (ih _ (fun j hj => hq j (by simp [hj]))).trans
      (Function.update_of_ne (hq i (by simp)) _ _)

theorem copyList_target {m n : Nat} (source target : Fin n → Fin m)
    (ht : Function.Injective target) (hd : ∀ i j, source i≠target j)
    (is : List (Fin n)) (hn : is.Nodup) (i : Fin n) (hi : i∈is) (x : Register m) :
    (copyList source target is).eval x (target i)=(x (target i) ^^ x (source i)) := by
  induction is generalizing x with
  | nil => simp at hi
  | cons j is ih =>
    rw [copyList, List.foldr_cons, Reversible.Circuit.eval,
      Reversible.Circuit.eval_cnot _ _ (hd j j)]
    change (copyList source target is).eval
      (Function.update x (target j) (x (target j) ^^ x (source j))) (target i)=_
    rcases List.mem_cons.mp hi with he | hi
    · subst j
      rw [copyList_frame source target (fun j => hd j j) is _ (target i) (by
        intro t htmem he
        exact (List.nodup_cons.mp hn).1 (by simpa only [← ht he] using htmem)), Function.update_self]
    · have hij : target i≠target j := by
        intro he
        exact (List.nodup_cons.mp hn).1 ((ht he) ▸ hi)
      rw [ih (List.nodup_cons.mp hn).2 hi,
        Function.update_of_ne hij, Function.update_of_ne (hd i j)]

theorem compute_copy_frame {m n : Nat} (p : Reversible.Circuit m) (hp : p.Valid)
    (source target : Fin n → Fin m) (hs : ∀ i, source i≠target i)
    (hf : ∀ i, target i∉p.support) (is : List (Fin n)) (x : Register m)
    (q : Fin m) (hq : ∀ i∈is, q≠target i) :
    p.inverse.eval ((copyList source target is).eval (p.eval x)) q=x q := by
  induction is generalizing x with
  | nil => exact congrFun (Reversible.Circuit.eval_inverse p hp x) q
  | cons i is ih =>
    rw [copyList, List.foldr_cons, Reversible.Circuit.eval,
      Reversible.Circuit.eval_cnot _ _ (hs i)]
    let b := p.eval x (target i) ^^ p.eval x (source i)
    have he := Reversible.Circuit.eval_update_fresh p x (target i) b (hf i)
    rw [← he]
    exact (ih _ (fun j hj => hq j (by simp [hj]))).trans
      (Function.update_of_ne (hq i (by simp)) _ _)

/-- Output coordinates are distinct, untouched by computation, and separate from every copied bit. -/
def OracleOutputValid {m n : Nat} (p : Reversible.Circuit m)
    (source target : Fin n → Fin m) : Prop :=
  Function.Injective target ∧ (∀ i, target i∉p.support) ∧ ∀ i j, source i≠target j

instance {m n : Nat} (p : Reversible.Circuit m) (source target : Fin n → Fin m) :
    Decidable (OracleOutputValid p source target) := by
  unfold OracleOutputValid Function.Injective
  infer_instance

/-- Source remainder oracle: compute, copy the remainder, restore the input/workspace. -/
def cl_moder {m n : Nat} (r : DivisionLayout m n) (output : Fin n → Fin m) (M : Nat) :
    Reversible.Circuit m :=
  let p := cl_div_mod r M
  .seq p (.seq (copyto r.work.target output) p.inverse)

/-- Source quotient oracle with the same compute/copy/uncompute schedule. -/
def cl_div {m n : Nat} (r : DivisionLayout m n) (output : Fin n → Fin m) (M : Nat) :
    Reversible.Circuit m :=
  let p := cl_div_mod r M
  .seq p (.seq (copyto r.quotient output) p.inverse)

theorem cl_moder_valid {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (ho : ∀ i, r.work.target i≠output i) (M : Nat) :
    (cl_moder r output M).Valid :=
  ⟨cl_div_mod_valid r hr M, copyto_valid _ _ ho,
    (Reversible.Circuit.valid_inverse _).mpr (cl_div_mod_valid r hr M)⟩

theorem cl_div_valid {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (ho : ∀ i, r.quotient i≠output i) (M : Nat) :
    (cl_div r output M).Valid :=
  ⟨cl_div_mod_valid r hr M, copyto_valid _ _ ho,
    (Reversible.Circuit.valid_inverse _).mpr (cl_div_mod_valid r hr M)⟩

/-- Every input, quotient decision and scratch coordinate is restored outside the separate output. -/
theorem cl_moder_frame {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (M : Nat)
    (ho : OracleOutputValid (cl_div_mod r M) r.work.target output)
    (x : Register m) (q : Fin m) (hq : ∀ i, q≠output i) :
    (cl_moder r output M).eval x q=x q :=
  compute_copy_frame _ (cl_div_mod_valid r hr M) _ _ (fun i => ho.2.2 i i)
    ho.2.1 _ x q (fun i _ => hq i)

theorem cl_div_frame {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (M : Nat)
    (ho : OracleOutputValid (cl_div_mod r M) r.quotient output)
    (x : Register m) (q : Fin m) (hq : ∀ i, q≠output i) :
    (cl_div r output M).eval x q=x q :=
  compute_copy_frame _ (cl_div_mod_valid r hr M) _ _ (fun i => ho.2.2 i i)
    ho.2.1 _ x q (fun i _ => hq i)

theorem compute_copy_target {m n : Nat} (p : Reversible.Circuit m)
    (source target : Fin n → Fin m) (ho : OracleOutputValid p source target)
    (x : Register m) (i : Fin n) :
    p.inverse.eval ((copyto source target).eval (p.eval x)) (target i)=
      (x (target i) ^^ p.eval x (source i)) := by
  rw [Reversible.Circuit.eval_fresh p.inverse _ (target i) (by
    simpa only [Reversible.Circuit.support_inverse] using ho.2.1 i)]
  rw [copyto, copyList_target source target ho.1 ho.2.2 _ (List.nodup_finRange n) i
    (List.mem_finRange i), Reversible.Circuit.eval_fresh p x _ (ho.2.1 i)]

theorem cl_moder_output {m n : Nat} (r : DivisionLayout m n)
    (output : Fin n → Fin m) (M : Nat)
    (ho : OracleOutputValid (cl_div_mod r M) r.work.target output)
    (x : Register m) (i : Fin n) :
    (cl_moder r output M).eval x (output i)=
      (x (output i) ^^ (cl_div_mod r M).eval x (r.work.target i)) :=
  compute_copy_target _ _ _ ho x i

theorem cl_div_output {m n : Nat} (r : DivisionLayout m n)
    (output : Fin n → Fin m) (M : Nat)
    (ho : OracleOutputValid (cl_div_mod r M) r.quotient output)
    (x : Register m) (i : Fin n) :
    (cl_div r output M).eval x (output i)=
      (x (output i) ^^ (cl_div_mod r M).eval x (r.quotient i)) :=
  compute_copy_target _ _ _ ho x i

/-- A clean separate output receives the remainder while computation is uncomputed. -/
theorem cl_moder_value {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (M : Nat)
    (ho : OracleOutputValid (cl_div_mod r M) r.work.target output)
    (x : Register m) (hc : x r.work.carry=false)
    (ha : ∀ i, x (r.work.addend i)=false) (hq : ∀ i, x (r.quotient i)=false)
    (hout : ∀ i, x (output i)=false) :
    read output ((cl_moder r output M).eval x)=read r.work.target x%M := by
  have he : read output ((cl_moder r output M).eval x)=
      read r.work.target ((cl_div_mod r M).eval x) := by
    apply congrArg (fun f : Register n => (Register.toBitVecLE f).toNat)
    funext i
    rw [Function.comp_apply, Function.comp_apply, cl_moder_output r output M ho x i, hout i]
    exact Bool.false_xor _
  exact he.trans (cl_div_mod_remainder r hr M x hc ha hq)

def divisionNative {m : Nat} (p : Reversible.Circuit m) (hp : p.Valid) :
    SymbolicNative.Circuit m := p.compileSymbolicOptimized hp

theorem divisionNative_basis {m : Nat} (p : Reversible.Circuit m) (hp : p.Valid)
    (x : Register m) :
    (divisionNative p hp).realize.matrix.val.mulVec (Pi.single x 1)=Pi.single (p.eval x) 1 :=
  Reversible.Circuit.compileSymbolicOptimized_basis p hp x

def cl_div_modNative {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid) (M : Nat) :
    SymbolicNative.Circuit m := divisionNative _ (cl_div_mod_valid r hr M)

def cl_moderNative {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (ho : ∀ i, r.work.target i≠output i) (M : Nat) :
    SymbolicNative.Circuit m := divisionNative _ (cl_moder_valid r hr output ho M)

def cl_divNative {m n : Nat} (r : DivisionLayout m n) (hr : r.Valid)
    (output : Fin n → Fin m) (ho : ∀ i, r.quotient i≠output i) (M : Nat) :
    SymbolicNative.Circuit m := divisionNative _ (cl_div_valid r hr output ho M)

end VQO.CLArith
