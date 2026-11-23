/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.NumberTheory.DiophantineApproximation.RationalConvergents
public import ForMathlib.Data.ZMod.Order
import Init.Data.List.MinMax
import Init.Data.Nat.PowMod

/-! # Continued-fraction recovery from integer quantum samples

This is the classical arithmetic contract consumed by Shor order finding. The
candidate is the reduced denominator r/gcd(j,r), hence equals r only when j,r
are coprime. No quantum probability or modular-circuit correctness is assumed.
-/

@[expose] public section
namespace SQIR.Shor.ContinuedFraction

/-- Executable finite candidate list, with a proved sufficient Euclidean fuel. -/
def candidates (sample precision : Nat) : List Nat :=
  Rat.convergentDenominators sample precision

/-- Source-style precision budget: the same 2m+2 positions for a denominator 2^m. -/
def candidatesAtPrecision (sample m : Nat) : List Nat :=
  (List.range (2*m+2)).map (fun n => (Rat.convergentOfNat n sample (2^m)).den)

theorem mem_candidatesAtPrecision_of_mem {sample m r : Nat}
    (h : r ∈ candidates sample (2^m)) : r ∈ candidatesAtPrecision sample m := by
  obtain ⟨k, hk, he⟩ := List.mem_map.mp h
  apply List.mem_map.mpr
  refine ⟨k, List.mem_range.mpr ?_, he⟩
  have hstep := Nat.euclidSteps_le_of_le_two_pow m sample (2^m) (le_refl _)
  have hk' := List.mem_range.mp hk
  omega

@[simp] theorem candidates_length (sample precision : Nat) :
    (candidates sample precision).length = Nat.euclidSteps sample precision + 1 := by
  simp [candidates, Rat.convergentDenominators]

@[simp] theorem candidatesAtPrecision_length (sample m : Nat) :
    (candidatesAtPrecision sample m).length = 2*m+2 := by
  simp [candidatesAtPrecision]

theorem candidate_pos {sample precision r : Nat} (h : r ∈ candidates sample precision) : 0 < r := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact (Rat.convergentOfNat k sample precision).den_pos

theorem candidateAtPrecision_pos {sample m r : Nat}
    (h : r ∈ candidatesAtPrecision sample m) : 0 < r := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact (Rat.convergentOfNat k sample (2^m)).den_pos

/-- The actual executable candidate sequence is nondecreasing, including repeated final values. -/
theorem candidatesAtPrecision_pairwise (sample m : Nat) :
    (candidatesAtPrecision sample m).Pairwise (· ≤ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [candidatesAtPrecision, List.length_map, List.length_range] at hi hj
  simp only [candidatesAtPrecision, List.getElem_map, List.getElem_range]
  exact Rat.monotone_convergentOfNat_den sample (2^m) (Nat.le_of_lt hij)

/-- The denominator actually recoverable from the eigenphase j/r. -/
def reducedPeriod (j r : Nat) : Nat := r / j.gcd r

/-- The natural denominator bound implies Mathlib's normalized Legendre bound. -/
theorem reducedPeriod_mem {sample precision j r : Nat} (hr : 0 < r)
    (hclose : |(sample : ℝ) / precision - (j : ℝ) / r| < 1 / (2 * (r : ℝ)^2)) :
    reducedPeriod j r ∈ candidates sample precision := by
  let q : ℚ := (j : ℚ) / r
  have hden : q.den ≤ r := by
    dsimp [q]
    rw [Rat.den_natRatio j r (Nat.ne_of_gt hr)]
    exact Nat.div_le_self r (j.gcd r)
  have hdenR : (q.den : ℝ) ≤ r := by exact_mod_cast hden
  have hdenpos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hcast : (q : ℝ) = (j : ℝ) / r := by simp [q]
  have hleg : |(sample : ℝ) / precision - q| < 1 / (2 * (q.den : ℝ)^2) := by
    rw [hcast]
    apply lt_of_lt_of_le hclose
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hm := Rat.denominator_mem_convergentDenominators hleg
  simpa only [q, Rat.den_natRatio j r (Nat.ne_of_gt hr), candidates, reducedPeriod] using hm

/-- A nearest integer sample is sufficiently accurate once Q > r². -/
theorem nearest_sample_legendre {sample precision j r : Nat} (hr : 0 < r)
    (hsize : r^2 < precision)
    (hnear : |(sample : ℝ) - (precision : ℝ) * ((j : ℝ) / r)| ≤ 1/2) :
    |(sample : ℝ) / precision - (j : ℝ) / r| < 1 / (2 * (r : ℝ)^2) := by
  have hQ : (0 : ℝ) < precision := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hsize)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsizeR : (r : ℝ)^2 < precision := by exact_mod_cast hsize
  have he : |(sample : ℝ) / precision - (j : ℝ) / r| =
      |(sample : ℝ) - (precision : ℝ) * ((j : ℝ) / r)| / precision := by
    calc
      _ = |((sample : ℝ) - (precision : ℝ) * ((j : ℝ) / r)) / precision| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hQ]
  rw [he]
  calc
    _ ≤ (1/2 : ℝ) / precision := div_le_div_of_nonneg_right hnear hQ.le
    _ < 1 / (2 * (r : ℝ)^2) := by
      apply (div_lt_div_iff₀ hQ (by positivity)).mpr
      nlinarith

theorem nearest_sample_reducedPeriod_mem {sample precision j r : Nat} (hr : 0 < r)
    (hsize : r^2 < precision)
    (hnear : |(sample : ℝ) - (precision : ℝ) * ((j : ℝ) / r)| ≤ 1/2) :
    reducedPeriod j r ∈ candidates sample precision :=
  reducedPeriod_mem hr (nearest_sample_legendre hr hsize hnear)

/-- Coprimality is the precise extra obligation for recovering the true period. -/
theorem nearest_sample_period_mem {sample precision j r : Nat} (hr : 0 < r)
    (hsize : r^2 < precision) (hjr : j.Coprime r)
    (hnear : |(sample : ℝ) - (precision : ℝ) * ((j : ℝ) / r)| ≤ 1/2) :
    r ∈ candidates sample precision := by
  simpa [reducedPeriod, hjr.gcd_eq_one] using
    nearest_sample_reducedPeriod_mem hr hsize hnear

/-- The nearest-sample theorem reaches the fixed source-sized executable candidate list. -/
theorem nearest_sample_period_mem_precision {sample m j r : Nat} (hr : 0 < r)
    (hsize : r^2 < 2^m) (hjr : j.Coprime r)
    (hnear : |(sample : ℝ) - (2^m : Nat) * ((j : ℝ) / r)| ≤ 1/2) :
    r ∈ candidatesAtPrecision sample m :=
  mem_candidatesAtPrecision_of_mem (nearest_sample_period_mem hr hsize hjr hnear)

/-- Search a finite continued-fraction list using a caller-supplied executable validator. -/
def firstAccepted (sample precision : Nat) (accept : Nat → Bool) : Option Nat :=
  (candidates sample precision).find? accept

theorem firstAccepted_sound {sample precision r : Nat} {accept : Nat → Bool}
    (h : firstAccepted sample precision accept = some r) :
    r ∈ candidates sample precision ∧ accept r :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- A validated candidate ensures actual finite search succeeds. This does not claim the
first accepted exponent is necessarily the minimal order. -/
theorem firstAccepted_complete {sample precision r : Nat} {accept : Nat → Bool}
    (hm : r ∈ candidates sample precision) (ha : accept r) :
    (firstAccepted sample precision accept).isSome := by
  exact List.find?_isSome.mpr ⟨r, hm, ha⟩

/-- The actual source-sized postprocessing scan, with an executable validator. -/
def firstAcceptedAtPrecision (sample m : Nat) (accept : Nat → Bool) : Option Nat :=
  (candidatesAtPrecision sample m).find? accept

theorem firstAcceptedAtPrecision_sound {sample m r : Nat} {accept : Nat → Bool}
    (h : firstAcceptedAtPrecision sample m accept = some r) :
    r ∈ candidatesAtPrecision sample m ∧ accept r :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem firstAcceptedAtPrecision_complete {sample m r : Nat} {accept : Nat → Bool}
    (hm : r ∈ candidatesAtPrecision sample m) (ha : accept r) :
    (firstAcceptedAtPrecision sample m accept).isSome :=
  List.find?_isSome.mpr ⟨r, hm, ha⟩

/-- Efficient modular validation rejects zero and checks the full period equation. -/
def validatesOrder (base modulus exponent : Nat) : Bool :=
  decide (0 < exponent ∧ Nat.powMod base exponent modulus = 1)

/-- Select the least validated convergent denominator, without relying on list sorting. -/
def recoverOrder (sample m base modulus : Nat) : Option Nat :=
  ((candidatesAtPrecision sample m).filter (validatesOrder base modulus)).min?

@[simp] theorem validatesOrder_iff {base modulus exponent : Nat} (hN : 1 < modulus) :
    validatesOrder base modulus exponent ↔
      0 < exponent ∧ orderOf (base : ZMod modulus) ∣ exponent := by
  simp [validatesOrder, Nat.powMod_def, ZMod.pow_mod_eq_one_iff_orderOf_dvd hN]

/-- First-success scanning agrees with minimum selection because the actual candidates are ordered. -/
theorem firstAcceptedAtPrecision_eq_minimum (sample m : Nat) (accept : Nat → Bool) :
    firstAcceptedAtPrecision sample m accept =
      ((candidatesAtPrecision sample m).filter accept).min? := by
  have hp : ((candidatesAtPrecision sample m).filter accept).Pairwise
      (fun a b => min a b = a) :=
    ((candidatesAtPrecision_pairwise sample m).sublist (List.filter_sublist)).imp
      (fun h => min_eq_left h)
  rw [List.min?_eq_head? hp, List.head?_filter]
  rfl

/-- The source's earliest validated denominator is exactly the proved minimum-based recovery. -/
theorem firstAcceptedAtPrecision_validatesOrder_eq_recoverOrder
    (sample m base modulus : Nat) :
    firstAcceptedAtPrecision sample m (validatesOrder base modulus) =
      recoverOrder sample m base modulus :=
  firstAcceptedAtPrecision_eq_minimum sample m (validatesOrder base modulus)

/-- Every returned value is a positive convergent denominator passing the actual modular test. -/
theorem recoverOrder_sound {sample m base modulus exponent : Nat}
    (h : recoverOrder sample m base modulus = some exponent) :
    exponent ∈ candidatesAtPrecision sample m ∧
      0 < exponent ∧ Nat.powMod base exponent modulus = 1 := by
  have hm := List.min?_mem h
  obtain ⟨hc, hv⟩ := List.mem_filter.mp hm
  exact ⟨hc, by simpa only [validatesOrder, decide_eq_true_eq] using hv⟩

/-- Once the true order is present, taking the minimum validated denominator returns it exactly. -/
theorem recoverOrder_eq_of_mem {sample m base modulus : Nat} (hN : 1 < modulus)
    (ha : base.Coprime modulus)
    (hm : orderOf (base : ZMod modulus) ∈ candidatesAtPrecision sample m) :
    recoverOrder sample m base modulus = some (orderOf (base : ZMod modulus)) := by
  let : NeZero modulus := ⟨by omega⟩
  have hr := ZMod.orderOf_natCast_pos ha
  apply List.min?_eq_some_iff.mpr
  constructor
  · apply List.mem_filter.mpr
    exact ⟨hm, (validatesOrder_iff hN).mpr ⟨hr, dvd_refl _⟩⟩
  · intro d hd
    obtain ⟨_, hv⟩ := List.mem_filter.mp hd
    obtain ⟨hdpos, hdiv⟩ := (validatesOrder_iff hN).mp hv
    exact Nat.le_of_dvd hdpos hdiv

/-- The concrete classical postprocessor recovers the exact true order from a good QPE sample. -/
theorem recoverOrder_of_nearest_sample {sample m j base modulus : Nat} (hN : 1 < modulus)
    (ha : base.Coprime modulus)
    (hsize : orderOf (base : ZMod modulus)^2 < 2^m)
    (hjr : j.Coprime (orderOf (base : ZMod modulus)))
    (hnear : |(sample : ℝ) - (2^m : Nat) *
      ((j : ℝ) / orderOf (base : ZMod modulus))| ≤ 1/2) :
    recoverOrder sample m base modulus = some (orderOf (base : ZMod modulus)) := by
  let : NeZero modulus := ⟨by omega⟩
  apply recoverOrder_eq_of_mem hN ha
  exact nearest_sample_period_mem_precision (ZMod.orderOf_natCast_pos ha) hsize hjr hnear

/-- The source-style earliest-success scan itself recovers the exact order on a good sample. -/
theorem firstAcceptedOrder_of_nearest_sample {sample m j base modulus : Nat} (hN : 1 < modulus)
    (ha : base.Coprime modulus)
    (hsize : orderOf (base : ZMod modulus)^2 < 2^m)
    (hjr : j.Coprime (orderOf (base : ZMod modulus)))
    (hnear : |(sample : ℝ) - (2^m : Nat) *
      ((j : ℝ) / orderOf (base : ZMod modulus))| ≤ 1/2) :
    firstAcceptedAtPrecision sample m (validatesOrder base modulus) =
      some (orderOf (base : ZMod modulus)) := by
  rw [firstAcceptedAtPrecision_validatesOrder_eq_recoverOrder]
  exact recoverOrder_of_nearest_sample hN ha hsize hjr hnear

end SQIR.Shor.ContinuedFraction
