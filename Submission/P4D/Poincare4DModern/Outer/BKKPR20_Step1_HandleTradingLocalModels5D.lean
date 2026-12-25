import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingSurgery5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseRearrangement5D
import Submission.P4D.Poincare4DModern.DiffTop.GradientFlowAndTrajectoryTubes5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 — Local 5D Smooth Morse Birth & Milnor First Cancellation Models

This module provides the two local smooth 5-dimensional Morse surgery engines required for
controlled 5D handle trading (`0 → ∅`, `1 → 3`, `5 → ∅`, `4 → 2`) on `CappedCylinder U`:

1. **Part 1 — Explicit Local `(2, 3)` Birth in Any Arbitrarily Small Regular Open Set**:
   - Explicit `C^∞` 1D birth profile `birthDelta : ℝ → [-4, 0]` supported in `[-1, 2]` whose
     shifted derivative `1 + birthDerivShift` vanishes ONLY at `-3/4` (simple, derivative `-8`)
     and `+3/4` (simple, derivative `+8`).
   - One-line 5D local birth model
     `localBirth23Fun ρ δ y := y 2 + birthRadBump ρ (rPerpSq y) * (δ * birthDelta (xShift y / δ))`
     agreeing identically with `y 2` outside `{rPerpSq ≤ ρ², |y 2| ≤ ρ² + 2δ}` with EXACT
     nondegenerate critical points `p₂ = (0, 0, 3δ/4, 0, 0)` (index 2) and
     `p₃ = (0, 0, -3δ/4, 0, 0)` (index 3), explicit Morse charts, and explicit flat round
     attaching circle for `p₂`.
   - `exists_local_23_birth_in_regular_open_5d` and `exists_simultaneous_23_birth_5d`: lift the
     birth model to ANY smooth Hausdorff 5-manifold (and any locally finite pairwise-disjoint
     family of regular neighborhoods), updating both `F` and the gradient-like vector field `X`
     compactly inside each neighborhood while preserving `IsMorse 5` and strict positivity of
     `X.lieDeriv F` away from critical points.

2. **Part 2 — Milnor First Cancellation Theorem in a Clean 5D Cobordism Slab (All 5 Index Pairs)**:
   - Local diffeomorphism isotopy straightening a transverse level-set transfer map `Φ` near a
     unique transverse connecting trajectory `γ` without introducing any new intersections.
   - Explicit thin-tube nonsingular vector field modification `X_new` with exact exponential
     transverse dynamics `u(t) = u₀ e^{-2t}`, `v(t) = v₀ e^{2t}`, plus Milnor flow-time
     interpolation producing `F_new` agreeing with `F` outside a compact subset of the clean slab
     and having ZERO critical points in the slab (`Crit(F_new) = Crit(F) \ {p, q}`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Explicit Local 5D `(2, 3)` Morse Birth in Any Arbitrarily Small Regular Ball -/

section Part1LocalBirth23

/-- Global derivative bound for `Real.smoothTransition`. -/
lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M := by
  have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (fun u : ℝ => |deriv Real.smoothTransition u|) :=
    continuous_abs.comp (hcd.continuous_deriv (by simp))
  obtain ⟨u₀, _, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨(0 : ℝ), le_rfl, zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨max 1 |deriv Real.smoothTransition u₀|, le_max_left _ _, fun u => ?_⟩
  by_cases h0 : u ≤ 0
  · rcases eq_or_lt_of_le h0 with rfl | hlt
    · exact (hu₀_max ⟨le_rfl, zero_le_one⟩).trans (le_max_right _ _)
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h1 : 1 ≤ u
    · rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact (hu₀_max ⟨zero_le_one, le_rfl⟩).trans (le_max_right _ _)
      · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht =>
            Real.smoothTransition.one_of_one_le (le_of_lt ht)
        rw [hev.deriv_eq, deriv_const, abs_zero]
        exact le_trans zero_le_one (le_max_left _ _)
    · exact (hu₀_max ⟨le_of_not_ge h0, le_of_not_ge h1⟩).trans (le_max_right _ _)

/-- Inner smooth bump supported on `(-1, 1)`, equal to `1` on `[-1/2, 1/2]`, and strictly monotone
on `(-1, -1/2)` and `(1/2, 1)` crossing `1/2` uniquely at `±3/4` with derivative `∓4`. -/
def birthBumpIn (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 + t)) * Real.smoothTransition (2 * (1 - t))

lemma contDiff_birthBumpIn : ContDiff ℝ ∞ birthBumpIn :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma birthBumpIn_nonneg (t : ℝ) : 0 ≤ birthBumpIn t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma birthBumpIn_le_one (t : ℝ) : birthBumpIn t ≤ 1 := by
  unfold birthBumpIn
  have h1 := Real.smoothTransition.le_one (2 * (1 + t))
  have h2 := Real.smoothTransition.le_one (2 * (1 - t))
  have h2' := Real.smoothTransition.nonneg (2 * (1 - t))
  nlinarith

lemma birthBumpIn_zero_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : birthBumpIn t = 0 := by
  unfold birthBumpIn
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma birthBumpIn_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : birthBumpIn t = 0 := by
  unfold birthBumpIn
  rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 - t)) (by linarith), mul_zero]

lemma birthBumpIn_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    birthBumpIn t = 1 := by
  unfold birthBumpIn
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

lemma birthBumpIn_eq_left {t : ℝ} (ht : t ≤ 1 / 2) :
    birthBumpIn t = Real.smoothTransition (2 * (1 + t)) := by
  unfold birthBumpIn
  rw [Real.smoothTransition.one_of_one_le (x := 2 * (1 - t)) (by linarith), mul_one]

lemma birthBumpIn_eq_right {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) :
    birthBumpIn t = Real.smoothTransition (2 * (1 - t)) := by
  unfold birthBumpIn
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma birthBumpIn_eq_half_iff {t : ℝ} :
    birthBumpIn t = 1 / 2 ↔ t = -(3 / 4 : ℝ) ∨ t = (3 / 4 : ℝ) := by
  constructor
  · intro h
    by_cases hle : t ≤ -(1 / 2 : ℝ)
    · rw [birthBumpIn_eq_left (by linarith), smoothTransition_eq_half_iff] at h
      left; linarith
    · by_cases hge : (1 / 2 : ℝ) ≤ t
      · rw [birthBumpIn_eq_right (by linarith), smoothTransition_eq_half_iff] at h
        right; linarith
      · rw [birthBumpIn_one_of_mem_Icc ⟨le_of_not_ge hle, le_of_not_ge hge⟩] at h
        norm_num at h
  · rintro (rfl | rfl)
    · rw [birthBumpIn_eq_left (by norm_num)]
      convert smoothTransition_half using 2; norm_num
    · rw [birthBumpIn_eq_right (by norm_num)]
      convert smoothTransition_half using 2; norm_num

lemma hasDerivAt_birthBumpIn_neg : HasDerivAt birthBumpIn 4 (-(3 / 4 : ℝ)) := by
  have hev : birthBumpIn =ᶠ[𝓝 (-(3 / 4 : ℝ))] fun t => Real.smoothTransition (2 * (1 + t)) :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by norm_num : (-(3 / 4 : ℝ)) < 1 / 2))
      fun t ht => birthBumpIn_eq_left (le_of_lt ht)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 (-(3 / 4 : ℝ)) := by
    simpa using ((hasDerivAt_id (-(3 / 4 : ℝ))).const_add (1 : ℝ)).const_mul (2 : ℝ)
  have h2 : HasDerivAt Real.smoothTransition 2 (2 * (1 + (-(3 / 4 : ℝ)))) := by
    convert hasDerivAt_smoothTransition_half using 1; norm_num
  have hcomp := h2.comp (-(3 / 4 : ℝ)) h1
  have hval : (2 : ℝ) * 2 = 4 := by norm_num
  rw [hval] at hcomp
  exact hcomp

lemma hasDerivAt_birthBumpIn_pos : HasDerivAt birthBumpIn (-4) (3 / 4 : ℝ) := by
  have hev : birthBumpIn =ᶠ[𝓝 (3 / 4 : ℝ)] fun t => Real.smoothTransition (2 * (1 - t)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 3 / 4))
      fun t ht => birthBumpIn_eq_right (le_of_lt ht)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) (3 / 4 : ℝ) := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) (3 / 4 : ℝ) := by
      simpa using (hasDerivAt_id' (3 / 4 : ℝ)).const_sub (1 : ℝ)
    simpa using hsub.const_mul (2 : ℝ)
  have h2 : HasDerivAt Real.smoothTransition 2 (2 * (1 - (3 / 4 : ℝ))) := by
    convert hasDerivAt_smoothTransition_half using 1; norm_num
  have hcomp := h2.comp (3 / 4 : ℝ) h1
  have hval : (2 : ℝ) * (-2) = -4 := by norm_num
  rw [hval] at hcomp
  exact hcomp

/-- Compensating nonnegative bump supported on `(1, 2)` and equal to `1` on `[5/4, 7/4]`. -/
def birthBumpOut (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t - 1)) * Real.smoothTransition (4 * (2 - t))

lemma contDiff_birthBumpOut : ContDiff ℝ ∞ birthBumpOut :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma birthBumpOut_nonneg (t : ℝ) : 0 ≤ birthBumpOut t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma birthBumpOut_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : birthBumpOut t = 0 := by
  unfold birthBumpOut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma birthBumpOut_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : birthBumpOut t = 0 := by
  unfold birthBumpOut
  rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (2 - t)) (by linarith), mul_zero]

lemma birthBumpOut_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (5 / 4 : ℝ) (7 / 4)) :
    birthBumpOut t = 1 := by
  unfold birthBumpOut
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

private def birthI1 : ℝ := ∫ t in (-1 : ℝ)..1, 2 * birthBumpIn t
private def birthIout : ℝ := ∫ t in (1 : ℝ)..2, birthBumpOut t
private def birthCompAlpha : ℝ := birthI1 / birthIout

private lemma birthI1_bounds : 0 ≤ birthI1 ∧ birthI1 ≤ 4 := by
  have hint : IntervalIntegrable (fun t => 2 * birthBumpIn t) volume (-1) 1 :=
    (continuous_const.mul contDiff_birthBumpIn.continuous).intervalIntegrable _ _
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
      mul_nonneg (by norm_num) (birthBumpIn_nonneg t)
  · have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      hint ((continuous_const (y := (2 : ℝ))).intervalIntegrable _ _)
      (fun t _ => by linarith [birthBumpIn_le_one t])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    unfold birthI1; linarith

private lemma birthIout_ge_half : (1 / 2 : ℝ) ≤ birthIout := by
  have hint : ∀ a b : ℝ, IntervalIntegrable birthBumpOut volume a b := fun a b =>
    contDiff_birthBumpOut.continuous.intervalIntegrable a b
  unfold birthIout
  have hsplit : ∫ t in (1 : ℝ)..2, birthBumpOut t =
      (∫ t in (1 : ℝ)..(5 / 4), birthBumpOut t) +
      (∫ t in (5 / 4 : ℝ)..(7 / 4), birthBumpOut t) +
      (∫ t in (7 / 4 : ℝ)..2, birthBumpOut t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hnn1 : 0 ≤ ∫ t in (1 : ℝ)..(5 / 4), birthBumpOut t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => birthBumpOut_nonneg t
  have hnn2 : 0 ≤ ∫ t in (7 / 4 : ℝ)..2, birthBumpOut t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => birthBumpOut_nonneg t
  have hmid : ∫ t in (5 / 4 : ℝ)..(7 / 4), birthBumpOut t = 1 / 2 := by
    have heq : EqOn birthBumpOut (fun _ => (1 : ℝ)) (uIcc (5 / 4 : ℝ) (7 / 4)) := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact birthBumpOut_one_of_mem_Icc ht
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  linarith

private lemma birthCompAlpha_nonneg : 0 ≤ birthCompAlpha :=
  div_nonneg birthI1_bounds.1 (by linarith [birthIout_ge_half])

/-- Derivative perturbation `s ↦ -2 * birthBumpIn s + birthCompAlpha * birthBumpOut s`. -/
def birthDerivShift (s : ℝ) : ℝ :=
  -2 * birthBumpIn s + birthCompAlpha * birthBumpOut s

lemma contDiff_birthDerivShift : ContDiff ℝ ∞ birthDerivShift :=
  (contDiff_const.mul contDiff_birthBumpIn).add (contDiff_const.mul contDiff_birthBumpOut)

lemma birthDerivShift_zero_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : birthDerivShift s = 0 := by
  simp [birthDerivShift, birthBumpIn_zero_of_le_neg_one hs, birthBumpOut_zero_of_le_one (by linarith)]

lemma birthDerivShift_zero_of_two_le {s : ℝ} (hs : 2 ≤ s) : birthDerivShift s = 0 := by
  simp [birthDerivShift, birthBumpIn_zero_of_one_le (by linarith), birthBumpOut_zero_of_two_le hs]

lemma one_add_birthDerivShift_eq_zero_iff (s : ℝ) :
    1 + birthDerivShift s = 0 ↔ s = -(3 / 4 : ℝ) ∨ s = (3 / 4 : ℝ) := by
  by_cases h1 : s ≤ 1
  · rw [birthDerivShift, birthBumpOut_zero_of_le_one h1, mul_zero, add_zero]
    rw [← birthBumpIn_eq_half_iff]
    constructor <;> intro h <;> linarith
  · push Not at h1
    rw [birthDerivShift, birthBumpIn_zero_of_one_le h1.le, mul_zero, zero_add]
    have hnn : 0 ≤ birthCompAlpha * birthBumpOut s :=
      mul_nonneg birthCompAlpha_nonneg (birthBumpOut_nonneg s)
    constructor
    · intro h; linarith
    · rintro (rfl | rfl) <;> linarith

lemma hasDerivAt_birthDerivShift_neg : HasDerivAt birthDerivShift (-8) (-(3 / 4 : ℝ)) := by
  have hev : birthDerivShift =ᶠ[𝓝 (-(3 / 4 : ℝ))] fun s => -2 * birthBumpIn s :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by norm_num : (-(3 / 4 : ℝ)) < 1)) fun s hs => by
      simp [birthDerivShift, birthBumpOut_zero_of_le_one (le_of_lt hs)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert hasDerivAt_birthBumpIn_neg.const_mul (-2 : ℝ) using 1; norm_num

lemma hasDerivAt_birthDerivShift_pos : HasDerivAt birthDerivShift 8 (3 / 4 : ℝ) := by
  have hev : birthDerivShift =ᶠ[𝓝 (3 / 4 : ℝ)] fun s => -2 * birthBumpIn s :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)) fun s hs => by
      simp [birthDerivShift, birthBumpOut_zero_of_le_one (le_of_lt hs)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert hasDerivAt_birthBumpIn_pos.const_mul (-2 : ℝ) using 1; norm_num

/-- Smooth compactly supported 1D birth perturbation `birthDelta x = ∫_{-1}^x birthDerivShift t dt`,
vanishing outside `(-1, 2)` and taking values in `[-4, 0]`. -/
def birthDelta (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..x, birthDerivShift t

lemma hasDerivAt_birthDelta (x : ℝ) : HasDerivAt birthDelta (birthDerivShift x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_birthDerivShift.continuous.intervalIntegrable _ _)
    contDiff_birthDerivShift.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    contDiff_birthDerivShift.continuous.continuousAt

lemma contDiff_birthDelta : ContDiff ℝ ∞ birthDelta :=
  contDiff_infty_of_hasDerivAt hasDerivAt_birthDelta contDiff_birthDerivShift

lemma birthDelta_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : birthDelta x = 0 := by
  unfold birthDelta
  rw [intervalIntegral.integral_symm]
  have heq : EqOn birthDerivShift (fun _ => (0 : ℝ)) (uIcc x (-1 : ℝ)) := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    exact birthDerivShift_zero_of_le_neg_one ht.2
  rw [intervalIntegral.integral_congr heq]; simp

private lemma birthDelta_two : birthDelta 2 = 0 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable birthDerivShift volume a b := fun a b =>
    contDiff_birthDerivShift.continuous.intervalIntegrable a b
  unfold birthDelta
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 2)]
  have h1 : ∫ t in (-1 : ℝ)..1, birthDerivShift t = -birthI1 := by
    have heq : EqOn birthDerivShift (fun t => -(2 * birthBumpIn t)) (uIcc (-1 : ℝ) 1) := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [birthDerivShift, birthBumpOut_zero_of_le_one ht.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg]; rfl
  have h2 : ∫ t in (1 : ℝ)..2, birthDerivShift t = birthCompAlpha * birthIout := by
    have heq : EqOn birthDerivShift (fun t => birthCompAlpha * birthBumpOut t) (uIcc (1 : ℝ) 2) := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [birthDerivShift, birthBumpIn_zero_of_one_le ht.1]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]; rfl
  rw [h1, h2]
  have hne : birthIout ≠ 0 := by linarith [birthIout_ge_half]
  unfold birthCompAlpha
  field_simp [hne]; ring

lemma birthDelta_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : birthDelta x = 0 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable birthDerivShift volume a b := fun a b =>
    contDiff_birthDerivShift.continuous.intervalIntegrable a b
  unfold birthDelta
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 2) (hint 2 x)]
  have htail : ∫ t in (2 : ℝ)..x, birthDerivShift t = 0 := by
    have heq : EqOn birthDerivShift (fun _ => (0 : ℝ)) (uIcc (2 : ℝ) x) := fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      exact birthDerivShift_zero_of_two_le ht.1
    rw [intervalIntegral.integral_congr heq]; simp
  have htwo_eq : ∫ t in (-1 : ℝ)..2, birthDerivShift t = 0 := birthDelta_two
  rw [htwo_eq, htail, add_zero]

lemma abs_birthDelta_le_four (x : ℝ) : |birthDelta x| ≤ 4 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable birthDerivShift volume a b := fun a b =>
    contDiff_birthDerivShift.continuous.intervalIntegrable a b
  by_cases hneg : x ≤ -1
  · rw [birthDelta_zero_of_le_neg_one hneg, abs_zero]; norm_num
  · by_cases htwo : 2 ≤ x
    · rw [birthDelta_zero_of_two_le htwo, abs_zero]; norm_num
    · push Not at hneg htwo
      by_cases h1 : x ≤ 1
      · have hle0 : birthDelta x ≤ 0 := by
          unfold birthDelta
          have hnn : 0 ≤ ∫ t in (-1 : ℝ)..x, -birthDerivShift t :=
            intervalIntegral.integral_nonneg hneg.le fun t ht => by
              rw [birthDerivShift, birthBumpOut_zero_of_le_one (ht.2.trans h1), mul_zero, add_zero]
              linarith [birthBumpIn_nonneg t]
          rw [intervalIntegral.integral_neg] at hnn; linarith
        have hge : -birthI1 ≤ birthDelta x := by
          have hsub : birthDelta 1 - birthDelta x ≤ 0 := by
            have hadd : birthDelta x + ∫ t in x..1, birthDerivShift t = birthDelta 1 :=
              intervalIntegral.integral_add_adjacent_intervals (hint (-1) x) (hint x 1)
            have hnn : 0 ≤ ∫ t in x..1, -birthDerivShift t :=
              intervalIntegral.integral_nonneg h1 fun t ht => by
                rw [birthDerivShift, birthBumpOut_zero_of_le_one ht.2, mul_zero, add_zero]
                linarith [birthBumpIn_nonneg t]
            rw [intervalIntegral.integral_neg] at hnn
            linarith
          have hd1 : birthDelta 1 = -birthI1 := by
            unfold birthDelta
            have heq : EqOn birthDerivShift (fun t => -(2 * birthBumpIn t)) (uIcc (-1 : ℝ) 1) := fun t ht => by
              rw [Set.uIcc_of_le (by norm_num)] at ht
              simp [birthDerivShift, birthBumpOut_zero_of_le_one ht.2]
            rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg]; rfl
          linarith
        rw [abs_le]; constructor <;> linarith [birthI1_bounds.2]
      · push Not at h1
        have hle0 : birthDelta x ≤ 0 := by
          have hadd : birthDelta x + ∫ t in x..2, birthDerivShift t = birthDelta 2 :=
            intervalIntegral.integral_add_adjacent_intervals (hint (-1) x) (hint x 2)
          have hnn : 0 ≤ ∫ t in x..2, birthDerivShift t :=
            intervalIntegral.integral_nonneg htwo.le fun t ht => by
              rw [birthDerivShift, birthBumpIn_zero_of_one_le (h1.le.trans ht.1), mul_zero, zero_add]
              exact mul_nonneg birthCompAlpha_nonneg (birthBumpOut_nonneg t)
          linarith [birthDelta_two]
        have hge : -birthI1 ≤ birthDelta x := by
          have hadd : birthDelta 1 + ∫ t in (1 : ℝ)..x, birthDerivShift t = birthDelta x :=
            intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 x)
          have hnn : 0 ≤ ∫ t in (1 : ℝ)..x, birthDerivShift t :=
            intervalIntegral.integral_nonneg h1.le fun t ht => by
              rw [birthDerivShift, birthBumpIn_zero_of_one_le ht.1, mul_zero, zero_add]
              exact mul_nonneg birthCompAlpha_nonneg (birthBumpOut_nonneg t)
          have hd1 : birthDelta 1 = -birthI1 := by
            unfold birthDelta
            have heq : EqOn birthDerivShift (fun t => -(2 * birthBumpIn t)) (uIcc (-1 : ℝ) 1) := fun t ht => by
              rw [Set.uIcc_of_le (by norm_num)] at ht
              simp [birthDerivShift, birthBumpOut_zero_of_le_one ht.2]
            rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg]; rfl
          linarith
        rw [abs_le]; constructor <;> linarith [birthI1_bounds.2]

/-- Transverse radial squared norm `y₀² + y₁² + y₃² + y₄²` in `ℝ⁵`. -/
def birthRPerpSq (y : Euc5) : ℝ :=
  y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2 + y 4 ^ 2

/-- Sheared height coordinate `y₂ + (y₀² + y₁²) - (y₃² + y₄²)` in `ℝ⁵`. -/
def birthXShift (y : Euc5) : ℝ :=
  y 2 + (y 0 ^ 2 + y 1 ^ 2) - (y 3 ^ 2 + y 4 ^ 2)

/-- Smooth radial cutoff equal to `1` on `[0, ρ²/2]` and `0` on `[ρ², ∞)`. -/
def birthRadBump (ρ s : ℝ) : ℝ :=
  Real.smoothTransition ((ρ ^ 2 - s) / (ρ ^ 2 / 2))

lemma contDiff_birthRadBump (ρ : ℝ) : ContDiff ℝ ∞ (birthRadBump ρ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma birthRadBump_one_of_le {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ≤ ρ ^ 2 / 2) :
    birthRadBump ρ s = 1 := by
  unfold birthRadBump
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma birthRadBump_zero_of_ge {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ^ 2 ≤ s) :
    birthRadBump ρ s = 0 := by
  unfold birthRadBump
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma abs_deriv_birthRadBump_le {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M) (s : ℝ) :
    |deriv (birthRadBump ρ) s| ≤ 2 * M / ρ ^ 2 := by
  have hd_in : HasDerivAt (fun t : ℝ => (ρ ^ 2 - t) / (ρ ^ 2 / 2)) (-(2 / ρ ^ 2)) s := by
    have h1 : HasDerivAt (fun t : ℝ => ρ ^ 2 - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (ρ ^ 2)
    have h2 := h1.div_const (ρ ^ 2 / 2)
    have hval : (-1 : ℝ) / (ρ ^ 2 / 2) = -(2 / ρ ^ 2) := by field_simp [hρ.ne']
    rwa [hval] at h2
  have hd_tr : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((ρ ^ 2 - s) / (ρ ^ 2 / 2))) ((ρ ^ 2 - s) / (ρ ^ 2 / 2)) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) _).hasDerivAt
  have hd : HasDerivAt (birthRadBump ρ)
      (deriv Real.smoothTransition ((ρ ^ 2 - s) / (ρ ^ 2 / 2)) * (-(2 / ρ ^ 2))) s :=
    hd_tr.comp s hd_in
  rw [hd.deriv, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / ρ ^ 2)]
  have h1 := hM ((ρ ^ 2 - s) / (ρ ^ 2 / 2))
  calc |deriv Real.smoothTransition ((ρ ^ 2 - s) / (ρ ^ 2 / 2))| * (2 / ρ ^ 2)
      ≤ M * (2 / ρ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * M / ρ ^ 2 := by ring

/-- **One-Line 5D Local `(2, 3)` Birth Function**:
`localBirth23Fun ρ δ y = y 2 + birthRadBump ρ (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ))`. -/
def localBirth23Fun (ρ δ : ℝ) (y : Euc5) : ℝ :=
  y 2 + birthRadBump ρ (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ))

/-- The two newly born critical points in `ℝ⁵`: index 2 at `(0, 0, 3δ/4, 0, 0)` and index 3 at
`(0, 0, -3δ/4, 0, 0)`. -/
def localBirth23_p2 (δ : ℝ) : Euc5 := mkEuc5 0 0 (3 * δ / 4) 0 0
def localBirth23_p3 (δ : ℝ) : Euc5 := mkEuc5 0 0 (-(3 * δ / 4)) 0 0

lemma contDiff_localBirth23Fun (ρ δ : ℝ) : ContDiff ℝ ∞ (localBirth23Fun ρ δ) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp : ContDiff ℝ ∞ birthRPerpSq :=
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hxs : ContDiff ℝ ∞ birthXShift :=
    ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  exact (hc 2).add (((contDiff_birthRadBump ρ).comp hrp).mul
    (contDiff_const.mul (contDiff_birthDelta.comp (hxs.div_const δ))))

lemma localBirth23Fun_eq_proj2_of_out {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ ^ 2 ≤ birthRPerpSq y ∨ ρ ^ 2 + 2 * δ ≤ |y 2|) :
    localBirth23Fun ρ δ y = y 2 := by
  unfold localBirth23Fun
  rcases hy with hr | h2
  · rw [birthRadBump_zero_of_ge hρ hr, zero_mul, add_zero]
  · by_cases hr : ρ ^ 2 ≤ birthRPerpSq y
    · rw [birthRadBump_zero_of_ge hρ hr, zero_mul, add_zero]
    · push Not at hr
      have h01 : y 0 ^ 2 + y 1 ^ 2 < ρ ^ 2 := by
        unfold birthRPerpSq at hr; linarith [sq_nonneg (y 3), sq_nonneg (y 4)]
      have h34 : y 3 ^ 2 + y 4 ^ 2 < ρ ^ 2 := by
        unfold birthRPerpSq at hr; linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have hnn01 : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
      have hnn34 : 0 ≤ y 3 ^ 2 + y 4 ^ 2 := by positivity
      rcases le_or_gt 0 (y 2) with h2pos | h2neg
      · rw [abs_of_nonneg h2pos] at h2
        have hxs_ge : 2 * δ ≤ birthXShift y := by unfold birthXShift; linarith
        have hdiv : 2 ≤ birthXShift y / δ := (le_div_iff₀ hδ).mpr hxs_ge
        rw [birthDelta_zero_of_two_le hdiv, mul_zero, mul_zero, add_zero]
      · rw [abs_of_neg h2neg] at h2
        have hxs_le : birthXShift y ≤ -δ := by unfold birthXShift; linarith
        have hdiv : birthXShift y / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
        rw [birthDelta_zero_of_le_neg_one hdiv, mul_zero, mul_zero, add_zero]

lemma localBirth23Fun_eq_proj2_of_norm_ge {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {y : Euc5}
    (hy : ρ + ρ ^ 2 + 2 * δ ≤ ‖y‖) : localBirth23Fun ρ δ y = y 2 := by
  apply localBirth23Fun_eq_proj2_of_out hρ hδ
  by_contra hnot
  push Not at hnot
  have hsq : ‖y‖ ^ 2 = birthRPerpSq y + y 2 ^ 2 := by
    rw [norm_sq_euc5]; unfold birthRPerpSq; ring
  have h2sq : y 2 ^ 2 < (ρ ^ 2 + 2 * δ) ^ 2 := by
    have := abs_lt.mp hnot.2; nlinarith
  have hnorm_sq : ‖y‖ ^ 2 < (ρ + (ρ ^ 2 + 2 * δ)) ^ 2 := by
    nlinarith [hnot.1, h2sq, mul_pos hρ (by positivity : 0 < ρ ^ 2 + 2 * δ)]
  have hle : (ρ + ρ ^ 2 + 2 * δ) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  linarith

/-- Explicit Euclidean gradient of `localBirth23Fun ρ δ`. -/
def gradLocalBirth23Fun (ρ δ : ℝ) (y : Euc5) : Euc5 :=
  let b := birthRadBump ρ (birthRPerpSq y)
  let b' := deriv (birthRadBump ρ) (birthRPerpSq y)
  let d := δ * birthDelta (birthXShift y / δ)
  let d' := birthDerivShift (birthXShift y / δ)
  mkEuc5
    (2 * (b' * d + b * d') * y 0)
    (2 * (b' * d + b * d') * y 1)
    (1 + b * d')
    (2 * (b' * d - b * d') * y 3)
    (2 * (b' * d - b * d') * y 4)

private lemma contDiffOn_mkEuc5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f0 f1 f2 f3 f4 : E → ℝ}
    (h0 : ContDiffOn ℝ ∞ f0 s) (h1 : ContDiffOn ℝ ∞ f1 s) (h2 : ContDiffOn ℝ ∞ f2 s)
    (h3 : ContDiffOn ℝ ∞ f3 s) (h4 : ContDiffOn ℝ ∞ f4 s) :
    ContDiffOn ℝ ∞ (fun x => mkEuc5 (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) s := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiffOn ℝ ∞ (fun x => ![f0 x, f1 x, f2 x, f3 x, f4 x]) s := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.contDiff.comp_contDiffOn hpi

lemma hasFDerivAt_localBirth23Fun (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : Euc5) :
    HasFDerivAt (localBirth23Fun ρ δ) (innerSL ℝ (gradLocalBirth23Fun ρ δ y)) y := by
  have hp : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) y :=
    fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
  have hsq : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i ^ 2)
      ((2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ)) y := fun i => by
    have h := (hp i).pow 2
    have hle : ((2 : ℕ) • y i ^ (2 - 1)) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) =
        (2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) := by
      simp [nsmul_eq_mul, pow_one]
    rwa [hle] at h
  have hrp : HasFDerivAt birthRPerpSq
      ((2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
       (2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ) +
       (2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ) +
       (2 * y 4) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) y :=
    (((hsq 0).add (hsq 1)).add (hsq 3)).add (hsq 4)
  have hxs : HasFDerivAt birthXShift
      ((EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
       ((2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
        (2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ)) -
       ((2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ) +
        (2 * y 4) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ))) y :=
    ((hp 2).add ((hsq 0).add (hsq 1))).sub ((hsq 3).add (hsq 4))
  have hb_d : HasDerivAt (birthRadBump ρ) (deriv (birthRadBump ρ) (birthRPerpSq y)) (birthRPerpSq y) :=
    ((contDiff_birthRadBump ρ).differentiable (by simp) _).hasDerivAt
  have hb_f := hb_d.comp_hasFDerivAt y hrp
  have hd_d : HasDerivAt (fun s => δ * birthDelta (s / δ))
      (birthDerivShift (birthXShift y / δ)) (birthXShift y) := by
    have h1 : HasDerivAt (fun s : ℝ => s / δ) (1 / δ) (birthXShift y) := by
      simpa using (hasDerivAt_id' (birthXShift y)).div_const δ
    have h2 := ((hasDerivAt_birthDelta (birthXShift y / δ)).comp (birthXShift y) h1).const_mul δ
    have hval : δ * (birthDerivShift (birthXShift y / δ) * (1 / δ)) =
        birthDerivShift (birthXShift y / δ) := by field_simp [hδ.ne']
    rw [hval] at h2
    exact h2
  have hd_f := hd_d.comp_hasFDerivAt y hxs
  have htot := (hp 2).add (hb_f.mul hd_f)
  refine htot.congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, inner_euc5, gradLocalBirth23Fun, EuclideanSpace.proj]
  ring

/-- Exact critical point characterization of `localBirth23Fun ρ δ` whenever `8 * M * δ < ρ ^ 2`. -/
theorem localBirth23Fun_critical_iff {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (y : Euc5) :
    fderiv ℝ (localBirth23Fun ρ δ) y = 0 ↔ y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [(hasFDerivAt_localBirth23Fun ρ hδ y).fderiv]
  have hiff : innerSL ℝ (gradLocalBirth23Fun ρ δ y) = 0 ↔ gradLocalBirth23Fun ρ δ y = 0 := by
    constructor
    · intro h
      have := congrArg (fun L => L (gradLocalBirth23Fun ρ δ y)) h
      simp only [innerSL_apply_apply, zero_apply, inner_self_eq_zero] at this
      exact this
    · intro h; rw [h, map_zero]
  rw [hiff]
  constructor
  · intro h0
    have hc : ∀ i : Fin 5, gradLocalBirth23Fun ρ δ y i = 0 := fun i => by rw [h0]; rfl
    have h2 : 1 + birthRadBump ρ (birthRPerpSq y) * birthDerivShift (birthXShift y / δ) = 0 := hc 2
    have hbd_eq : birthRadBump ρ (birthRPerpSq y) * birthDerivShift (birthXShift y / δ) = -1 := by linarith
    have hprod_lt : |deriv (birthRadBump ρ) (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ))| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      have h1 := abs_deriv_birthRadBump_le hρ hM (birthRPerpSq y)
      have h2' := abs_birthDelta_le_four (birthXShift y / δ)
      have hmul : |deriv (birthRadBump ρ) (birthRPerpSq y)| * (δ * |birthDelta (birthXShift y / δ)|) ≤
          (2 * M / ρ ^ 2) * (δ * 4) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2' hδ.le) (by positivity) (by positivity)
      have hlt : (2 * M / ρ ^ 2) * (δ * 4) < 1 := by
        rw [show (2 * M / ρ ^ 2) * (δ * 4) = (8 * M * δ) / ρ ^ 2 by ring, div_lt_one (by positivity)]
        exact hsmall
      linarith
    have hne_neg : deriv (birthRadBump ρ) (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ)) + (-1) ≠ 0 := by
      have := (abs_lt.mp hprod_lt).2; linarith
    have hne_pos : deriv (birthRadBump ρ) (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ)) - (-1) ≠ 0 := by
      have := (abs_lt.mp hprod_lt).1; linarith
    have hy0 : y 0 = 0 := by
      have h := hc 0; simp only [gradLocalBirth23Fun, mkEuc5_zero, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_neg (by linarith)
      · exact hy
    have hy1 : y 1 = 0 := by
      have h := hc 1; simp only [gradLocalBirth23Fun, mkEuc5_one, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_neg (by linarith)
      · exact hy
    have hy3 : y 3 = 0 := by
      have h := hc 3; simp only [gradLocalBirth23Fun, mkEuc5_three, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_pos (by linarith)
      · exact hy
    have hy4 : y 4 = 0 := by
      have h := hc 4; simp only [gradLocalBirth23Fun, mkEuc5_four, hbd_eq] at h
      rcases mul_eq_zero.mp h with hfac | hy
      · exfalso; exact hne_pos (by linarith)
      · exact hy
    have hrp0 : birthRPerpSq y = 0 := by simp [birthRPerpSq, hy0, hy1, hy3, hy4]
    have hxs0 : birthXShift y = y 2 := by simp [birthXShift, hy0, hy1, hy3, hy4]
    rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs0] at h2
    rcases (one_add_birthDerivShift_eq_zero_iff (y 2 / δ)).mp h2 with hneg | hpos
    · right
      have hy2 : y 2 = -(3 * δ / 4) := by
        have := (div_eq_iff hδ.ne').mp hneg; linarith
      exact euc5_ext hy0 hy1 hy2 hy3 hy4
    · left
      have hy2 : y 2 = 3 * δ / 4 := by
        have := (div_eq_iff hδ.ne').mp hpos; linarith
      exact euc5_ext hy0 hy1 hy2 hy3 hy4
  · rintro (rfl | rfl)
    · apply euc5_ext
      · simp [gradLocalBirth23Fun, localBirth23_p2]
      · simp [gradLocalBirth23Fun, localBirth23_p2]
      · simp only [gradLocalBirth23Fun, localBirth23_p2, mkEuc5_two]
        have hrp0 : birthRPerpSq (mkEuc5 0 0 (3 * δ / 4) 0 0) = 0 := by simp [birthRPerpSq]
        have hxs : birthXShift (mkEuc5 0 0 (3 * δ / 4) 0 0) / δ = 3 / 4 := by
          simp only [birthXShift, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          field_simp [hδ.ne']; ring
        rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]
        exact (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
      · simp [gradLocalBirth23Fun, localBirth23_p2]
      · simp [gradLocalBirth23Fun, localBirth23_p2]
    · apply euc5_ext
      · simp [gradLocalBirth23Fun, localBirth23_p3]
      · simp [gradLocalBirth23Fun, localBirth23_p3]
      · simp only [gradLocalBirth23Fun, localBirth23_p3, mkEuc5_two]
        have hrp0 : birthRPerpSq (mkEuc5 0 0 (-(3 * δ / 4)) 0 0) = 0 := by simp [birthRPerpSq]
        have hxs : birthXShift (mkEuc5 0 0 (-(3 * δ / 4)) 0 0) / δ = -(3 / 4) := by
          simp only [birthXShift, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          field_simp [hδ.ne']; ring
        rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]
        exact (one_add_birthDerivShift_eq_zero_iff (-(3 / 4))).mpr (Or.inl rfl)
      · simp [gradLocalBirth23Fun, localBirth23_p3]
      · simp [gradLocalBirth23Fun, localBirth23_p3]

/-- Exact diagonal Hessian derivative of `gradLocalBirth23Fun` at `p₂` (`diag(-2, -2, +8/δ, +2, +2)`)
and `p₃` (`diag(-2, -2, -8/δ, +2, +2)`), proving BOTH nondegeneracy AND exact Morse indices `2, 3`! -/
private lemma hasFDerivAt_gradLocalBirth23Fun_crit {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {s : ℝ} (hs : s = 3 / 4 ∨ s = -(3 / 4)) :
    let p : Euc5 := mkEuc5 0 0 (s * δ) 0 0
    let c2 : ℝ := if s = 3 / 4 then 8 / δ else -(8 / δ)
    let L : Euc5 →L[ℝ] Euc5 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => mkEuc5 (-2 * v 0) (-2 * v 1) (c2 * v 2) (2 * v 3) (2 * v 4)
          map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
          map_smul' := fun r v => by apply euc5_ext <;> simp <;> ring }
    HasFDerivAt (gradLocalBirth23Fun ρ δ) L p := by
  intro p c2 L
  have hrp_p : birthRPerpSq p = 0 := by simp [birthRPerpSq, p]
  have hxs_p : birthXShift p / δ = s := by
    simp only [birthXShift, p, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    field_simp [hδ.ne']; ring
  have hopen : IsOpen {z : Euc5 | birthRPerpSq z < ρ ^ 2 / 2} :=
    isOpen_lt (by
      have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i =>
        (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
      exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)) continuous_const
  have hp_in : p ∈ {z : Euc5 | birthRPerpSq z < ρ ^ 2 / 2} := by
    change birthRPerpSq p < ρ ^ 2 / 2; rw [hrp_p]; positivity
  have hev : gradLocalBirth23Fun ρ δ =ᶠ[𝓝 p] fun z =>
      let d' := birthDerivShift (birthXShift z / δ)
      mkEuc5 (2 * d' * z 0) (2 * d' * z 1) (1 + d') (-2 * d' * z 3) (-2 * d' * z 4) := by
    filter_upwards [hopen.mem_nhds hp_in] with z hz
    have hb1 : birthRadBump ρ (birthRPerpSq z) = 1 := birthRadBump_one_of_le hρ (le_of_lt hz)
    have hb'0 : deriv (birthRadBump ρ) (birthRPerpSq z) = 0 := by
      have hev_b : birthRadBump ρ =ᶠ[𝓝 (birthRPerpSq z)] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hz) fun t ht =>
          birthRadBump_one_of_le hρ (le_of_lt ht)
      rw [hev_b.deriv_eq, deriv_const]
    apply euc5_ext <;> simp [gradLocalBirth23Fun, hb1, hb'0] <;> ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hd'_p : birthDerivShift (birthXShift p / δ) = -1 := by
    rw [hxs_p]
    have h := (one_add_birthDerivShift_eq_zero_iff s).mpr (hs.symm)
    linarith
  have hd'_deriv : HasDerivAt birthDerivShift (c2 * δ) s := by
    rcases hs with rfl | rfl
    · simp only [c2, ↓reduceIte]
      have : (8 / δ) * δ = 8 := div_mul_cancel₀ 8 hδ.ne'
      rw [this]; exact hasDerivAt_birthDerivShift_pos
    · have hne : (-(3 / 4 : ℝ)) ≠ 3 / 4 := by norm_num
      simp only [c2, hne, ↓reduceIte]
      have : (-(8 / δ)) * δ = -8 := by field_simp [hδ.ne']
      rw [this]; exact hasDerivAt_birthDerivShift_neg
  have hp_proj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc5 => z i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
  have hxs_f : HasFDerivAt (fun z : Euc5 => birthXShift z / δ) ((1 / δ) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ)) p := by
    have hsq0 : ∀ i : Fin 5, i ≠ 2 → HasFDerivAt (fun z : Euc5 => z i ^ 2) 0 p := fun i hi => by
      have h := (hp_proj i).pow 2
      have hpi : p i = 0 := by fin_cases i <;> simp [p] at hi ⊢
      refine h.congr_fderiv ?_
      ext v; simp [hpi]
    have h1 : HasFDerivAt birthXShift (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) p := by
      have hraw := ((hp_proj 2).add ((hsq0 0 (by decide)).add (hsq0 1 (by decide)))).sub
        ((hsq0 3 (by decide)).add (hsq0 4 (by decide)))
      exact hraw.congr_fderiv (by simp)
    have hmul : HasFDerivAt (fun z : Euc5 => birthXShift z * δ⁻¹) (δ⁻¹ • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ)) p := by
      have := h1.mul_const δ⁻¹
      refine this.congr_fderiv ?_
      ext v; simp
    have hfun : (fun z : Euc5 => birthXShift z / δ) = fun z => birthXShift z * δ⁻¹ := by
      ext z; rw [div_eq_mul_inv]
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v; simp [div_eq_inv_mul]
  have hd'_f : HasFDerivAt (fun z : Euc5 => birthDerivShift (birthXShift z / δ))
      (c2 • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ)) p := by
    have h1 : HasDerivAt birthDerivShift (c2 * δ) (birthXShift p / δ) := by rwa [hxs_p]
    have hcomp := h1.comp_hasFDerivAt p hxs_f
    refine hcomp.congr_fderiv ?_
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hδ.ne']
  have hc0 : HasFDerivAt (fun z : Euc5 => 2 * birthDerivShift (birthXShift z / δ) * z 0)
      ((-2 : ℝ) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ)) p := by
    have h := (hd'_f.const_mul 2).mul (hp_proj 0)
    refine h.congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc1 : HasFDerivAt (fun z : Euc5 => 2 * birthDerivShift (birthXShift z / δ) * z 1)
      ((-2 : ℝ) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ)) p := by
    have h := (hd'_f.const_mul 2).mul (hp_proj 1)
    refine h.congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc2 : HasFDerivAt (fun z : Euc5 => 1 + birthDerivShift (birthXShift z / δ))
      (c2 • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ)) p := by
    have h := (hasFDerivAt_const (1 : ℝ) p).add hd'_f
    refine h.congr_fderiv ?_; simp
  have hc3 : HasFDerivAt (fun z : Euc5 => -2 * birthDerivShift (birthXShift z / δ) * z 3)
      ((2 : ℝ) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ)) p := by
    have h := (hd'_f.const_mul (-2)).mul (hp_proj 3)
    refine h.congr_fderiv ?_; ext v; simp [p, hd'_p]
  have hc4 : HasFDerivAt (fun z : Euc5 => -2 * birthDerivShift (birthXShift z / δ) * z 4)
      ((2 : ℝ) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) p := by
    have h := (hd'_f.const_mul (-2)).mul (hp_proj 4)
    refine h.congr_fderiv ?_; ext v; simp [p, hd'_p]
  -- Assemble 5 coordinates into `Euc5`:
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  let Lpi : Euc5 →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi
      ![(-2 : ℝ) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ),
        (-2 : ℝ) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ),
        c2 • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ),
        (2 : ℝ) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)]
  have hpi : HasFDerivAt (fun z : Euc5 =>
      ![2 * birthDerivShift (birthXShift z / δ) * z 0,
        2 * birthDerivShift (birthXShift z / δ) * z 1,
        1 + birthDerivShift (birthXShift z / δ),
        -2 * birthDerivShift (birthXShift z / δ) * z 3,
        -2 * birthDerivShift (birthXShift z / δ) * z 4]) Lpi p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hcomp := toEuc.hasFDerivAt.comp p hpi
  have hL_eq : (toEuc : (Fin 5 → ℝ) →L[ℝ] Euc5).comp Lpi = L := by
    ext v i
    fin_cases i <;> simp [L, Lpi, toEuc, EuclideanSpace.proj]
  rw [hL_eq] at hcomp
  exact hcomp

theorem localBirth23Fun_hessian_bijective {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {y : Euc5} (hy : y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ) :
    Function.Bijective (fderiv ℝ (fderiv ℝ (localBirth23Fun ρ δ)) y) := by
  have hfd_eq : fderiv ℝ (localBirth23Fun ρ δ) = fun z => innerSL ℝ (gradLocalBirth23Fun ρ δ z) :=
    funext fun z => (hasFDerivAt_localBirth23Fun ρ hδ z).fderiv
  rw [hfd_eq]
  have hs : ∃ s : ℝ, (s = 3 / 4 ∨ s = -(3 / 4)) ∧ y = mkEuc5 0 0 (s * δ) 0 0 := by
    rcases hy with rfl | rfl
    · exact ⟨3 / 4, Or.inl rfl, by apply euc5_ext <;> simp [localBirth23_p2]; ring⟩
    · exact ⟨-(3 / 4), Or.inr rfl, by apply euc5_ext <;> simp [localBirth23_p3]; ring⟩
  rcases hs with ⟨s, hs, rfl⟩
  have hgrad := hasFDerivAt_gradLocalBirth23Fun_crit (ρ := ρ) hρ hδ hs
  have hcomp := (innerSL ℝ : Euc5 →L[ℝ] (Euc5 →L[ℝ] ℝ)).hasFDerivAt.comp _ hgrad
  change Function.Bijective (fderiv ℝ (⇑(innerSL ℝ) ∘ gradLocalBirth23Fun ρ δ) _)
  rw [hcomp.fderiv]
  let c2 : ℝ := if s = 3 / 4 then 8 / δ else -(8 / δ)
  have hc2_ne : c2 ≠ 0 := by
    dsimp only [c2]; split_ifs <;> [exact div_ne_zero (by norm_num) hδ.ne';
      exact neg_ne_zero.mpr (div_ne_zero (by norm_num) hδ.ne')]
  have hL_bij : Function.Bijective
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Euc5 => mkEuc5 (-2 * v 0) (-2 * v 1) (c2 * v 2) (2 * v 3) (2 * v 4)
           map_add' := fun u v => by apply euc5_ext <;> simp <;> ring
           map_smul' := fun r v => by apply euc5_ext <;> simp <;> ring } : Euc5 →ₗ[ℝ] Euc5)) := by
    constructor
    · intro u v huv
      apply euc5_ext
      · have := congrArg (fun z : Euc5 => z 0) huv; simp at this; linarith
      · have := congrArg (fun z : Euc5 => z 1) huv; simp at this; linarith
      · have := congrArg (fun z : Euc5 => z 2) huv; simp at this; exact this.resolve_right hc2_ne
      · have := congrArg (fun z : Euc5 => z 3) huv; simp at this; linarith
      · have := congrArg (fun z : Euc5 => z 4) huv; simp at this; linarith
    · intro w
      refine ⟨mkEuc5 (w 0 / (-2)) (w 1 / (-2)) (w 2 / c2) (w 3 / 2) (w 4 / 2), ?_⟩
      apply euc5_ext <;> simp [mul_div_cancel₀ _ hc2_ne] <;> ring
  exact (InnerProductSpace.toDual ℝ Euc5).bijective.comp hL_bij

/-- 1D smooth Morse chart at `s₀ * δ` (`s₀ = ±3/4`) for `x ↦ x + δ * birthDelta (x / δ)`. -/
private lemma exists_localBirth23_1d_morseChart {δ s₀ sgn : ℝ} (hδ : 0 < δ)
    (hcase : (s₀ = 3 / 4 ∧ sgn = 1) ∨ (s₀ = -(3 / 4) ∧ sgn = -1)) :
    ∃ (ψ : OpenPartialHomeomorph ℝ ℝ),
      s₀ * δ ∈ ψ.source ∧ ψ (s₀ * δ) = 0 ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ t ∈ ψ.target, (ψ.symm t + δ * birthDelta (ψ.symm t / δ)) =
        (s₀ * δ + δ * birthDelta s₀) + sgn * t ^ 2 := by
  let g : ℝ → ℝ := fun x => x + δ * birthDelta (x / δ)
  let x₀ : ℝ := s₀ * δ
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_id.add (contDiff_const.mul (contDiff_birthDelta.comp (contDiff_id.div_const δ)))
  have hg_d1 : ∀ x, HasDerivAt g (1 + birthDerivShift (x / δ)) x := fun x => by
    have h1 : HasDerivAt (fun r : ℝ => r / δ) (1 / δ) x := by simpa using (hasDerivAt_id' x).div_const δ
    have h2 := ((hasDerivAt_birthDelta (x / δ)).comp x h1).const_mul δ
    have hsum := (hasDerivAt_id' x).add h2
    have hval : 1 + δ * (birthDerivShift (x / δ) * (1 / δ)) = 1 + birthDerivShift (x / δ) := by
      field_simp [hδ.ne']
    rw [hval] at hsum
    exact hsum
  have hx₀_div : x₀ / δ = s₀ := by dsimp [x₀]; field_simp [hδ.ne']
  have hg'_0 : deriv g x₀ = 0 := by
    rw [(hg_d1 x₀).deriv, hx₀_div]
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (one_add_birthDerivShift_eq_zero_iff _).mpr (Or.inr rfl)
    · exact (one_add_birthDerivShift_eq_zero_iff _).mpr (Or.inl rfl)
  have hg''_0 : HasDerivAt (deriv g) (sgn * (8 / δ)) x₀ := by
    have hEq : deriv g = fun x => 1 + birthDerivShift (x / δ) := funext fun x => (hg_d1 x).deriv
    rw [hEq]
    have h1 : HasDerivAt (fun r : ℝ => r / δ) (1 / δ) x₀ := by simpa using (hasDerivAt_id' x₀).div_const δ
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 : HasDerivAt birthDerivShift 8 (x₀ / δ) := by rw [hx₀_div]; exact hasDerivAt_birthDerivShift_pos
      have hcomp := (h2.comp x₀ h1).const_add (1 : ℝ)
      have hval : (8 : ℝ) * (1 / δ) = 1 * (8 / δ) := by ring
      rw [hval] at hcomp; exact hcomp
    · have h2 : HasDerivAt birthDerivShift (-8) (x₀ / δ) := by rw [hx₀_div]; exact hasDerivAt_birthDerivShift_neg
      have hcomp := (h2.comp x₀ h1).const_add (1 : ℝ)
      have hval : (-8 : ℝ) * (1 / δ) = (-1) * (8 / δ) := by ring
      rw [hval] at hcomp; exact hcomp
  let h1 : Euc 1 → ℝ := fun z => sgn * (g (x₀ + z 0) - g x₀)
  have hh1_cd : ContDiff ℝ ∞ h1 :=
    contDiff_const.mul ((hg_cd.comp (contDiff_const.add (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ).contDiff)).sub contDiff_const)
  have hh1_0 : h1 0 = 0 := by simp [h1]
  have hh1_d0 : fderiv ℝ h1 0 = 0 := by
    have hd : HasDerivAt (fun r : ℝ => sgn * (g (x₀ + r) - g x₀)) 0 0 := by
      have h1' : HasDerivAt (fun r : ℝ => x₀ + r) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_add x₀
      have h2' := ((hg_d1 (x₀ + 0)).comp 0 h1').sub_const (g x₀)
      have h3' := h2'.const_mul sgn
      have hval : sgn * ((1 + birthDerivShift ((x₀ + 0) / δ)) * 1) = 0 := by
        rw [add_zero, ← (hg_d1 x₀).deriv, hg'_0]; ring
      rw [hval] at h3'
      exact h3'
    have hf := hd.comp_hasFDerivAt (0 : Euc 1) (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ).hasFDerivAt
    have hfun : h1 = (fun r : ℝ => sgn * (g (x₀ + r) - g x₀)) ∘ (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) := rfl
    rw [hfun, hf.fderiv]; simp
  obtain ⟨A, hA_cd, _, hA_eq, _⟩ := hadamard_quadratic_critical_smooth (r := 1) zero_lt_one
    hh1_cd.contDiffOn hh1_0 hh1_d0
  let emb1 : ℝ → Euc 1 := fun r => WithLp.toLp 2 ![r]
  have hemb1_cd : ContDiff ℝ ∞ emb1 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id)
  have hemb1_ball : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, emb1 r ∈ Metric.ball (0 : Euc 1) 1 := fun r hr => by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖emb1 r‖ = |r| := by
      rw [EuclideanSpace.norm_eq]
      simp [emb1, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_lt]; exact hr
  let q : ℝ → ℝ := fun r => A (emb1 r) 0 0
  have hq_cdOn : ContDiffOn ℝ ∞ q (Set.Ioo (-1 : ℝ) 1) :=
    (hA_cd 0 0).comp hemb1_cd.contDiffOn hemb1_ball
  have hq_id : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, sgn * (g (x₀ + r) - g x₀) = q r * r ^ 2 := fun r hr => by
    have h := hA_eq (emb1 r) (hemb1_ball r hr)
    have h' : sgn * (g (x₀ + r) - g x₀) = r * q r * r := by
      simpa [h1, q, emb1] using h
    rw [h']; ring
  have hq0 : q 0 = 4 / δ := by
    have hlim1 : Tendsto (fun r : ℝ => sgn * (deriv g (x₀ + r) - deriv g x₀) / r) (𝓝[≠] 0) (𝓝 (8 / δ)) := by
      have hadd0 : HasDerivAt (fun r : ℝ => x₀ + r) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add x₀
      have houter : HasDerivAt (fun y => sgn * deriv g y) (sgn * (sgn * (8 / δ))) (x₀ + 0) := by
        simpa [add_zero] using hg''_0.const_mul sgn
      have hcomp := houter.comp (0 : ℝ) hadd0
      have h' : HasDerivAt (fun r : ℝ => sgn * deriv g (x₀ + r)) (8 / δ) 0 := by
        have hval : sgn * (sgn * (8 / δ)) * 1 = 8 / δ := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> ring
        rw [hval] at hcomp; exact hcomp
      rw [hasDerivAt_iff_tendsto_slope_zero] at h'
      refine h'.congr' (Filter.Eventually.of_forall fun r => ?_)
      simp only [smul_eq_mul, add_zero, zero_add, div_eq_inv_mul]; ring
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hq_at0 : ContDiffAt ℝ ∞ q 0 := hq_cdOn.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
    have hlim_q : Tendsto q (𝓝[≠] 0) (𝓝 (q 0)) :=
      hq_at0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hderiv_eq : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, sgn * deriv g (x₀ + r) = deriv q r * r ^ 2 + 2 * q r * r := fun r hr => by
      have hL : HasDerivAt (fun t => sgn * (g (x₀ + t) - g x₀)) (sgn * deriv g (x₀ + r)) r := by
        have h1' : HasDerivAt (fun t : ℝ => x₀ + t) 1 r := by simpa using (hasDerivAt_id' r).const_add x₀
        have h2' := (((hg_d1 (x₀ + r)).comp r h1').sub_const (g x₀)).const_mul sgn
        have hval : sgn * ((1 + birthDerivShift ((x₀ + r) / δ)) * 1) = sgn * deriv g (x₀ + r) := by
          rw [(hg_d1 (x₀ + r)).deriv]; ring
        rw [hval] at h2'; exact h2'
      have hR : HasDerivAt (fun t => q t * t ^ 2) (deriv q r * r ^ 2 + 2 * q r * r) r := by
        have hq' := ((hq_cdOn.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
        have hr2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        have hmul := hq'.mul hr2
        have hval : deriv q r * r ^ 2 + q r * (2 * r) = deriv q r * r ^ 2 + 2 * q r * r := by ring
        rwa [hval] at hmul
      have hev : (fun t => sgn * (g (x₀ + t) - g x₀)) =ᶠ[𝓝 r] fun t => q t * t ^ 2 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hq_id
      exact (hL.congr_of_eventuallyEq hev.symm).unique hR
    have hlim2 : Tendsto (fun r : ℝ => deriv q r * r + 2 * q r) (𝓝[≠] 0) (𝓝 (2 * q 0)) := by
      have hcont_dq : ContinuousAt (deriv q) 0 :=
        (hq_cdOn.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem)
      have h1 : Tendsto (fun r : ℝ => deriv q r * r) (𝓝[≠] 0) (𝓝 (deriv q 0 * 0)) :=
        (hcont_dq.tendsto.mul tendsto_id).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun r : ℝ => 2 * q r) (𝓝[≠] 0) (𝓝 (2 * q 0)) :=
        tendsto_const_nhds.mul hlim_q
      simpa using h1.add h2
    have hlim1' : Tendsto (fun r : ℝ => deriv q r * r + 2 * q r) (𝓝[≠] 0) (𝓝 (8 / δ)) := by
      refine hlim1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem), self_mem_nhdsWithin] with r hr hr0
      have hr_ne : r ≠ 0 := hr0
      rw [hg'_0, sub_zero, hderiv_eq r hr]
      field_simp [hr_ne]
    have h2q : 2 * q 0 = 8 / δ := tendsto_nhds_unique hlim2 hlim1'
    have hhalf : (8 / δ) / 2 = 4 / δ := by ring
    linarith
  let u : ℝ → ℝ := fun x => (x - x₀) * Real.sqrt (q (x - x₀))
  have hq_pos : 0 < q 0 := by rw [hq0]; positivity
  let O : Set ℝ := {x : ℝ | x - x₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < q (x - x₀)}
  have hO_open : IsOpen O := by
    have hsub_open : IsOpen {x : ℝ | x - x₀ ∈ Set.Ioo (-1 : ℝ) 1} :=
      isOpen_Ioo.preimage (continuous_id.sub continuous_const)
    have hq_cont : ContinuousOn (fun x => q (x - x₀)) {x : ℝ | x - x₀ ∈ Set.Ioo (-1 : ℝ) 1} :=
      hq_cdOn.continuousOn.comp (continuous_id.sub continuous_const).continuousOn fun _ hx => hx
    exact hq_cont.isOpen_inter_preimage hsub_open isOpen_Ioi
  have hx₀_O : x₀ ∈ O := ⟨by simp, by simpa [sub_self] using hq_pos⟩
  have hu_cdOn_O : ContDiffOn ℝ ∞ u O := fun x hx => by
    have hsub_at : ContDiffAt ℝ ∞ (fun z : ℝ => z - x₀) x := contDiffAt_id.sub contDiffAt_const
    have hq_at := ContDiffAt.comp (g := q) (f := fun z : ℝ => z - x₀) x
      (hq_cdOn.contDiffAt (isOpen_Ioo.mem_nhds hx.1)) hsub_at
    have hsq_at : ContDiffAt ℝ ∞ Real.sqrt (q (x - x₀)) :=
      ContDiffAt.sqrt contDiffAt_id (ne_of_gt hx.2)
    exact (hsub_at.mul (hsq_at.comp x hq_at)).contDiffWithinAt
  have hu_sm : ContDiffAt ℝ ∞ u x₀ := hu_cdOn_O.contDiffAt (hO_open.mem_nhds hx₀_O)
  have hu_deriv : HasDerivAt u (Real.sqrt (q 0)) x₀ := by
    have hsub_at : ContDiffAt ℝ ∞ (fun z : ℝ => z - x₀) x₀ := contDiffAt_id.sub contDiffAt_const
    have hq_at := ContDiffAt.comp (g := q) (f := fun z : ℝ => z - x₀) x₀
      (hq_cdOn.contDiffAt (isOpen_Ioo.mem_nhds hx₀_O.1)) hsub_at
    have hsq_d : DifferentiableAt ℝ (fun z => Real.sqrt (q (z - x₀))) x₀ :=
      ((ContDiffAt.sqrt contDiffAt_id (by simp [hq_pos.ne'])).comp x₀ hq_at).differentiableAt (by simp)
    have h1 := ((hasDerivAt_id' x₀).sub_const x₀).mul hsq_d.hasDerivAt
    have hval : 1 * Real.sqrt (q (x₀ - x₀)) + (x₀ - x₀) * deriv (fun z => Real.sqrt (q (z - x₀))) x₀ =
        Real.sqrt (q 0) := by simp [sub_self]
    rw [hval] at h1
    exact h1
  have hu_str : HasStrictDerivAt u (Real.sqrt (q 0)) x₀ :=
    (hu_sm.hasStrictFDerivAt_fderiv (by simp)).hasStrictDerivAt
      |> fun h => by
        have := h.hasDerivAt.unique hu_deriv
        rwa [this] at h
  let e_u := hu_str.hasStrictFDerivAt_equiv (Real.sqrt_pos.mpr hq_pos).ne'
  let ψ0 := e_u.toOpenPartialHomeomorph u
  let V : Set ℝ := ψ0.source ∩ O ∩ {x : ℝ | deriv u x ≠ 0}
  have hdu_contOn : ContinuousOn (deriv u) O :=
    (hu_cdOn_O.deriv_of_isOpen hO_open (m := ∞) (by simp)).continuousOn
  have hV_open : IsOpen V := by
    have h1 : IsOpen (O ∩ {x : ℝ | deriv u x ≠ 0}) :=
      hdu_contOn.isOpen_inter_preimage hO_open isOpen_ne
    change IsOpen (ψ0.source ∩ O ∩ {x : ℝ | deriv u x ≠ 0})
    rw [Set.inter_assoc]
    exact ψ0.open_source.inter h1
  have hx₀_V : x₀ ∈ V := ⟨⟨e_u.mem_toOpenPartialHomeomorph_source, hx₀_O⟩, by
    change deriv u x₀ ≠ 0; rw [hu_deriv.deriv]; exact (Real.sqrt_pos.mpr hq_pos).ne'⟩
  let ψ := ψ0.restrOpen V hV_open
  have hx₀_src : x₀ ∈ ψ.source := ⟨hx₀_V.1.1, hx₀_V⟩
  have hψ_x₀ : ψ x₀ = 0 := by change u x₀ = 0; simp [u]
  have hψ_sm : ContDiffOn ℝ ∞ ψ ψ.source := fun x hx =>
    (hu_cdOn_O.contDiffAt (hO_open.mem_nhds hx.2.1.2)).contDiffWithinAt
  have hψs_sm : ContDiffOn ℝ ∞ ψ.symm ψ.target := fun t ht => by
    have hx : ψ.symm t ∈ ψ.source := ψ.map_target ht
    have hu_at : ContDiffAt ℝ ∞ u (ψ.symm t) := hu_cdOn_O.contDiffAt (hO_open.mem_nhds hx.2.1.2)
    have hne : deriv u (ψ.symm t) ≠ 0 := hx.2.2
    have hstr : HasStrictDerivAt u (deriv u (ψ.symm t)) (ψ.symm t) := by
      have h := hu_at.hasStrictFDerivAt_fderiv (by simp)
      have hd := h.hasStrictDerivAt
      have heq : deriv u (ψ.symm t) = _ := hd.hasDerivAt.deriv
      simpa only [heq] using hd
    have hinv_cd : ContDiffAt ℝ ∞ (hstr.localInverse u (deriv u (ψ.symm t)) (ψ.symm t) hne) (u (ψ.symm t)) :=
      hu_at.to_localInverse (hf' := (hstr.hasStrictFDerivAt_equiv hne).hasFDerivAt) (by simp)
    have hut : u (ψ.symm t) = t := ψ.right_inv ht
    rw [hut] at hinv_cd
    refine (hinv_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hev1 : ∀ᶠ z in 𝓝 t, ψ.symm z ∈ ψ.source ∧ u (ψ.symm z) = z := by
      filter_upwards [ψ.open_target.mem_nhds ht] with z hz
      exact ⟨ψ.map_target hz, ψ.right_inv hz⟩
    have hev2 : ∀ᶠ z in 𝓝 t, hstr.localInverse u (deriv u (ψ.symm t)) (ψ.symm t) hne (u (ψ.symm z)) = ψ.symm z :=
      (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds ht)).eventually
        (hstr.eventually_left_inverse hne)
    filter_upwards [hev1, hev2] with z hz1 hz2
    rw [hz1.2] at hz2; exact hz2.symm
  refine ⟨ψ, hx₀_src, hψ_x₀, hψ_sm, hψs_sm, fun t ht => ?_⟩
  have hx : ψ.symm t ∈ ψ.source := ψ.map_target ht
  have hxO : ψ.symm t ∈ O := hx.2.1.2
  have hq_nn : 0 ≤ q (ψ.symm t - x₀) := le_of_lt hxO.2
  have hut : (ψ.symm t - x₀) * Real.sqrt (q (ψ.symm t - x₀)) = t := ψ.right_inv ht
  have hsq : t ^ 2 = sgn * (g (ψ.symm t) - g x₀) := calc
    t ^ 2 = ((ψ.symm t - x₀) * Real.sqrt (q (ψ.symm t - x₀))) ^ 2 := by rw [hut]
    _ = q (ψ.symm t - x₀) * (ψ.symm t - x₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_nn, mul_comm]
    _ = sgn * (g (ψ.symm t) - g x₀) := by rw [← hq_id (ψ.symm t - x₀) hxO.1, add_sub_cancel]
  have hsgn_sq : sgn * sgn = 1 := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hval : g (ψ.symm t) = g x₀ + sgn * t ^ 2 := by
    have hmul := congrArg (fun r => sgn * r) hsq
    rw [← mul_assoc, hsgn_sq, one_mul] at hmul
    linarith
  have hgx0 : g x₀ = s₀ * δ + δ * birthDelta s₀ := by
    show x₀ + δ * birthDelta (x₀ / δ) = s₀ * δ + δ * birthDelta s₀
    rw [hx₀_div]
  rw [← hgx0]; exact hval

private lemma exists_localBirth23_5d_morseChart {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {k : ℕ} {s₀ sgn : ℝ}
    (hk : (k = 2 ∧ s₀ = 3 / 4 ∧ sgn = 1) ∨ (k = 3 ∧ s₀ = -(3 / 4) ∧ sgn = -1)) :
    ∃ φ : OpenPartialHomeomorph Euc5 Euc5,
      mkEuc5 0 0 (s₀ * δ) 0 0 ∈ φ.source ∧ φ (mkEuc5 0 0 (s₀ * δ) 0 0) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, localBirth23Fun ρ δ (φ.symm y) =
        localBirth23Fun ρ δ (mkEuc5 0 0 (s₀ * δ) 0 0) + morseQuad k 5 y := by
  have hcase : (s₀ = 3 / 4 ∧ sgn = 1) ∨ (s₀ = -(3 / 4) ∧ sgn = -1) := by
    rcases hk with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨ψ, hx₀_src, hψ_x₀, hψ_sm, hψs_sm, hψ_quad⟩ := exists_localBirth23_1d_morseChart hδ hcase
  let src : Set Euc5 := {y : Euc5 | birthRPerpSq y < ρ ^ 2 / 2 ∧ birthXShift y ∈ ψ.source}
  let tgt : Set Euc5 := {z : Euc5 | birthRPerpSq z < ρ ^ 2 / 2 ∧ z 2 ∈ ψ.target}
  have hc_cont : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
  have hrp_cont : Continuous birthRPerpSq :=
    ((((hc_cont 0).pow 2).add ((hc_cont 1).pow 2)).add ((hc_cont 3).pow 2)).add ((hc_cont 4).pow 2)
  have hxs_cont : Continuous birthXShift :=
    ((hc_cont 2).add (((hc_cont 0).pow 2).add ((hc_cont 1).pow 2))).sub
      (((hc_cont 3).pow 2).add ((hc_cont 4).pow 2))
  have hsrc_open : IsOpen src :=
    (isOpen_lt hrp_cont continuous_const).inter (ψ.open_source.preimage hxs_cont)
  have htgt_open : IsOpen tgt :=
    (isOpen_lt hrp_cont continuous_const).inter (ψ.open_target.preimage (hc_cont 2))
  let fwd : Euc5 → Euc5 := fun y => mkEuc5 (y 0) (y 1) (ψ (birthXShift y)) (y 3) (y 4)
  let bwd : Euc5 → Euc5 := fun z =>
    mkEuc5 (z 0) (z 1) (ψ.symm (z 2) - (z 0 ^ 2 + z 1 ^ 2) + (z 3 ^ 2 + z 4 ^ 2)) (z 3) (z 4)
  have hfwd_rp : ∀ y, birthRPerpSq (fwd y) = birthRPerpSq y := fun y => by simp [fwd, birthRPerpSq]
  have hbwd_rp : ∀ z, birthRPerpSq (bwd z) = birthRPerpSq z := fun z => by simp [bwd, birthRPerpSq]
  have hbwd_xs : ∀ z, birthXShift (bwd z) = ψ.symm (z 2) := fun z => by
    simp [bwd, birthXShift]; ring
  have hc_cd : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hxs_cd : ContDiff ℝ ∞ birthXShift :=
    ((hc_cd 2).add (((hc_cd 0).pow 2).add ((hc_cd 1).pow 2))).sub (((hc_cd 3).pow 2).add ((hc_cd 4).pow 2))
  have hfwd_cd : ContDiffOn ℝ ∞ fwd src :=
    contDiffOn_mkEuc5 (hc_cd 0).contDiffOn (hc_cd 1).contDiffOn
      (hψ_sm.comp hxs_cd.contDiffOn fun _ hy => hy.2) (hc_cd 3).contDiffOn (hc_cd 4).contDiffOn
  have hbwd_cd : ContDiffOn ℝ ∞ bwd tgt :=
    contDiffOn_mkEuc5 (hc_cd 0).contDiffOn (hc_cd 1).contDiffOn
      (((hψs_sm.comp (hc_cd 2).contDiffOn fun _ hz => (by exact hz.2)).sub
        (((hc_cd 0).pow 2).add ((hc_cd 1).pow 2)).contDiffOn).add
        (((hc_cd 3).pow 2).add ((hc_cd 4).pow 2)).contDiffOn)
      (hc_cd 3).contDiffOn (hc_cd 4).contDiffOn
  let φ : OpenPartialHomeomorph Euc5 Euc5 :=
    { toFun := fwd
      invFun := bwd
      source := src
      target := tgt
      map_source' := fun y hy => ⟨by rw [hfwd_rp]; exact hy.1, ψ.map_source hy.2⟩
      map_target' := fun z hz => ⟨by rw [hbwd_rp]; exact hz.1, by rw [hbwd_xs]; exact ψ.map_target hz.2⟩
      left_inv' := fun y hy => by
        apply euc5_ext <;> simp [fwd, bwd]
        rw [ψ.left_inv hy.2]; unfold birthXShift; ring
      right_inv' := fun z hz => by
        apply euc5_ext
        · simp [fwd, bwd]
        · simp [fwd, bwd]
        · change ψ (birthXShift (bwd z)) = z 2
          rw [hbwd_xs, ψ.right_inv hz.2]
        · simp [fwd, bwd]
        · simp [fwd, bwd]
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := hfwd_cd.continuousOn
      continuousOn_invFun := hbwd_cd.continuousOn }
  have hp_val : localBirth23Fun ρ δ (mkEuc5 0 0 (s₀ * δ) 0 0) = s₀ * δ + δ * birthDelta s₀ := by
    unfold localBirth23Fun
    have hrp0 : birthRPerpSq (mkEuc5 0 0 (s₀ * δ) 0 0) = 0 := by simp [birthRPerpSq]
    have hxs : birthXShift (mkEuc5 0 0 (s₀ * δ) 0 0) / δ = s₀ := by
      simp [birthXShift]; field_simp [hδ.ne']
    rw [hrp0, birthRadBump_one_of_le hρ (by positivity), one_mul, hxs]; simp
  refine ⟨φ, ⟨by simp [birthRPerpSq]; positivity, by simpa [birthXShift] using hx₀_src⟩,
    by apply euc5_ext <;> simp [φ, fwd, birthXShift, hψ_x₀],
    hfwd_cd.contMDiffOn, hbwd_cd.contMDiffOn, fun y hy => ?_⟩
  have hrb : birthRadBump ρ (birthRPerpSq (φ.symm y)) = 1 :=
    birthRadBump_one_of_le hρ (le_of_lt (by simpa [φ, hbwd_rp] using hy.1))
  change localBirth23Fun ρ δ (bwd y) = _
  rw [hp_val]
  unfold localBirth23Fun
  rw [show birthRadBump ρ (birthRPerpSq (bwd y)) = 1 from hrb, one_mul, hbwd_xs]
  have hq := hψ_quad (y 2) hy.2
  have hmk : bwd y 2 = ψ.symm (y 2) - (y 0 ^ 2 + y 1 ^ 2) + (y 3 ^ 2 + y 4 ^ 2) := rfl
  rw [hmk]
  have hmorse : morseQuad k 5 y = -(y 0 ^ 2) - y 1 ^ 2 + sgn * y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := by
    unfold morseQuad
    rcases hk with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
      simp [Finset.sum_filter, Fin.sum_univ_five] <;> ring
  rw [hmorse]; linarith

/-- Exact local Morse chart around `localBirth23_p2 δ` (index `2`) and `localBirth23_p3 δ` (index `3`)! -/
theorem localBirth23Fun_morse_indices {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (∃ (φ₂ : OpenPartialHomeomorph Euc5 Euc5),
      localBirth23_p2 δ ∈ φ₂.source ∧ φ₂ (localBirth23_p2 δ) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂ φ₂.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂.symm φ₂.target ∧
      ∀ y ∈ φ₂.target, localBirth23Fun ρ δ (φ₂.symm y) =
        localBirth23Fun ρ δ (localBirth23_p2 δ) + morseQuad 2 5 y) ∧
    (∃ (φ₃ : OpenPartialHomeomorph Euc5 Euc5),
      localBirth23_p3 δ ∈ φ₃.source ∧ φ₃ (localBirth23_p3 δ) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃ φ₃.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃.symm φ₃.target ∧
      ∀ y ∈ φ₃.target, localBirth23Fun ρ δ (φ₃.symm y) =
        localBirth23Fun ρ δ (localBirth23_p3 δ) + morseQuad 3 5 y) := by
  refine ⟨?_, ?_⟩
  · have hp2 : localBirth23_p2 δ = mkEuc5 0 0 (3 / 4 * δ) 0 0 := by
      apply euc5_ext <;> simp [localBirth23_p2]; ring
    rw [hp2]; exact exists_localBirth23_5d_morseChart hρ hδ (Or.inl ⟨rfl, rfl, rfl⟩)
  · have hp3 : localBirth23_p3 δ = mkEuc5 0 0 (-(3 / 4) * δ) 0 0 := by
      apply euc5_ext <;> simp [localBirth23_p3]; ring
    rw [hp3]; exact exists_localBirth23_5d_morseChart hρ hδ (Or.inr ⟨rfl, rfl, rfl⟩)

end Part1LocalBirth23

end Poincare4DModern.Outer
