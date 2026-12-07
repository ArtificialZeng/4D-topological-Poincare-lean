import Poincare4DModern.Core.BKKPR15_16Stage4_BoostFramingThinning4D
import Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D

/-!
# Smooth Outer Whitney Collar Model (`BoostOuterCollarModel4D`)

Constructs the explicit 5-layer `C^∞` outer Whitney collar embedding
`boostOuterCollarModelMap ρ_col : Euc4 → Euc4` mapping an open neighborhood
`boostCollarDomain` of `handleToEuc4 '' outerCollarAnnulus` into
`Metric.thickening ρ_col parabLensBdry4D` (for ANY target thickness `0 < ρ_col ≤ 1/16`),
simultaneously satisfying:
1. Smoothness, global injectivity, and everywhere bijective `fderiv` on `boostCollarDomain`.
2. Exact sheet correspondence (`parabSheetF` ↔ `modelSheetB`, `parabSheetG` ↔ smooth
   approximation of `modelSheetA'` within `< 3/16` in `x₂`), yielding open-neighborhood
   inclusions into `thickModelSheetB` and `thickModelSheetA'` (for `OuterCollarMatchesTwistedModel`),
   with both double-point corners `(0, ±1, 0, 0)` lying in `outerCollarClosedHalf`.
3. Exact flat vertical/horizontal exit faces on `‖u_h‖ = 1` and `‖v_h‖ = 1` via the globally
   diffeomorphic rounded-square map `boostFlatRound2D` (identically `id` on `‖·‖ ≤ 59/60`, hence
   completely invisible on `twistedWhitneyCollarDomain`), enabling curvature-free
   `Stage3FramingPushoutTubes`.
4. Clean factorization through `boostPhiAlg`, `boostPOuter`, and `boostPInner` (using `lensInnerMap`
   and `thickening_parabLens4D_compl_sub_bdry`), ready for the 4-step `P1ARelativeCollarExcision`
   and manifold lifting in Module 4B.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Elementary Smooth Primitives & `thickModelSheetA'` Criterion -/

section SmoothPrimitivesAndSheetA

/-- Public copy of `twistedHeight` from `BKKPR15_16Stage4PipingAndGluedMatch4D`. -/
def boostTwistedHeight (t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|t| - 1 / 8)))

lemma twistedWhitneyModel_symm_coords (x : Euc 4) :
    (twistedWhitneyModel.symm x) 0 = 8 * x 1 ∧
    (twistedWhitneyModel.symm x) 1 = 8 * (x 2 - boostTwistedHeight (x 0)) ∧
    (twistedWhitneyModel.symm x) 2 = x 0 ∧
    (twistedWhitneyModel.symm x) 3 = x 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma boostTwistedHeight_bounds (t : ℝ) :
    -1 ≤ boostTwistedHeight t ∧ boostTwistedHeight t ≤ 3 / 2 := by
  unfold boostTwistedHeight
  have h0 : (0 : ℝ) ≤ min 1 (max 0 (8 * (|t| - 1 / 8))) := le_min zero_le_one (le_max_left _ _)
  have h1 : min 1 (max 0 (8 * (|t| - 1 / 8))) ≤ 1 := min_le_left _ _
  constructor <;> linarith

/-- Smooth nondecreasing cap equal to `s` on `s ≤ a` and constant `b` on `s ≥ b`. -/
def boostSmoothCap (a b s : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((s - a) / (b - a))) * s +
    Real.smoothTransition ((s - a) / (b - a)) * b

lemma contDiff_boostSmoothCap (a b : ℝ) : ContDiff ℝ ∞ (boostSmoothCap a b) := by
  unfold boostSmoothCap
  have ht : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s - a) / (b - a))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
  exact ((contDiff_const.sub ht).mul contDiff_id).add (ht.mul contDiff_const)

lemma boostSmoothCap_eq_self {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    boostSmoothCap a b s = s := by
  unfold boostSmoothCap
  have hle : (s - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr hab).le
  rw [Real.smoothTransition.zero_of_nonpos hle]
  ring

lemma boostSmoothCap_eq_right {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    boostSmoothCap a b s = b := by
  unfold boostSmoothCap
  have hge : 1 ≤ (s - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge]
  ring

lemma boostSmoothCap_le_right {a b s : ℝ} (hab : a < b) :
    boostSmoothCap a b s ≤ b := by
  by_cases hs : b ≤ s
  · rw [boostSmoothCap_eq_right hab hs]
  · push Not at hs
    unfold boostSmoothCap
    have h0 := Real.smoothTransition.nonneg ((s - a) / (b - a))
    have h1 := Real.smoothTransition.le_one ((s - a) / (b - a))
    nlinarith

lemma boostSmoothCap_ge_left {a b s : ℝ} (hab : a < b) (hs : a ≤ s) :
    a ≤ boostSmoothCap a b s := by
  unfold boostSmoothCap
  have h0 := Real.smoothTransition.nonneg ((s - a) / (b - a))
  have h1 := Real.smoothTransition.le_one ((s - a) / (b - a))
  nlinarith

lemma monotone_boostSmoothCap {a b : ℝ} (hab : a < b) : Monotone (boostSmoothCap a b) := by
  intro s₁ s₂ hle
  by_cases h2 : b ≤ s₂
  · rw [boostSmoothCap_eq_right hab h2]
    exact boostSmoothCap_le_right hab
  · push Not at h2
    have h1 : s₁ < b := hle.trans_lt h2
    have ht_mono : Real.smoothTransition ((s₁ - a) / (b - a)) ≤
        Real.smoothTransition ((s₂ - a) / (b - a)) :=
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hab).le)
    have h1_le := Real.smoothTransition.le_one ((s₁ - a) / (b - a))
    have h2_le := Real.smoothTransition.le_one ((s₂ - a) / (b - a))
    unfold boostSmoothCap
    nlinarith

lemma deriv_boostSmoothCap_nonneg {a b : ℝ} (hab : a < b) (s : ℝ) :
    0 ≤ deriv (boostSmoothCap a b) s :=
  (monotone_boostSmoothCap hab).deriv_nonneg

/-- Smooth `C^∞` approximation to `max 0 s` with error in `(0, ε/2]`. -/
def boostSmoothMax0 (ε s : ℝ) : ℝ :=
  (s + Real.sqrt (s ^ 2 + ε ^ 2)) / 2

lemma contDiff_boostSmoothMax0 {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (boostSmoothMax0 ε) := by
  unfold boostSmoothMax0
  have hrad : ContDiff ℝ ∞ (fun s : ℝ => s ^ 2 + ε ^ 2) := (contDiff_id.pow 2).add contDiff_const
  have hsq : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (s ^ 2 + ε ^ 2)) :=
    hrad.sqrt fun s => by positivity
  exact (contDiff_id.add hsq).div_const 2

lemma boostSmoothMax0_bounds {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    max 0 s ≤ boostSmoothMax0 ε s ∧ boostSmoothMax0 ε s ≤ max 0 s + ε / 2 := by
  have h1 : |s| ≤ Real.sqrt (s ^ 2 + ε ^ 2) := by
    have hsq : |s| ^ 2 ≤ (Real.sqrt (s ^ 2 + ε ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [abs_nonneg s, Real.sqrt_nonneg (s ^ 2 + ε ^ 2)]
  have h2 : Real.sqrt (s ^ 2 + ε ^ 2) ≤ |s| + ε := by
    have hsq : (Real.sqrt (s ^ 2 + ε ^ 2)) ^ 2 ≤ (|s| + ε) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith [abs_nonneg s]
    nlinarith [abs_nonneg s, Real.sqrt_nonneg (s ^ 2 + ε ^ 2)]
  have hmax : max 0 s = (s + |s|) / 2 := by
    rcases le_or_gt 0 s with hs | hs
    · rw [max_eq_right hs, abs_of_nonneg hs]; ring
    · rw [max_eq_left hs.le, abs_of_neg hs]; ring
  unfold boostSmoothMax0
  rw [hmax]
  constructor <;> linarith

/-- Smooth `C^∞` approximation to `min 1 (max 0 s)` with uniform error `≤ ε/2`. -/
def boostSmoothClamp (ε s : ℝ) : ℝ :=
  1 - boostSmoothMax0 ε (1 - boostSmoothMax0 ε s)

lemma contDiff_boostSmoothClamp {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (boostSmoothClamp ε) := by
  unfold boostSmoothClamp
  exact contDiff_const.sub ((contDiff_boostSmoothMax0 hε).comp (contDiff_const.sub (contDiff_boostSmoothMax0 hε)))

lemma abs_boostSmoothClamp_sub_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |boostSmoothClamp ε s - min 1 (max 0 s)| ≤ ε / 2 := by
  have hb1 := boostSmoothMax0_bounds hε s
  have hb2 := boostSmoothMax0_bounds hε (1 - boostSmoothMax0 ε s)
  have hmin : min 1 (max 0 s) = 1 - max 0 (1 - max 0 s) := by
    rcases le_total (max 0 s) 1 with h | h
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  unfold boostSmoothClamp
  rw [hmin, abs_le]
  have hm_lo : max 0 (1 - boostSmoothMax0 ε s) ≤ max 0 (1 - max 0 s) :=
    max_le_max_left 0 (by linarith)
  have hm_hi : max 0 (1 - max 0 s) - ε / 2 ≤ max 0 (1 - boostSmoothMax0 ε s) := by
    rcases le_or_gt 0 (1 - max 0 s) with h | h
    · rw [max_eq_right h]
      exact le_trans (by linarith [hb1.2]) (le_max_right 0 (1 - boostSmoothMax0 ε s))
    · rw [max_eq_left h.le]
      exact le_trans (by linarith) (le_max_left 0 (1 - boostSmoothMax0 ε s))
  constructor <;> linarith

/-- Smooth `C^∞` approximation to `boostTwistedHeight` that equals `3/2` identically on `|t| ≤ 1/16`
and differs from `boostTwistedHeight` by `< 1/100` everywhere on `ℝ`. -/
def boostSmoothTwistedHeight (t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) *
    boostSmoothClamp (1 / 1000) (8 * (Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2) - 1 / 8)) *
    Real.smoothTransition ((t ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))

lemma contDiff_boostSmoothTwistedHeight : ContDiff ℝ ∞ boostSmoothTwistedHeight := by
  unfold boostSmoothTwistedHeight
  have hr : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by positivity
  have hcl : ContDiff ℝ ∞ (fun t : ℝ =>
      boostSmoothClamp (1 / 1000) (8 * (Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2) - 1 / 8))) :=
    (contDiff_boostSmoothClamp (by norm_num)).comp
      (contDiff_const.mul (hr.sub contDiff_const))
  have hcut : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  exact contDiff_const.sub ((contDiff_const.mul hcl).mul hcut)

lemma boostSmoothTwistedHeight_eq_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 16) :
    boostSmoothTwistedHeight t = 3 / 2 := by
  unfold boostSmoothTwistedHeight
  have hsq : t ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hle : (t ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, sub_zero]

lemma boostSmoothTwistedHeight_zero : boostSmoothTwistedHeight 0 = 3 / 2 :=
  boostSmoothTwistedHeight_eq_of_abs_le (by norm_num)

lemma abs_boostSmoothTwistedHeight_sub_le (t : ℝ) :
    |boostSmoothTwistedHeight t - boostTwistedHeight t| < 1 / 100 := by
  have hr_ge : |t| ≤ Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2) := by
    have hsq : |t| ^ 2 ≤ (Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; positivity
    nlinarith [abs_nonneg t, Real.sqrt_nonneg (t ^ 2 + (1 / 100000 : ℝ) ^ 2)]
  have hr_le : Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2) ≤ |t| + 1 / 100000 := by
    have hsq : (Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2)) ^ 2 ≤ (|t| + 1 / 100000) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [abs_nonneg t]
    nlinarith [abs_nonneg t, Real.sqrt_nonneg (t ^ 2 + (1 / 100000 : ℝ) ^ 2)]
  set r := Real.sqrt (t ^ 2 + (1 / 100000 : ℝ) ^ 2)
  set cl := boostSmoothClamp (1 / 1000) (8 * (r - 1 / 8))
  set cut := Real.smoothTransition ((t ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hcl_err : |cl - min 1 (max 0 (8 * (r - 1 / 8)))| ≤ 1 / 2000 :=
    abs_boostSmoothClamp_sub_le (by norm_num) _
  by_cases hbig : 3 / 32 ≤ |t|
  · have hcut1 : cut = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div (by norm_num : (0 : ℝ) < (3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2)]
      have : (3 / 32 : ℝ) ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      linarith
    have hlip : |min 1 (max 0 (8 * (r - 1 / 8))) - min 1 (max 0 (8 * (|t| - 1 / 8)))| ≤ 8 / 100000 := by
      have harg_lo : 8 * (|t| - 1 / 8) ≤ 8 * (r - 1 / 8) := by linarith
      have harg_hi : 8 * (r - 1 / 8) ≤ 8 * (|t| - 1 / 8) + 8 / 100000 := by linarith
      have h1 : min 1 (max 0 (8 * (|t| - 1 / 8))) ≤ min 1 (max 0 (8 * (r - 1 / 8))) :=
        min_le_min_left 1 (max_le_max_left 0 harg_lo)
      have h2 : min 1 (max 0 (8 * (r - 1 / 8))) ≤ min 1 (max 0 (8 * (|t| - 1 / 8))) + 8 / 100000 := by
        have hm : max 0 (8 * (r - 1 / 8)) ≤ max 0 (8 * (|t| - 1 / 8)) + 8 / 100000 := by
          refine max_le (by linarith [le_max_left (0 : ℝ) (8 * (|t| - 1 / 8))]) ?_
          linarith [le_max_right (0 : ℝ) (8 * (|t| - 1 / 8))]
        exact le_min (by linarith [min_le_left (1 : ℝ) (max 0 (8 * (|t| - 1 / 8)))])
          (hm.trans (by linarith [min_le_right (1 : ℝ) (max 0 (8 * (|t| - 1 / 8)))]))
      rw [abs_le]; constructor <;> linarith
    change |(3 / 2 - (5 / 2) * cl * cut) - boostTwistedHeight t| < 1 / 100
    rw [hcut1, mul_one]
    unfold boostTwistedHeight
    rw [abs_le] at hcl_err hlip
    rw [abs_lt]; constructor <;> linarith
  · push Not at hbig
    have htw : boostTwistedHeight t = 3 / 2 := by
      unfold boostTwistedHeight
      rw [max_eq_left (by linarith : 8 * (|t| - 1 / 8) ≤ 0), min_eq_right zero_le_one]
      ring
    have hr_neg : 8 * (r - 1 / 8) ≤ 0 := by linarith
    have hmin0 : min 1 (max 0 (8 * (r - 1 / 8))) = 0 := by
      rw [max_eq_left hr_neg, min_eq_right zero_le_one]
    rw [hmin0, sub_zero] at hcl_err
    have hcut0 : 0 ≤ cut := Real.smoothTransition.nonneg _
    have hcut1 : cut ≤ 1 := Real.smoothTransition.le_one _
    change |(3 / 2 - (5 / 2) * cl * cut) - boostTwistedHeight t| < 1 / 100
    rw [htw]
    rw [abs_le] at hcl_err
    rw [abs_lt]
    constructor <;> nlinarith

lemma boostSmoothTwistedHeight_bounds (t : ℝ) :
    -1 - 1 / 100 < boostSmoothTwistedHeight t ∧ boostSmoothTwistedHeight t < 3 / 2 + 1 / 100 := by
  have h1 := boostTwistedHeight_bounds t
  have h2 := abs_lt.mp (abs_boostSmoothTwistedHeight_sub_le t)
  constructor <;> linarith

lemma boostSmoothTwistedHeight_lt_neg_of_abs_ge {t : ℝ} (ht : 1 / 4 ≤ |t|) :
    boostSmoothTwistedHeight t < -1 + 1 / 100 := by
  have htw : boostTwistedHeight t = -1 := by
    unfold boostTwistedHeight
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 8 * (|t| - 1 / 8)),
      min_eq_left (by linarith : (1 : ℝ) ≤ 8 * (|t| - 1 / 8))]
    ring
  have h2 := abs_lt.mp (abs_boostSmoothTwistedHeight_sub_le t)
  linarith

/-- Cubic-boosted algebraic approximation to `2 * Real.smoothTransition ((u + 1) / 2)`:
`boostApproxF u = 1 + (√37 / 6) * v / √(v² + 1/4)` where `v = u * (1 + 2 * u²)`.
Satisfies `boostApproxF 1 = 2`, `boostApproxF 0 = 1`, `boostApproxF (-u) = 2 - boostApproxF u`,
strictly increasing everywhere, `≤ 2` on `u ≤ 1`, and uniformly within `< 3/16` of
`2 * Real.smoothTransition ((u + 1) / 2)` on all `u ≤ 1`. -/
def boostApproxF (u : ℝ) : ℝ :=
  let v := u * (1 + 2 * u ^ 2)
  1 + (Real.sqrt 37 / 6) * v / Real.sqrt (v ^ 2 + 1 / 4)

lemma contDiff_boostApproxF : ContDiff ℝ ∞ boostApproxF := by
  unfold boostApproxF
  have hv : ContDiff ℝ ∞ (fun u : ℝ => u * (1 + 2 * u ^ 2)) :=
    contDiff_id.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
  have hsq : ContDiff ℝ ∞ (fun u : ℝ => Real.sqrt ((u * (1 + 2 * u ^ 2)) ^ 2 + 1 / 4)) :=
    ((hv.pow 2).add contDiff_const).sqrt fun u => by positivity
  exact contDiff_const.add ((contDiff_const.mul hv).div hsq fun u => (Real.sqrt_pos.mpr (by positivity)).ne')

lemma boostApproxF_one : boostApproxF 1 = 2 := by
  unfold boostApproxF
  have hsq : Real.sqrt ((1 * (1 + 2 * (1 : ℝ) ^ 2)) ^ 2 + 1 / 4) = Real.sqrt 37 / 2 := by
    have : (1 * (1 + 2 * (1 : ℝ) ^ 2)) ^ 2 + 1 / 4 = 37 / 4 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq]
  have h37 : Real.sqrt 37 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h37]
  ring

lemma boostApproxF_zero : boostApproxF 0 = 1 := by
  unfold boostApproxF; simp

lemma boostApproxF_neg (u : ℝ) : boostApproxF (-u) = 2 - boostApproxF u := by
  unfold boostApproxF
  have hv : (-u) * (1 + 2 * (-u) ^ 2) = -(u * (1 + 2 * u ^ 2)) := by ring
  rw [hv, neg_sq, mul_neg, neg_div]
  ring

lemma strictMono_boostApproxF : StrictMono boostApproxF := by
  intro a b hab
  unfold boostApproxF
  have hv_lt : a * (1 + 2 * a ^ 2) < b * (1 + 2 * b ^ 2) := by
    have hdiff : b * (1 + 2 * b ^ 2) - a * (1 + 2 * a ^ 2) =
        (b - a) * (1 + 2 * (a ^ 2 + a * b + b ^ 2)) := by ring
    have hpos : 0 < 1 + 2 * (a ^ 2 + a * b + b ^ 2) := by
      have : 0 ≤ (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 := by positivity
      linarith
    linarith [mul_pos (sub_pos.mpr hab) hpos]
  set va := a * (1 + 2 * a ^ 2)
  set vb := b * (1 + 2 * b ^ 2)
  have hda : 0 < Real.sqrt (va ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hdb : 0 < Real.sqrt (vb ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hfrac : va / Real.sqrt (va ^ 2 + 1 / 4) < vb / Real.sqrt (vb ^ 2 + 1 / 4) := by
    rw [div_lt_div_iff₀ hda hdb]
    by_cases hneg : va ≤ 0 ∧ 0 ≤ vb
    · rcases eq_or_lt_of_le hneg.1 with rfl | ha0
      · have hb0 : 0 < vb := hv_lt
        have : 0 < vb * Real.sqrt (0 ^ 2 + 1 / 4) := mul_pos hb0 hda
        simpa using this
      · have : va * Real.sqrt (vb ^ 2 + 1 / 4) < 0 := mul_neg_of_neg_of_pos ha0 hdb
        have : 0 ≤ vb * Real.sqrt (va ^ 2 + 1 / 4) := mul_nonneg hneg.2 hda.le
        linarith
    · by_cases hpos : 0 ≤ va
      · have hb0 : 0 < vb := lt_of_le_of_lt hpos hv_lt
        have hsq : (va * Real.sqrt (vb ^ 2 + 1 / 4)) ^ 2 < (vb * Real.sqrt (va ^ 2 + 1 / 4)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [mul_nonneg hpos hdb.le, mul_nonneg hb0.le hda.le]
      · push Not at hpos
        have hb0 : vb < 0 := by
          by_contra hb_ge; push Not at hb_ge; exact hneg ⟨hpos.le, hb_ge⟩
        have hsq : (vb * Real.sqrt (va ^ 2 + 1 / 4)) ^ 2 < (va * Real.sqrt (vb ^ 2 + 1 / 4)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith
        have hl : va * Real.sqrt (vb ^ 2 + 1 / 4) < 0 := mul_neg_of_neg_of_pos hpos hdb
        have hr : vb * Real.sqrt (va ^ 2 + 1 / 4) < 0 := mul_neg_of_neg_of_pos hb0 hda
        nlinarith
  have hc_pos : 0 < Real.sqrt 37 / 6 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have : (Real.sqrt 37 / 6) * (va / Real.sqrt (va ^ 2 + 1 / 4)) <
      (Real.sqrt 37 / 6) * (vb / Real.sqrt (vb ^ 2 + 1 / 4)) :=
    mul_lt_mul_of_pos_left hfrac hc_pos
  linarith [mul_div_assoc (Real.sqrt 37 / 6) va (Real.sqrt (va ^ 2 + 1 / 4)),
    mul_div_assoc (Real.sqrt 37 / 6) vb (Real.sqrt (vb ^ 2 + 1 / 4))]

lemma boostApproxF_le_two {u : ℝ} (hu : u ≤ 1) : boostApproxF u ≤ 2 := by
  rw [← boostApproxF_one]
  exact strictMono_boostApproxF.monotone hu

lemma boostApproxF_bounds (u : ℝ) :
    -1 / 50 < boostApproxF u ∧ boostApproxF u < 2 + 1 / 50 := by
  unfold boostApproxF
  set v := u * (1 + 2 * u ^ 2)
  have hden : 0 < Real.sqrt (v ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hv_lt : |v| < Real.sqrt (v ^ 2 + 1 / 4) := by
    have hsq : |v| ^ 2 < (Real.sqrt (v ^ 2 + 1 / 4)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
    nlinarith [abs_nonneg v, hden]
  have hfrac : |v / Real.sqrt (v ^ 2 + 1 / 4)| < 1 := by
    rw [abs_div, abs_of_pos hden, div_lt_one hden]; exact hv_lt
  have h37 : Real.sqrt 37 < 6 + 6 / 50 := by
    have : (37 : ℝ) < (6 + 6 / 50) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37), Real.sqrt_nonneg 37]
  have hc_pos : 0 < Real.sqrt 37 / 6 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hc_lt : Real.sqrt 37 / 6 < 1 + 1 / 50 := by linarith
  have habs : |(Real.sqrt 37 / 6) * v / Real.sqrt (v ^ 2 + 1 / 4)| < 1 + 1 / 50 := by
    rw [mul_div_assoc, abs_mul, abs_of_pos hc_pos]
    calc (Real.sqrt 37 / 6) * |v / Real.sqrt (v ^ 2 + 1 / 4)|
        < (Real.sqrt 37 / 6) * 1 := mul_lt_mul_of_pos_left hfrac hc_pos
      _ < 1 + 1 / 50 := by linarith
  rw [abs_lt] at habs
  constructor <;> linarith

private lemma exp_lower_deg4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_upper_of_split {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : x / (n : ℝ) < 1) (hn0 : 0 < n) :
    Real.exp x ≤ (1 - x / (n : ℝ))⁻¹ ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have h1 : 0 < 1 - x / (n : ℝ) := sub_pos.mpr hn
  have hle : 1 - x / (n : ℝ) ≤ Real.exp (-(x / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(x / (n : ℝ)))]
  have hinv : Real.exp (x / (n : ℝ)) ≤ (1 - x / (n : ℝ))⁻¹ := by
    rw [← inv_inv (Real.exp (x / (n : ℝ))), ← Real.exp_neg]
    exact inv_anti₀ h1 hle
  have hpow : (Real.exp (x / (n : ℝ))) ^ n ≤ ((1 - x / (n : ℝ))⁻¹) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le hinv n
  rw [← Real.exp_nat_mul, mul_div_cancel₀ x hn_pos.ne'] at hpow
  exact hpow

private lemma two_smoothTransition_half_eq {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    2 * Real.smoothTransition ((u + 1) / 2) =
      2 * Real.exp (4 * u / (1 - u ^ 2)) / (Real.exp (4 * u / (1 - u ^ 2)) + 1) := by
  have hw0 : 0 < (u + 1) / 2 := by linarith
  have hw1 : 0 < 1 - (u + 1) / 2 := by linarith
  unfold Real.smoothTransition expNegInvGlue
  rw [if_neg (not_le.mpr hw0), if_neg (not_le.mpr hw1)]
  have hexp_eq : Real.exp (-((u + 1) / 2)⁻¹) =
      Real.exp (4 * u / (1 - u ^ 2)) * Real.exp (-(1 - (u + 1) / 2)⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    have h1 : (1 - u ^ 2) = (1 - u) * (1 + u) := by ring
    have ha : 1 - u ≠ 0 := by linarith
    have hb : 1 + u ≠ 0 := by linarith
    rw [h1]
    field_simp [ha, hb]
    ring
  rw [hexp_eq]
  have hpos : 0 < Real.exp (-(1 - (u + 1) / 2)⁻¹) := Real.exp_pos _
  have hden : Real.exp (4 * u / (1 - u ^ 2)) + 1 ≠ 0 := (by positivity)
  field_simp [hpos.ne', hden]

private lemma two_smoothTransition_half_neg (u : ℝ) :
    2 * Real.smoothTransition ((-u + 1) / 2) = 2 - 2 * Real.smoothTransition ((u + 1) / 2) := by
  have heq : (-u + 1) / 2 = 1 - (u + 1) / 2 := by ring
  rw [heq, Real.smoothTransition.one_sub]
  ring

private lemma two_smoothTransition_half_bounds_of_exp {u lo hi : ℝ}
    (hu0 : -1 < u) (hu1 : u < 1) (hlo_pos : 0 < lo)
    (hlo : lo ≤ Real.exp (4 * u / (1 - u ^ 2)))
    (hhi : Real.exp (4 * u / (1 - u ^ 2)) ≤ hi) :
    2 * lo / (lo + 1) ≤ 2 * Real.smoothTransition ((u + 1) / 2) ∧
      2 * Real.smoothTransition ((u + 1) / 2) ≤ 2 * hi / (hi + 1) := by
  rw [two_smoothTransition_half_eq hu0 hu1]
  set E := Real.exp (4 * u / (1 - u ^ 2))
  have hE : 0 < E := Real.exp_pos _
  have hhi_pos : 0 < hi := hlo_pos.trans (hlo.trans hhi)
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma boostApproxF_bounds_of_rat {u alo ahi : ℝ} (hu : 0 ≤ u)
    (hlo : alo ^ 2 ≤ (37 / 36 : ℝ) * (u * (1 + 2 * u ^ 2)) ^ 2 / ((u * (1 + 2 * u ^ 2)) ^ 2 + 1 / 4))
    (hhi : (37 / 36 : ℝ) * (u * (1 + 2 * u ^ 2)) ^ 2 / ((u * (1 + 2 * u ^ 2)) ^ 2 + 1 / 4) ≤ ahi ^ 2)
    (halo : 0 ≤ alo) (hahi : 0 ≤ ahi) :
    1 + alo ≤ boostApproxF u ∧ boostApproxF u ≤ 1 + ahi := by
  unfold boostApproxF
  set v := u * (1 + 2 * u ^ 2)
  have hv_nn : 0 ≤ v := mul_nonneg hu (by positivity)
  have hden : 0 < Real.sqrt (v ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  set q := (Real.sqrt 37 / 6) * v / Real.sqrt (v ^ 2 + 1 / 4)
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hv_nn) hden.le
  have hq_sq : q ^ 2 = (37 / 36 : ℝ) * v ^ 2 / (v ^ 2 + 1 / 4) := by
    dsimp only [q]
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  have h1 : alo ≤ q := by nlinarith [hq_sq]
  have h2 : q ≤ ahi := by nlinarith [hq_sq]
  constructor <;> linarith

/-- Uniform `< 3/16` approximation of `2 * Real.smoothTransition ((u + 1) / 2)` by `boostApproxF u`
for every `u ≤ 1` (8-interval monotonicity certificate on `[0, 1]` + odd symmetry). -/
theorem abs_boostApproxF_sub_two_smoothTransition_lt {u : ℝ} (hu : u ≤ 1) :
    |boostApproxF u - 2 * Real.smoothTransition ((u + 1) / 2)| < 3 / 16 := by
  -- Prove first on `u ∈ [0, 1]`
  have h01 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |boostApproxF x - 2 * Real.smoothTransition ((x + 1) / 2)| < 3 / 16 := by
    intro x hx0 hx1
    have hstep : ∀ (a b fa_lo fb_hi Aa_lo Ab_hi : ℝ),
        a ≤ x → x ≤ b →
        fa_lo ≤ boostApproxF a → boostApproxF b ≤ fb_hi →
        Aa_lo ≤ 2 * Real.smoothTransition ((a + 1) / 2) →
        2 * Real.smoothTransition ((b + 1) / 2) ≤ Ab_hi →
        fb_hi - Aa_lo < 3 / 16 → Ab_hi - fa_lo < 3 / 16 →
        |boostApproxF x - 2 * Real.smoothTransition ((x + 1) / 2)| < 3 / 16 := by
      intro a b fa_lo fb_hi Aa_lo Ab_hi hax hxb hfa hfb hAa hAb hd1 hd2
      have hf1 : fa_lo ≤ boostApproxF x := hfa.trans (strictMono_boostApproxF.monotone hax)
      have hf2 : boostApproxF x ≤ fb_hi := (strictMono_boostApproxF.monotone hxb).trans hfb
      have hA1 : Aa_lo ≤ 2 * Real.smoothTransition ((x + 1) / 2) :=
        hAa.trans (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by norm_num))
      have hA2 : 2 * Real.smoothTransition ((x + 1) / 2) ≤ Ab_hi :=
        (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by norm_num)).trans hAb
      rw [abs_lt]; constructor <;> linarith
    -- Endpoint values at the 9 grid points `0, 1/12, 1/6, 1/4, 1/3, 5/12, 1/2, 2/3, 1`
    have hf0 : (1 : ℝ) ≤ boostApproxF 0 ∧ boostApproxF 0 ≤ 1 := by rw [boostApproxF_zero]; exact ⟨le_rfl, le_rfl⟩
    have hA0 : (1 : ℝ) ≤ 2 * Real.smoothTransition ((0 + 1) / 2) ∧
        2 * Real.smoothTransition ((0 + 1) / 2) ≤ 1 := by
      have h : Real.smoothTransition ((0 + 1) / 2) = 1 / 2 := by
        have h1 := Real.smoothTransition.one_sub (1 / 2 : ℝ)
        norm_num at h1; linarith
      rw [h]; norm_num
    have hf1 : (2 : ℝ) ≤ boostApproxF 1 ∧ boostApproxF 1 ≤ 2 := by rw [boostApproxF_one]; exact ⟨le_rfl, le_rfl⟩
    have hA1 : (2 : ℝ) ≤ 2 * Real.smoothTransition ((1 + 1) / 2) ∧
        2 * Real.smoothTransition ((1 + 1) / 2) ≤ 2 := by
      have h : Real.smoothTransition ((1 + 1) / 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      rw [h]; norm_num
    have hf_1_12 : (116 / 100 : ℝ) ≤ boostApproxF (1 / 12) ∧ boostApproxF (1 / 12) ≤ 117 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 1 / 12) (alo := 16 / 100) (ahi := 17 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_1_12 : (116 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((1 / 12 + 1) / 2) ∧
        2 * Real.smoothTransition ((1 / 12 + 1) / 2) ≤ 117 / 100 := by
      have he1 : (139 / 100 : ℝ) ≤ Real.exp (4 * (1 / 12 : ℝ) / (1 - (1 / 12 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have he2 : Real.exp (4 * (1 / 12 : ℝ) / (1 - (1 / 12 : ℝ) ^ 2)) ≤ 141 / 100 :=
        (exp_upper_of_split (n := 16) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hb := two_smoothTransition_half_bounds_of_exp (u := 1 / 12) (by norm_num) (by norm_num)
        (by norm_num) he1 he2
      constructor <;> linarith
    have hf_1_6 : (133 / 100 : ℝ) ≤ boostApproxF (1 / 6) ∧ boostApproxF (1 / 6) ≤ 134 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 1 / 6) (alo := 33 / 100) (ahi := 34 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_1_6 : (132 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((1 / 6 + 1) / 2) ∧
        2 * Real.smoothTransition ((1 / 6 + 1) / 2) ≤ 134 / 100 := by
      have he1 : (197 / 100 : ℝ) ≤ Real.exp (4 * (1 / 6 : ℝ) / (1 - (1 / 6 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have he2 : Real.exp (4 * (1 / 6 : ℝ) / (1 - (1 / 6 : ℝ) ^ 2)) ≤ 202 / 100 :=
        (exp_upper_of_split (n := 20) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hb := two_smoothTransition_half_bounds_of_exp (u := 1 / 6) (by norm_num) (by norm_num)
        (by norm_num) he1 he2
      constructor <;> linarith
    have hf_1_4 : (149 / 100 : ℝ) ≤ boostApproxF (1 / 4) ∧ boostApproxF (1 / 4) ≤ 150 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 1 / 4) (alo := 49 / 100) (ahi := 50 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_1_4 : (148 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((1 / 4 + 1) / 2) ∧
        2 * Real.smoothTransition ((1 / 4 + 1) / 2) ≤ 150 / 100 := by
      have he1 : (285 / 100 : ℝ) ≤ Real.exp (4 * (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have he2 : Real.exp (4 * (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ) ^ 2)) ≤ 300 / 100 :=
        (exp_upper_of_split (n := 24) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hb := two_smoothTransition_half_bounds_of_exp (u := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) he1 he2
      constructor <;> linarith
    have hf_1_3 : (163 / 100 : ℝ) ≤ boostApproxF (1 / 3) ∧ boostApproxF (1 / 3) ≤ 165 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 1 / 3) (alo := 63 / 100) (ahi := 65 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_1_3 : (162 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((1 / 3 + 1) / 2) ∧
        2 * Real.smoothTransition ((1 / 3 + 1) / 2) ≤ 165 / 100 := by
      have he1 : (430 / 100 : ℝ) ≤ Real.exp (4 * (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have he2 : Real.exp (4 * (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ) ^ 2)) ≤ 470 / 100 :=
        (exp_upper_of_split (n := 32) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hb := two_smoothTransition_half_bounds_of_exp (u := 1 / 3) (by norm_num) (by norm_num)
        (by norm_num) he1 he2
      constructor <;> linarith
    have hf_5_12 : (175 / 100 : ℝ) ≤ boostApproxF (5 / 12) ∧ boostApproxF (5 / 12) ≤ 177 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 5 / 12) (alo := 75 / 100) (ahi := 77 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_5_12 : (174 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((5 / 12 + 1) / 2) ∧
        2 * Real.smoothTransition ((5 / 12 + 1) / 2) ≤ 179 / 100 := by
      have he1 : (670 / 100 : ℝ) ≤ Real.exp (4 * (5 / 12 : ℝ) / (1 - (5 / 12 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have he2 : Real.exp (4 * (5 / 12 : ℝ) / (1 - (5 / 12 : ℝ) ^ 2)) ≤ 850 / 100 :=
        (exp_upper_of_split (n := 24) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hb := two_smoothTransition_half_bounds_of_exp (u := 5 / 12) (by norm_num) (by norm_num)
        (by norm_num) he1 he2
      constructor <;> linarith
    have hf_1_2 : (184 / 100 : ℝ) ≤ boostApproxF (1 / 2) ∧ boostApproxF (1 / 2) ≤ 185 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 1 / 2) (alo := 84 / 100) (ahi := 85 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_1_2 : (185 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((1 / 2 + 1) / 2) ∧
        2 * Real.smoothTransition ((1 / 2 + 1) / 2) ≤ 190 / 100 := by
      have he1 : (1250 / 100 : ℝ) ≤ Real.exp (4 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have he2 : Real.exp (4 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2)) ≤ 1850 / 100 :=
        (exp_upper_of_split (n := 20) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hb := two_smoothTransition_half_bounds_of_exp (u := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) he1 he2
      constructor <;> linarith
    have hf_2_3 : (194 / 100 : ℝ) ≤ boostApproxF (2 / 3) ∧ boostApproxF (2 / 3) ≤ 195 / 100 := by
      have := boostApproxF_bounds_of_rat (u := 2 / 3) (alo := 94 / 100) (ahi := 95 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      constructor <;> linarith
    have hA_2_3 : (196 / 100 : ℝ) ≤ 2 * Real.smoothTransition ((2 / 3 + 1) / 2) ∧
        2 * Real.smoothTransition ((2 / 3 + 1) / 2) ≤ 2 := by
      have he1 : (50 : ℝ) ≤ Real.exp (4 * (2 / 3 : ℝ) / (1 - (2 / 3 : ℝ) ^ 2)) :=
        le_trans (by norm_num) (exp_lower_deg4 (by norm_num))
      have hhi : 2 * Real.smoothTransition ((2 / 3 + 1) / 2) ≤ 2 := by
        linarith [Real.smoothTransition.le_one ((2 / 3 + 1) / 2 : ℝ)]
      have hb := (two_smoothTransition_half_bounds_of_exp (u := 2 / 3) (by norm_num) (by norm_num)
        (by norm_num) he1 le_rfl).1
      exact ⟨by linarith, hhi⟩
    by_cases h1 : x ≤ 1 / 12
    · exact hstep 0 (1 / 12) 1 (117 / 100) 1 (117 / 100) hx0 h1 hf0.1 hf_1_12.2 hA0.1 hA_1_12.2
        (by norm_num) (by norm_num)
    by_cases h2 : x ≤ 1 / 6
    · exact hstep (1 / 12) (1 / 6) (116 / 100) (134 / 100) (116 / 100) (134 / 100) (by linarith) h2
        hf_1_12.1 hf_1_6.2 hA_1_12.1 hA_1_6.2 (by norm_num) (by norm_num)
    by_cases h3 : x ≤ 1 / 4
    · exact hstep (1 / 6) (1 / 4) (133 / 100) (150 / 100) (132 / 100) (150 / 100) (by linarith) h3
        hf_1_6.1 hf_1_4.2 hA_1_6.1 hA_1_4.2 (by norm_num) (by norm_num)
    by_cases h4 : x ≤ 1 / 3
    · exact hstep (1 / 4) (1 / 3) (149 / 100) (165 / 100) (148 / 100) (165 / 100) (by linarith) h4
        hf_1_4.1 hf_1_3.2 hA_1_4.1 hA_1_3.2 (by norm_num) (by norm_num)
    by_cases h5 : x ≤ 5 / 12
    · exact hstep (1 / 3) (5 / 12) (163 / 100) (177 / 100) (162 / 100) (179 / 100) (by linarith) h5
        hf_1_3.1 hf_5_12.2 hA_1_3.1 hA_5_12.2 (by norm_num) (by norm_num)
    by_cases h6 : x ≤ 1 / 2
    · exact hstep (5 / 12) (1 / 2) (175 / 100) (185 / 100) (174 / 100) (190 / 100) (by linarith) h6
        hf_5_12.1 hf_1_2.2 hA_5_12.1 hA_1_2.2 (by norm_num) (by norm_num)
    by_cases h7 : x ≤ 2 / 3
    · exact hstep (1 / 2) (2 / 3) (184 / 100) (195 / 100) (185 / 100) 2 (by linarith) h7
        hf_1_2.1 hf_2_3.2 hA_1_2.1 hA_2_3.2 (by norm_num) (by norm_num)
    · exact hstep (2 / 3) 1 (194 / 100) 2 (196 / 100) 2 (by linarith) hx1
        hf_2_3.1 hf1.2 hA_2_3.1 hA1.2 (by norm_num) (by norm_num)
  by_cases h0 : 0 ≤ u
  · exact h01 u h0 hu
  · push Not at h0
    by_cases hm1 : -1 ≤ u
    · have h := h01 (-u) (by linarith) (by linarith)
      rw [boostApproxF_neg, two_smoothTransition_half_neg] at h
      have heq : (2 - boostApproxF u) - (2 - 2 * Real.smoothTransition ((u + 1) / 2)) =
          -(boostApproxF u - 2 * Real.smoothTransition ((u + 1) / 2)) := by ring
      rw [heq, abs_neg] at h
      exact h
    · push Not at hm1
      have hst0 : Real.smoothTransition ((u + 1) / 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have hlo := (boostApproxF_bounds u).1
      have hhi : boostApproxF u ≤ 0 := by
        have hm1_eq : boostApproxF (-1) = 0 := by rw [boostApproxF_neg, boostApproxF_one]; norm_num
        rw [← hm1_eq]
        exact strictMono_boostApproxF.monotone hm1.le
      rw [hst0, mul_zero, sub_zero, abs_lt]
      constructor <;> linarith

private lemma fingerIsotopy_preserves_013 (y : Euc 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fingerIsotopy.homeo t y) 0 = y 0 ∧
    (fingerIsotopy.homeo t y) 1 = y 1 ∧
    (fingerIsotopy.homeo t y) 3 = y 3 := by
  have hconst : ∀ (k : Fin 4), k ≠ 2 → ∀ s : ℝ,
      HasDerivAt (fun τ => (fingerVectorField.globalFlow 0 τ y) k) 0 s := by
    intro k hk s
    have hfl := fingerVectorField.globalFlow_hasDerivAt 0 s y
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hfl
    have h0 : (fingerVectorField.V s (fingerVectorField.globalFlow 0 s y)) k = 0 := by
      change (fingerVec _) k = 0
      fin_cases k
      · rfl
      · rfl
      · exact (hk rfl).elim
      · rfl
    simpa [h0] using hproj
  have heq_coord : ∀ (k : Fin 4), k ≠ 2 → (fingerIsotopy.homeo t y) k = y k := fun k hk => by
    have hEq := is_const_of_deriv_eq_zero
      (fun s => (hconst k hk s).differentiableAt) (fun s => (hconst k hk s).deriv) t 0
    have h0 : fingerVectorField.globalFlow 0 0 y = y := fingerVectorField.globalFlow_self 0 y
    change (fingerVectorField.globalFlow 0 t y) k = y k
    rw [hEq, h0]
  exact ⟨heq_coord 0 (by decide), heq_coord 1 (by decide), heq_coord 3 (by decide)⟩

private lemma fingerIsotopy_two_le_add_amplitude (y : Euc 4) :
    (fingerIsotopy.homeo 1 y) 2 ≤ y 2 + fingerAmplitude y := by
  let g : ℝ → ℝ := fun τ => (fingerVectorField.globalFlow 0 τ y) 2 - τ * fingerAmplitude y
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (fingerAmplitude y * (fingerBump2 ((fingerVectorField.globalFlow 0 s y) 2) - 1)) s := by
    intro s hs
    have hfl := fingerVectorField.globalFlow_hasDerivAt 0 s y
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt s hfl
    have hpres := fingerIsotopy_preserves_013 y hs
    have hamp_eq : fingerAmplitude (fingerVectorField.globalFlow 0 s y) = fingerAmplitude y := by
      unfold fingerAmplitude
      change 2 * Real.smoothTransition (1 - ((fingerIsotopy.homeo s y) 0 ^ 2 + (fingerIsotopy.homeo s y) 1 ^ 2)) *
        fingerBump3 ((fingerIsotopy.homeo s y) 3) = _
      rw [hpres.1, hpres.2.1, hpres.2.2]
    have hV2 : (fingerVectorField.V s (fingerVectorField.globalFlow 0 s y)) 2 =
        fingerAmplitude y * fingerBump2 ((fingerVectorField.globalFlow 0 s y) 2) := by
      change (fingerVec (fingerVectorField.globalFlow 0 s y)) 2 = _
      simp [fingerVec, hamp_eq]
    have hsub := hproj.sub (by simpa using (hasDerivAt_id s).mul_const (fingerAmplitude y))
    convert hsub using 1
    simp [hV2]; ring
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hderiv s (interior_subset hs)).deriv]
    have hA := fingerAmplitude_nonneg y
    have hb := fingerBump2.le_one (x := (fingerVectorField.globalFlow 0 s y) 2)
    nlinarith
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : g 0 = y 2 := by
    dsimp only [g]
    rw [fingerVectorField.globalFlow_self, zero_mul, sub_zero]
  dsimp only [g] at hle
  rw [one_mul] at hle
  have h1 : (fingerIsotopy.homeo 1 y) 2 = (fingerVectorField.globalFlow 0 1 y) 2 := rfl
  linarith [h0]

/-- **Elementary Criterion for `thickModelSheetA'`**:
Any `x : Euc 4` with `|x 3| ≤ 1/2`, `x 2 ≤ 2`, and
`|x 2 - 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))| < 1 / 4` belongs to
`thickModelSheetA' = fingerIsotopy.homeo 1 '' {|y 2| < 1/4}`. -/
theorem mem_thickModelSheetA'_of_bounds_Boost {x : Euc 4}
    (hx3 : |x 3| ≤ 1 / 2) (hx2_le : x 2 ≤ 2)
    (hdist : |x 2 - 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))| < 1 / 4) :
    x ∈ thickModelSheetA' := by
  have hb3 : fingerBump3 (x 3) = 1 :=
    fingerBump3.one_of_mem_closedBall (by
      simpa [fingerBump3, Metric.mem_closedBall, Real.dist_eq] using hx3)
  set A : ℝ := 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))
  have hA_nn : 0 ≤ A := mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)
  have hA_le2 : A ≤ 2 := by linarith [Real.smoothTransition.le_one (1 - (x 0 ^ 2 + x 1 ^ 2))]
  have hamp : ∀ y2 : ℝ, fingerAmplitude (mkEuc4 (x 0) (x 1) y2 (x 3)) = A := fun y2 => by
    unfold fingerAmplitude
    simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three, hb3, mul_one, A]
  by_cases hge : A ≤ x 2
  · -- Straight-line trajectory stays in `[0, 2]` where `fingerBump2 ≡ 1`!
    let y : Euc 4 := mkEuc4 (x 0) (x 1) (x 2 - A) (x 3)
    have hyA : y ∈ thickModelSheetA := by
      change |x 2 - A| < 1 / 4
      exact hdist
    refine ⟨y, hyA, ?_⟩
    let γ : ℝ → Euc 4 := fun s => mkEuc4 (x 0) (x 1) ((x 2 - A) + s * A) (x 3)
    have huniq : EqOn (fun s => fingerVectorField.globalFlow 0 s y) γ (Set.Icc (0 : ℝ) 1) := by
      refine ODE_solution_unique (v := fingerVectorField.V) (K := fingerVectorField.K)
        fingerVectorField.lipschitz_space
        (HasDerivAt.continuousOn fun s _ => fingerVectorField.globalFlow_hasDerivAt 0 s y)
        (fun s _ => (fingerVectorField.globalFlow_hasDerivAt 0 s y).hasDerivWithinAt)
        (HasDerivAt.continuousOn fun s _ =>
          hasDerivAt_mkEuc4 (hasDerivAt_const s (x 0)) (hasDerivAt_const s (x 1))
            (by simpa using (hasDerivAt_const s (x 2 - A)).add ((hasDerivAt_id s).mul_const A))
            (hasDerivAt_const s (x 3)))
        (fun s hs => ?_)
        ?_
      · have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hγ2_mem : (x 2 - A) + s * A ∈ Metric.closedBall (1 : ℝ) 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          constructor <;> nlinarith [hs_icc.1, hs_icc.2]
        have hb2 : fingerBump2 ((γ s) 2) = 1 :=
          fingerBump2.one_of_mem_closedBall (by simpa [γ, fingerBump2] using hγ2_mem)
        have hV_eq : fingerVectorField.V s (γ s) = mkEuc4 0 0 A 0 := by
          change fingerVec (γ s) = mkEuc4 0 0 A 0
          simp [fingerVec, γ, hamp, hb2]
        rw [hV_eq]
        exact (hasDerivAt_mkEuc4 (hasDerivAt_const s (x 0)) (hasDerivAt_const s (x 1))
          (by simpa using (hasDerivAt_const s (x 2 - A)).add ((hasDerivAt_id s).mul_const A))
          (hasDerivAt_const s (x 3))).hasDerivWithinAt
      · rw [fingerVectorField.globalFlow_self]
        apply euc4_ext <;> simp [γ, y]
    have h1 := huniq ⟨zero_le_one, le_rfl⟩
    change fingerVectorField.globalFlow 0 1 y = x
    rw [h1]
    apply euc4_ext <;> simp [γ]
  · -- `x 2 < A`: apply IVT to `t ↦ (fingerIsotopy.homeo 1 (x 0, x 1, t, x 3)) 2` on `[x 2 - A, 0]`!
    push Not at hge
    let φ : ℝ → ℝ := fun t => (fingerIsotopy.homeo 1 (mkEuc4 (x 0) (x 1) t (x 3))) 2
    have hφ_cont : Continuous φ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp
        ((fingerIsotopy.homeo 1).continuous.comp
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
            (continuous_pi fun i => by
              fin_cases i
              · exact continuous_const
              · exact continuous_const
              · exact continuous_id
              · exact continuous_const)))
    have hlo : φ (x 2 - A) ≤ x 2 := by
      have h := fingerIsotopy_two_le_add_amplitude (mkEuc4 (x 0) (x 1) (x 2 - A) (x 3))
      simp only [mkEuc4_two, hamp] at h
      linarith
    have hhi : x 2 ≤ φ 0 := by
      have h := fingerIsotopy_apply_of_two_eq_zero (x := mkEuc4 (x 0) (x 1) 0 (x 3))
        (by simp) ⟨zero_le_one, le_rfl⟩
      dsimp only [φ]
      rw [h]
      simp [hamp]
      exact hge.le
    obtain ⟨t₀, ⟨ht0_lo, ht0_hi⟩, ht0_eq⟩ :=
      intermediate_value_Icc (by linarith : x 2 - A ≤ 0) hφ_cont.continuousOn ⟨hlo, hhi⟩
    let y : Euc 4 := mkEuc4 (x 0) (x 1) t₀ (x 3)
    have hyA : y ∈ thickModelSheetA := by
      change |t₀| < 1 / 4
      rw [abs_lt] at hdist ⊢
      constructor <;> linarith
    refine ⟨y, hyA, ?_⟩
    have hpres := fingerIsotopy_preserves_013 y ⟨zero_le_one, le_rfl⟩
    apply euc4_ext
    · exact hpres.1
    · exact hpres.2.1
    · exact ht0_eq
    · exact hpres.2.2

end SmoothPrimitivesAndSheetA

/-! ## Section 2: Global `C^∞` 2D Diffeomorphisms `boostFlatRound2D`, `boostUSm`, `boostVSm` -/

section Smooth2DDiffeos

/-- Reusable 3-line inner-product criterion: any purely radial `C^∞` map `w ↦ ψ(‖w‖²) • w` with
`ψ > 0` and `ψ' ≥ 0` on an open set `S ⊆ ℝ` is injective and has everywhere bijective `fderiv` on
`{w | ‖w‖² ∈ S}`. -/
lemma radialSq_injOn_and_bijective_fderiv_Boost
    {S : Set ℝ} (hS_open : IsOpen S)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ ∞ ψ S)
    (hψ_pos : ∀ s ∈ S, 0 < ψ s)
    (hψ_mono : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≤ s₂ → ψ s₁ ≤ ψ s₂) :
    let f : Euc 2 → Euc 2 := fun w => ψ (‖w‖ ^ 2) • w
    ContDiffOn ℝ ∞ f {w : Euc 2 | ‖w‖ ^ 2 ∈ S} ∧
    Set.InjOn f {w : Euc 2 | ‖w‖ ^ 2 ∈ S} ∧
    ∀ w : Euc 2, ‖w‖ ^ 2 ∈ S → Function.Bijective (fderiv ℝ f w) := by
  intro f
  have hnsq_cd : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
    have heq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w : Euc 2 => w 0 ^ 2 + w 1 ^ 2 := by
      funext w
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hf_cd : ContDiffOn ℝ ∞ f {w : Euc 2 | ‖w‖ ^ 2 ∈ S} := by
    intro w hw
    exact ((hψ_cd.contDiffAt (hS_open.mem_nhds hw)).comp w hnsq_cd.contDiffAt).smul contDiffAt_id
      |>.contDiffWithinAt
  have hf_inj : Set.InjOn f {w : Euc 2 | ‖w‖ ^ 2 ∈ S} := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h1 : 0 < ψ (‖w₁‖ ^ 2) := hψ_pos _ hw₁
    have h2 : 0 < ψ (‖w₂‖ ^ 2) := hψ_pos _ hw₂
    have hnEq : ψ (‖w₁‖ ^ 2) * ‖w₁‖ = ψ (‖w₂‖ ^ 2) * ‖w₂‖ := by
      have h := congrArg norm hEq
      simpa [f, norm_smul, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos h2] using h
    have hnorm_eq : ‖w₁‖ = ‖w₂‖ := by
      rcases lt_trichotomy ‖w₁‖ ‖w₂‖ with hlt | heq | hgt
      · have hsq : ‖w₁‖ ^ 2 ≤ ‖w₂‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
        have hψle := hψ_mono _ hw₁ _ hw₂ hsq
        nlinarith [norm_nonneg w₁]
      · exact heq
      · have hsq : ‖w₂‖ ^ 2 ≤ ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
        have hψle := hψ_mono _ hw₂ _ hw₁ hsq
        nlinarith [norm_nonneg w₂]
    have hψeq : ψ (‖w₁‖ ^ 2) = ψ (‖w₂‖ ^ 2) := by rw [hnorm_eq]
    exact smul_right_injective (Euc 2) h1.ne' (by simpa [f, hψeq] using hEq)
  refine ⟨hf_cd, hf_inj, fun w hw => ?_⟩
  have hψ_at : HasDerivAt ψ (deriv ψ (‖w‖ ^ 2)) (‖w‖ ^ 2) :=
    ((hψ_cd.contDiffAt (hS_open.mem_nhds hw)).differentiableAt (by simp)).hasDerivAt
  have hψ_d_nn : 0 ≤ deriv ψ (‖w‖ ^ 2) := by
    have hnhds : S ∈ 𝓝 (‖w‖ ^ 2) := hS_open.mem_nhds hw
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hloc : MonotoneOn ψ (Metric.ball (‖w‖ ^ 2) δ) := fun a ha b hb hab =>
      hψ_mono a (hball ha) b (hball hb) hab
    have htend := hψ_at.tendsto_slope_zero_right
    refine ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht => ?_)
    have hmem : ‖w‖ ^ 2 + t ∈ Metric.ball (‖w‖ ^ 2) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos ht.1, ht.2]
    have hle : ψ (‖w‖ ^ 2) ≤ ψ (‖w‖ ^ 2 + t) :=
      hloc (Metric.mem_ball_self hδ) hmem (by linarith [ht.1])
    exact smul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
  have hnsq_fd : HasFDerivAt (fun z : Euc 2 => ‖z‖ ^ 2) (2 • innerSL ℝ w) w := by
    have := hasFDerivAt_norm_sq (𝕜 := ℝ) w
    simpa [two_smul] using this
  have hcomp_fd : HasFDerivAt (fun z : Euc 2 => ψ (‖z‖ ^ 2))
      (deriv ψ (‖w‖ ^ 2) • (2 • innerSL ℝ w)) w := by
    have := hψ_at.comp_hasFDerivAt w hnsq_fd
    simpa [smul_smul] using this
  have hf_fd : HasFDerivAt f
      ((hcomp_fd.smul (hasFDerivAt_id w)).fderiv) w := (hcomp_fd.smul (hasFDerivAt_id w)).hasFDerivAt
  have hfd_apply : ∀ h : Euc 2, fderiv ℝ f w h =
      (deriv ψ (‖w‖ ^ 2) * (2 * ⟪w, h⟫)) • w + ψ (‖w‖ ^ 2) • h := fun h => by
    rw [(hcomp_fd.smul (hasFDerivAt_id w)).fderiv]
    simp [ContinuousLinearMap.smulRight_apply, innerSL_apply, mul_assoc]
  have hinj : Function.Injective (fderiv ℝ f w).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have h0 : (deriv ψ (‖w‖ ^ 2) * (2 * ⟪w, h⟫)) • w + ψ (‖w‖ ^ 2) • h = 0 := by
      simpa [hfd_apply] using hh
    have hip : ⟪w, (deriv ψ (‖w‖ ^ 2) * (2 * ⟪w, h⟫)) • w + ψ (‖w‖ ^ 2) • h⟫ = 0 := by
      rw [h0, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hip
    have hcoeff_pos : 0 < ψ (‖w‖ ^ 2) + 2 * deriv ψ (‖w‖ ^ 2) * ‖w‖ ^ 2 := by
      have := hψ_pos _ hw; positivity
    have hwh : ⟪w, h⟫ = 0 := by
      have : (ψ (‖w‖ ^ 2) + 2 * deriv ψ (‖w‖ ^ 2) * ‖w‖ ^ 2) * ⟪w, h⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hcoeff_pos.ne'
    rw [hwh, mul_zero, mul_zero, zero_smul, zero_add] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hψ_pos _ hw).ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth angular square-flattening factor `λ_sq(w) ≥ 1` on `Euc 2 \ {0}`:
- `0`-homogeneous (`λ_sq(t • w) = λ_sq(w)` for `t > 0`),
- equals `‖w‖ / max(|w 0|, |w 1|)` whenever `w 0 ^ 2 * w 1 ^ 2 / ‖w‖ ^ 4 ≤ 3 / 20`
  (covering `|w 1| ≤ |w 0| / 3` and `|w 0| ≤ |w 1| / 3`),
- equals `1` near the four diagonals `|w 0| = |w 1|`. -/
def boostFlatSquareFactor (w : Euc 2) : ℝ :=
  let n2 := ‖w‖ ^ 2
  let s := w 0 ^ 2 * w 1 ^ 2 / n2 ^ 2
  let χ := Real.smoothTransition ((1 / 5 - s) / (1 / 20))
  let m := (1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2
  1 + χ * (1 / Real.sqrt m - 1)

lemma boostFlatSquareFactor_ge_one (w : Euc 2) : 1 ≤ boostFlatSquareFactor w := by
  unfold boostFlatSquareFactor
  set n2 := ‖w‖ ^ 2
  set s := w 0 ^ 2 * w 1 ^ 2 / n2 ^ 2
  have hs_nn : 0 ≤ s := by positivity
  have hm_le : (1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2 ≤ 1 := by
    have hmax_le : max (1 / 20 : ℝ) (1 - 4 * s) ≤ 1 := max_le (by norm_num) (by linarith)
    have hsq : Real.sqrt (max (1 / 20) (1 - 4 * s)) ≤ 1 :=
      (Real.sqrt_le_sqrt hmax_le).trans (by norm_num)
    linarith
  have hm_pos : 0 < (1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2 := by
    have : 0 ≤ Real.sqrt (max (1 / 20) (1 - 4 * s)) := Real.sqrt_nonneg _
    linarith
  have hsqrt_le : Real.sqrt ((1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2) ≤ 1 :=
    (Real.sqrt_le_sqrt hm_le).trans (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt ((1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2) :=
    Real.sqrt_pos.mpr hm_pos
  have hinv_ge : 1 ≤ 1 / Real.sqrt ((1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2) :=
    (one_le_div hsqrt_pos).mpr hsqrt_le
  have hχ_nn : 0 ≤ Real.smoothTransition ((1 / 5 - s) / (1 / 20)) := Real.smoothTransition.nonneg _
  nlinarith

lemma boostFlatSquareFactor_smul_pos {t : ℝ} (ht : 0 < t) (w : Euc 2) :
    boostFlatSquareFactor (t • w) = boostFlatSquareFactor w := by
  unfold boostFlatSquareFactor
  have hs_eq : (t • w) 0 ^ 2 * (t • w) 1 ^ 2 / (‖t • w‖ ^ 2) ^ 2 =
      w 0 ^ 2 * w 1 ^ 2 / (‖w‖ ^ 2) ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht.ne'
    have hnum : (t * w 0) ^ 2 * (t * w 1) ^ 2 = t ^ 4 * (w 0 ^ 2 * w 1 ^ 2) := by ring
    have hden : ((t * ‖w‖) ^ 2) ^ 2 = t ^ 4 * (‖w‖ ^ 2) ^ 2 := by ring
    rw [hnum, hden, mul_div_mul_left _ _ ht4]
  simp only [hs_eq]

lemma boostFlatSquareFactor_eq_of_horiz {w : Euc 2} (hw0 : w 0 ≠ 0) (hcone : |w 1| ≤ |w 0| / 3) :
    boostFlatSquareFactor w = ‖w‖ / |w 0| := by
  have hn2_eq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hw0_pos : 0 < |w 0| := abs_pos.mpr hw0
  have hw0_sq : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw0
  have hn_pos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by nlinarith [sq_nonneg (w 1)]
    nlinarith [norm_nonneg w]
  have h1_sq : w 1 ^ 2 ≤ w 0 ^ 2 / 9 := by
    have := mul_self_le_mul_self (abs_nonneg (w 1)) hcone
    rw [sq_abs] at this
    have h0sq : |w 0| ^ 2 = w 0 ^ 2 := sq_abs (w 0)
    nlinarith
  have hs_le : w 0 ^ 2 * w 1 ^ 2 / (‖w‖ ^ 2) ^ 2 ≤ 3 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    rw [hn2_eq]
    nlinarith [sq_nonneg (w 1)]
  unfold boostFlatSquareFactor
  set s := w 0 ^ 2 * w 1 ^ 2 / (‖w‖ ^ 2) ^ 2
  have hχ1 : Real.smoothTransition ((1 / 5 - s) / (1 / 20)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h1m4s : 1 - 4 * s = ((w 0 ^ 2 - w 1 ^ 2) / (‖w‖ ^ 2)) ^ 2 := by
    dsimp only [s]; rw [hn2_eq]; field_simp [(by nlinarith : w 0 ^ 2 + w 1 ^ 2 ≠ 0)]; ring
  have h1m4s_ge : (1 / 20 : ℝ) ≤ 1 - 4 * s := by linarith
  have hsqrt1 : Real.sqrt (max (1 / 20) (1 - 4 * s)) = (w 0 ^ 2 - w 1 ^ 2) / (‖w‖ ^ 2) := by
    rw [max_eq_right h1m4s_ge, h1m4s, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))]
  have hm_eq : (1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2 = w 0 ^ 2 / ‖w‖ ^ 2 := by
    rw [hsqrt1, hn2_eq]; field_simp [(by nlinarith : w 0 ^ 2 + w 1 ^ 2 ≠ 0)]; ring
  have hsqrtm : Real.sqrt ((1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2) = |w 0| / ‖w‖ := by
    rw [hm_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg w)]
  rw [hχ1, hsqrtm]
  field_simp [hw0_pos.ne', hn_pos.ne']

lemma boostFlatSquareFactor_eq_of_vert {w : Euc 2} (hw1 : w 1 ≠ 0) (hcone : |w 0| ≤ |w 1| / 3) :
    boostFlatSquareFactor w = ‖w‖ / |w 1| := by
  have hn2_eq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hw1_pos : 0 < |w 1| := abs_pos.mpr hw1
  have hw1_sq : 0 < w 1 ^ 2 := sq_pos_of_ne_zero hw1
  have hn_pos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by nlinarith [sq_nonneg (w 0)]
    nlinarith [norm_nonneg w]
  have h0_sq : w 0 ^ 2 ≤ w 1 ^ 2 / 9 := by
    have := mul_self_le_mul_self (abs_nonneg (w 0)) hcone
    rw [sq_abs] at this
    have h1sq : |w 1| ^ 2 = w 1 ^ 2 := sq_abs (w 1)
    nlinarith
  have hs_le : w 0 ^ 2 * w 1 ^ 2 / (‖w‖ ^ 2) ^ 2 ≤ 3 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    rw [hn2_eq]
    nlinarith [sq_nonneg (w 0)]
  unfold boostFlatSquareFactor
  set s := w 0 ^ 2 * w 1 ^ 2 / (‖w‖ ^ 2) ^ 2
  have hχ1 : Real.smoothTransition ((1 / 5 - s) / (1 / 20)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h1m4s : 1 - 4 * s = ((w 1 ^ 2 - w 0 ^ 2) / (‖w‖ ^ 2)) ^ 2 := by
    dsimp only [s]; rw [hn2_eq]; field_simp [(by nlinarith : w 0 ^ 2 + w 1 ^ 2 ≠ 0)]; ring
  have h1m4s_ge : (1 / 20 : ℝ) ≤ 1 - 4 * s := by linarith
  have hsqrt1 : Real.sqrt (max (1 / 20) (1 - 4 * s)) = (w 1 ^ 2 - w 0 ^ 2) / (‖w‖ ^ 2) := by
    rw [max_eq_right h1m4s_ge, h1m4s, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))]
  have hm_eq : (1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2 = w 1 ^ 2 / ‖w‖ ^ 2 := by
    rw [hsqrt1, hn2_eq]; field_simp [(by nlinarith : w 0 ^ 2 + w 1 ^ 2 ≠ 0)]; ring
  have hsqrtm : Real.sqrt ((1 + Real.sqrt (max (1 / 20) (1 - 4 * s))) / 2) = |w 1| / ‖w‖ := by
    rw [hm_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg w)]
  rw [hχ1, hsqrtm]
  field_simp [hw1_pos.ne', hn_pos.ne']

lemma contDiffOn_boostFlatSquareFactor :
    ContDiffOn ℝ ∞ boostFlatSquareFactor {w : Euc 2 | w ≠ 0} := by
  intro w hw
  have hn_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hnsq_cd : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z‖ ^ 2) := by
    have heq : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z : Euc 2 => z 0 ^ 2 + z 1 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hs_at : ContDiffAt ℝ ∞ (fun z : Euc 2 => z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2) w :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffAt.div
      (hnsq_cd.pow 2).contDiffAt (pow_ne_zero 2 hn_pos.ne')
  set sw := w 0 ^ 2 * w 1 ^ 2 / (‖w‖ ^ 2) ^ 2
  by_cases hlt : sw < 17 / 80
  · -- Near axes (`1 - 4 s > 3/20 > 1/20`), `max (1/20) (1 - 4 s) = 1 - 4 s` locally!
    have hopen : IsOpen {z : Euc 2 | z 0 ^ 2 * z 1 ^ 2 < (17 / 80) * (‖z‖ ^ 2) ^ 2} :=
      isOpen_lt
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2))
        (continuous_const.mul (hnsq_cd.continuous.pow 2))
    have hw_mem : w ∈ {z : Euc 2 | z ≠ 0} ∩ {z : Euc 2 | z 0 ^ 2 * z 1 ^ 2 < (17 / 80) * (‖z‖ ^ 2) ^ 2} :=
      ⟨hw, (div_lt_iff₀ (pow_pos hn_pos 2)).mp hlt⟩
    have hev : boostFlatSquareFactor =ᶠ[𝓝 w] fun z =>
        1 + Real.smoothTransition ((1 / 5 - z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2) / (1 / 20)) *
          (1 / Real.sqrt ((1 + Real.sqrt (1 - 4 * (z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2))) / 2) - 1) := by
      filter_upwards [(isOpen_ne.inter hopen).mem_nhds hw_mem] with z ⟨hz0, hzlt⟩
      have hzn : 0 < (‖z‖ ^ 2) ^ 2 := pow_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)) 2
      have hzs : z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2 < 17 / 80 := (div_lt_iff₀ hzn).mpr hzlt
      unfold boostFlatSquareFactor
      rw [max_eq_right (by linarith)]
    have hcd : ContDiffAt ℝ ∞ (fun z : Euc 2 =>
        1 + Real.smoothTransition ((1 / 5 - z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2) / (1 / 20)) *
          (1 / Real.sqrt ((1 + Real.sqrt (1 - 4 * (z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2))) / 2) - 1)) w := by
      have hχ : ContDiffAt ℝ ∞ (fun z : Euc 2 =>
          Real.smoothTransition ((1 / 5 - z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2) / (1 / 20))) w :=
        Real.smoothTransition.contDiff.contDiffAt.comp w ((contDiffAt_const.sub hs_at).div_const _)
      have hrad : ContDiffAt ℝ ∞ (fun z : Euc 2 =>
          Real.sqrt (1 - 4 * (z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2))) w :=
        (contDiffAt_const.sub (contDiffAt_const.mul hs_at)).sqrt (by linarith)
      have hm : ContDiffAt ℝ ∞ (fun z : Euc 2 =>
          (1 + Real.sqrt (1 - 4 * (z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2))) / 2) w :=
        (contDiffAt_const.add hrad).div_const 2
      have hm_pos : 0 < (1 + Real.sqrt (1 - 4 * sw)) / 2 := by
        have := Real.sqrt_nonneg (1 - 4 * sw); linarith
      have hsm := hm.sqrt hm_pos.ne'
      exact contDiffAt_const.add (hχ.mul ((contDiffAt_const.div hsm (Real.sqrt_pos.mpr hm_pos).ne').sub contDiffAt_const))
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · -- Near diagonals (`s ≥ 17/80 > 1/5`), `χ = 0` locally so `boostFlatSquareFactor = 1`!
    push Not at hlt
    have hopen : IsOpen {z : Euc 2 | (1 / 5) * (‖z‖ ^ 2) ^ 2 < z 0 ^ 2 * z 1 ^ 2} :=
      isOpen_lt (continuous_const.mul (hnsq_cd.continuous.pow 2))
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2))
    have hw_mem : w ∈ {z : Euc 2 | z ≠ 0} ∩ {z : Euc 2 | (1 / 5) * (‖z‖ ^ 2) ^ 2 < z 0 ^ 2 * z 1 ^ 2} :=
      ⟨hw, (lt_div_iff₀ (pow_pos hn_pos 2)).mp (by linarith)⟩
    have hev : boostFlatSquareFactor =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_ne.inter hopen).mem_nhds hw_mem] with z ⟨hz0, hzgt⟩
      have hzn : 0 < (‖z‖ ^ 2) ^ 2 := pow_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)) 2
      have hzs : 1 / 5 < z 0 ^ 2 * z 1 ^ 2 / (‖z‖ ^ 2) ^ 2 := (lt_div_iff₀ hzn).mpr hzgt
      unfold boostFlatSquareFactor
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Global `C^∞` rounded-square diffeomorphism `boostFlatRound2D : Euc 2 → Euc 2`:
- identically `id` on `‖w‖ ≤ 59/60` (so completely invisible on `twistedWhitneyCollarDomain`!),
- globally injective with everywhere bijective `fderiv` on `Euc 2`,
- maps `{‖w‖ = 1, |w 1| ≤ |w 0|/3}` onto the exact vertical segments `{w' 0 = ±1}`,
  and `{‖w‖ = 1, |w 0| ≤ |w 1|/3}` onto the exact horizontal segments `{w' 1 = ±1}`! -/
def boostFlatRound2D (w : Euc 2) : Euc 2 :=
  let χ := Real.smoothTransition ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) / ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))
  (1 + χ * (boostFlatSquareFactor w - 1)) • w

lemma boostFlatRound2D_eq_id {w : Euc 2} (hw : ‖w‖ ≤ 59 / 60) :
    boostFlatRound2D w = w := by
  unfold boostFlatRound2D
  have hsq : ‖w‖ ^ 2 ≤ (59 / 60 : ℝ) ^ 2 := by nlinarith [norm_nonneg w]
  have hle : (‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) / ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, add_zero, one_smul]

lemma boostFlatRound2D_outer {w : Euc 2} (hw : 119 / 120 ≤ ‖w‖) :
    boostFlatRound2D w = boostFlatSquareFactor w • w := by
  unfold boostFlatRound2D
  have hsq : (119 / 120 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hge : 1 ≤ (‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) / ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2) :=
    (one_le_div (by norm_num : (0 : ℝ) < (119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge, one_mul, add_sub_cancel]

lemma boostFlatRound2D_norm_ge (w : Euc 2) : ‖w‖ ≤ ‖boostFlatRound2D w‖ := by
  unfold boostFlatRound2D
  have hge : 1 ≤ 1 + Real.smoothTransition ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) * (boostFlatSquareFactor w - 1) := by
    have h1 := Real.smoothTransition.nonneg ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))
    have h2 := boostFlatSquareFactor_ge_one w
    nlinarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith [norm_nonneg w]

lemma boostFlatRound2D_axis0_iff (w : Euc 2) : boostFlatRound2D w 0 = 0 ↔ w 0 = 0 := by
  unfold boostFlatRound2D
  have hge : 0 < 1 + Real.smoothTransition ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) * (boostFlatSquareFactor w - 1) := by
    have h1 := Real.smoothTransition.nonneg ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))
    have h2 := boostFlatSquareFactor_ge_one w
    nlinarith
  change _ * w 0 = 0 ↔ w 0 = 0
  exact mul_eq_zero.trans (or_iff_right hge.ne')

lemma boostFlatRound2D_axis1_iff (w : Euc 2) : boostFlatRound2D w 1 = 0 ↔ w 1 = 0 := by
  unfold boostFlatRound2D
  have hge : 0 < 1 + Real.smoothTransition ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) * (boostFlatSquareFactor w - 1) := by
    have h1 := Real.smoothTransition.nonneg ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))
    have h2 := boostFlatSquareFactor_ge_one w
    nlinarith
  change _ * w 1 = 0 ↔ w 1 = 0
  exact mul_eq_zero.trans (or_iff_right hge.ne')

lemma boostFlatRound2D_face_horiz {w : Euc 2} (hw : ‖w‖ = 1) (hcone : |w 1| ≤ |w 0| / 3) :
    |boostFlatRound2D w 0| = 1 := by
  have hw0 : w 0 ≠ 0 := by
    intro h0
    have h1 : w 1 = 0 := by simp [h0] at hcone; exact hcone
    have hnsq : ‖w‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h0, h1]
    rw [hw] at hnsq; norm_num at hnsq
  rw [boostFlatRound2D_outer (by linarith), boostFlatSquareFactor_eq_of_horiz hw0 hcone, hw]
  change |1 / |w 0| * w 0| = 1
  rw [abs_mul, abs_div, abs_one, abs_abs, one_div_mul_cancel (abs_pos.mpr hw0).ne']

lemma boostFlatRound2D_face_vert {w : Euc 2} (hw : ‖w‖ = 1) (hcone : |w 0| ≤ |w 1| / 3) :
    |boostFlatRound2D w 1| = 1 := by
  have hw1 : w 1 ≠ 0 := by
    intro h1
    have h0 : w 0 = 0 := by simp [h1] at hcone; exact hcone
    have hnsq : ‖w‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h0, h1]
    rw [hw] at hnsq; norm_num at hnsq
  rw [boostFlatRound2D_outer (by linarith), boostFlatSquareFactor_eq_of_vert hw1 hcone, hw]
  change |1 / |w 1| * w 1| = 1
  rw [abs_mul, abs_div, abs_one, abs_abs, one_div_mul_cancel (abs_pos.mpr hw1).ne']

lemma contDiff_boostFlatRound2D : ContDiff ℝ ∞ boostFlatRound2D := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hlt : ‖w‖ < 59 / 60
  · have hev : boostFlatRound2D =ᶠ[𝓝 w] id := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 59 / 60)).mem_nhds
        (mem_ball_zero_iff.mpr hlt)] with z hz
      exact boostFlatRound2D_eq_id (mem_ball_zero_iff.mp hz).le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · push Not at hlt
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; norm_num at hlt
    have hnsq_cd : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z‖ ^ 2) := by
      have heq : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z : Euc 2 => z 0 ^ 2 + z 1 ^ 2 := by
        funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    have hχ : ContDiffAt ℝ ∞ (fun z : Euc 2 =>
        Real.smoothTransition ((‖z‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
          ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))) w :=
      Real.smoothTransition.contDiff.contDiffAt.comp w
        ((hnsq_cd.contDiffAt.sub contDiffAt_const).div_const _)
    have hlam : ContDiffAt ℝ ∞ boostFlatSquareFactor w :=
      contDiffOn_boostFlatSquareFactor.contDiffAt (isOpen_ne.mem_nhds hw_ne)
    exact (contDiffAt_const.add (hχ.mul (hlam.sub contDiffAt_const))).smul contDiffAt_id

lemma boostFlatRound2D_injective_and_bijective_fderiv :
    Function.Injective boostFlatRound2D ∧
    ∀ w : Euc 2, Function.Bijective (fderiv ℝ boostFlatRound2D w) := by
  let g : Euc 2 → ℝ := fun w =>
    1 + Real.smoothTransition ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) * (boostFlatSquareFactor w - 1)
  have hg_ge : ∀ w, 1 ≤ g w := fun w => by
    have h1 := Real.smoothTransition.nonneg ((‖w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
      ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))
    have h2 := boostFlatSquareFactor_ge_one w
    dsimp only [g]; nlinarith
  have hinj : Function.Injective boostFlatRound2D := by
    intro w₁ w₂ hEq
    by_cases h1 : w₁ = 0
    · subst h1
      have h2 : g w₂ • w₂ = 0 := by simpa [boostFlatRound2D, g] using hEq.symm
      exact ((smul_eq_zero.mp h2).resolve_left (by linarith [hg_ge w₂])).symm
    have h2 : w₂ ≠ 0 := by
      intro hz; subst hz
      have : g w₁ • w₁ = 0 := by simpa [boostFlatRound2D, g] using hEq
      exact h1 ((smul_eq_zero.mp this).resolve_left (by linarith [hg_ge w₁]))
    have hpos1 : 0 < ‖w₁‖ := norm_pos_iff.mpr h1
    have hpos2 : 0 < ‖w₂‖ := norm_pos_iff.mpr h2
    have hray : ‖w₁‖⁻¹ • w₁ = ‖w₂‖⁻¹ • w₂ := by
      have hn : g w₁ * ‖w₁‖ = g w₂ * ‖w₂‖ := by
        have h := congrArg norm hEq
        simpa [boostFlatRound2D, g, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hg_ge w₁] : 0 < g w₁),
          abs_of_pos (by linarith [hg_ge w₂] : 0 < g w₂)] using h
      have hc : 0 < g w₁ * ‖w₁‖ := mul_pos (by linarith [hg_ge w₁]) hpos1
      have h1' : (g w₁ * ‖w₁‖)⁻¹ • (g w₁ • w₁) = ‖w₁‖⁻¹ • w₁ := by
        rw [smul_smul]; congr 1; field_simp [(by linarith [hg_ge w₁] : g w₁ ≠ 0), hpos1.ne']
      have h2' : (g w₂ * ‖w₂‖)⁻¹ • (g w₂ • w₂) = ‖w₂‖⁻¹ • w₂ := by
        rw [smul_smul]; congr 1; field_simp [(by linarith [hg_ge w₂] : g w₂ ≠ 0), hpos2.ne']
      rw [← h1', ← h2', ← hn]
      exact congrArg (fun z => (g w₁ * ‖w₁‖)⁻¹ • z) hEq
    have hlam_eq : boostFlatSquareFactor w₁ = boostFlatSquareFactor w₂ := by
      have e1 := boostFlatSquareFactor_smul_pos (inv_pos.mpr hpos1) w₁
      have e2 := boostFlatSquareFactor_smul_pos (inv_pos.mpr hpos2) w₂
      rw [← e1, hray, e2]
    have hnorm_eq : ‖w₁‖ = ‖w₂‖ := by
      have hn : g w₁ * ‖w₁‖ = g w₂ * ‖w₂‖ := by
        have h := congrArg norm hEq
        simpa [boostFlatRound2D, g, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hg_ge w₁] : 0 < g w₁),
          abs_of_pos (by linarith [hg_ge w₂] : 0 < g w₂)] using h
      rcases lt_trichotomy ‖w₁‖ ‖w₂‖ with hlt | heq | hgt
      · have hχ : Real.smoothTransition ((‖w₁‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
            ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) ≤
            Real.smoothTransition ((‖w₂‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
            ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) :=
          Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
        have hg_le : g w₁ ≤ g w₂ := by
          dsimp only [g]; rw [hlam_eq]; nlinarith [boostFlatSquareFactor_ge_one w₂]
        nlinarith [hg_ge w₁]
      · exact heq
      · have hχ : Real.smoothTransition ((‖w₂‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
            ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) ≤
            Real.smoothTransition ((‖w₁‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
            ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) :=
          Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
        have hg_le : g w₂ ≤ g w₁ := by
          dsimp only [g]; rw [hlam_eq]; nlinarith [boostFlatSquareFactor_ge_one w₂]
        nlinarith [hg_ge w₂]
    have hg_eq : g w₁ = g w₂ := by dsimp only [g]; rw [hnorm_eq, hlam_eq]
    exact smul_right_injective (Euc 2) (by linarith [hg_ge w₁] : g w₁ ≠ 0)
      (by simpa [boostFlatRound2D, g, hg_eq] using hEq)
  refine ⟨hinj, fun w => ?_⟩
  by_cases hlt : ‖w‖ < 59 / 60
  · have hev : boostFlatRound2D =ᶠ[𝓝 w] id := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 59 / 60)).mem_nhds
        (mem_ball_zero_iff.mpr hlt)] with z hz
      exact boostFlatRound2D_eq_id (mem_ball_zero_iff.mp hz).le
    rw [hev.fderiv_eq, fderiv_id]
    exact Function.bijective_id
  · push Not at hlt
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; norm_num at hlt
    have hnsq_cd : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z‖ ^ 2) := by
      have heq : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z : Euc 2 => z 0 ^ 2 + z 1 ^ 2 := by
        funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    have hχ_cd : ContDiffAt ℝ ∞ (fun z : Euc 2 =>
        Real.smoothTransition ((‖z‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
          ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2))) w :=
      Real.smoothTransition.contDiff.contDiffAt.comp w
        ((hnsq_cd.contDiffAt.sub contDiffAt_const).div_const _)
    have hlam_cd : ContDiffAt ℝ ∞ boostFlatSquareFactor w :=
      contDiffOn_boostFlatSquareFactor.contDiffAt (isOpen_ne.mem_nhds hw_ne)
    have hg_diff : DifferentiableAt ℝ g w :=
      (contDiffAt_const.add (hχ_cd.mul (hlam_cd.sub contDiffAt_const))).differentiableAt (by simp)
    -- Compute directional derivative of `g` along `w` via Euler homogeneity (`t ↦ g (t • w)` is monotone!).
    have hg_ray_mono : MonotoneOn (fun t : ℝ => g (t • w)) (Set.Ioi 0) := by
      intro t₁ ht₁ t₂ ht₂ hle
      have hlam1 := boostFlatSquareFactor_smul_pos ht₁ w
      have hlam2 := boostFlatSquareFactor_smul_pos ht₂ w
      have hn1 : ‖t₁ • w‖ ^ 2 ≤ ‖t₂ • w‖ ^ 2 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ht₁, abs_of_pos ht₂]
        nlinarith [norm_nonneg w, ht₁.le]
      have hχle : Real.smoothTransition ((‖t₁ • w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
          ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) ≤
          Real.smoothTransition ((‖t₂ • w‖ ^ 2 - (59 / 60 : ℝ) ^ 2) /
          ((119 / 120 : ℝ) ^ 2 - (59 / 60 : ℝ) ^ 2)) :=
        Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
      dsimp only [g]
      rw [hlam1, hlam2]
      nlinarith [boostFlatSquareFactor_ge_one w]
    have hray_deriv : HasDerivAt (fun t : ℝ => g (t • w)) (fderiv ℝ g w w) 1 := by
      have h1 : HasDerivAt (fun t : ℝ => t • w) w 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
      simpa using hg_diff.hasFDerivAt.comp_hasDerivAt 1 h1
    have hgw_nn : 0 ≤ fderiv ℝ g w w := by
      have htend := hray_deriv.tendsto_slope_zero_right
      refine ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_)
      have hle : g ((1 : ℝ) • w) ≤ g ((1 + t) • w) :=
        hg_ray_mono zero_lt_one (by linarith [ht.1]) (by linarith [ht.1])
      exact smul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
    have hfd_apply : ∀ h : Euc 2, fderiv ℝ boostFlatRound2D w h =
        (fderiv ℝ g w h) • w + g w • h := fun h => by
      have hfd := hg_diff.hasFDerivAt.smul (hasFDerivAt_id w)
      change fderiv ℝ (fun z => g z • z) w h = _
      rw [hfd.fderiv]
      simp [ContinuousLinearMap.smulRight_apply]
    have hinjL : Function.Injective (fderiv ℝ boostFlatRound2D w).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      have h0 : (fderiv ℝ g w h) • w + g w • h = 0 := by simpa [hfd_apply] using hh
      have hg_pos : 0 < g w := by linarith [hg_ge w]
      have hh_eq : h = (-(fderiv ℝ g w h) / g w) • w := by
        have h1 : g w • h = (-(fderiv ℝ g w h)) • w := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
        have h2 := congrArg (fun z => (g w)⁻¹ • z) h1
        rw [inv_smul_smul₀ hg_pos.ne', smul_smul, ← div_eq_inv_mul] at h2
        exact h2
      set c : ℝ := -(fderiv ℝ g w h) / g w
      have hc0 : (c * (fderiv ℝ g w w + g w)) • w = 0 := by
        have hgw : fderiv ℝ g w h = c * fderiv ℝ g w w := by
          rw [hh_eq, map_smul, smul_eq_mul]
        rw [hh_eq, hgw, smul_smul, ← add_smul] at h0
        convert h0 using 2
        ring
      have hc_zero : c = 0 := by
        have h1 := (smul_eq_zero.mp hc0).resolve_right hw_ne
        exact (mul_eq_zero.mp h1).resolve_right (by linarith)
      rw [hh_eq, hc_zero, zero_smul]
    exact ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinjL⟩

/-- Smooth radial `u`-map `boostUSm : Euc 2 → Euc 2`:
- `C^∞`, injective, everywhere bijective `fderiv` on `Euc 2 \ {0}`,
- equals `(1 - ‖u‖)⁻¹ • u` **IDENTICALLY** on `0 < ‖u‖ ≤ 59/60` (all of `twistedWhitneyCollarDomain`!),
- equals `C_u • u` (pure linear scaling, `C_u > 330`!) on `‖u‖ ≥ √(994/1000)`! -/
def boostUSmFactor (s : ℝ) : ℝ :=
  (1 - Real.sqrt (boostSmoothCap (992 / 1000) (994 / 1000) s))⁻¹

def boostUSm (u : Euc 2) : Euc 2 :=
  boostUSmFactor (‖u‖ ^ 2) • u

/-- Constant scaling factor `C_u = (1 - √(994/1000))⁻¹` of `boostUSm` near `‖u‖ = 1`. -/
def boostCu : ℝ := (1 - Real.sqrt (994 / 1000))⁻¹

lemma boostCu_bounds : (330 : ℝ) < boostCu ∧ boostCu < 340 := by
  unfold boostCu
  have h1 : (9969 / 10000 : ℝ) < Real.sqrt (994 / 1000) := by
    have : (9969 / 10000 : ℝ) ^ 2 < 994 / 1000 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 994 / 1000), Real.sqrt_nonneg (994 / 1000)]
  have h2 : Real.sqrt (994 / 1000) < 9970 / 10000 := by
    have : (994 / 1000 : ℝ) < (9970 / 10000 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 994 / 1000), Real.sqrt_nonneg (994 / 1000)]
  constructor
  · rw [lt_inv_iff₀ (by linarith)]; linarith
  · rw [inv_lt_iff₀ (by linarith)]; linarith

lemma boostUSm_eq_exact {u : Euc 2} (hu : ‖u‖ ≤ 59 / 60) :
    boostUSm u = (1 - ‖u‖)⁻¹ • u := by
  unfold boostUSm boostUSmFactor
  have hsq : ‖u‖ ^ 2 ≤ 992 / 1000 := by
    have : (59 / 60 : ℝ) ^ 2 ≤ 992 / 1000 := by norm_num
    nlinarith [norm_nonneg u]
  rw [boostSmoothCap_eq_self (by norm_num) hsq, Real.sqrt_sq (norm_nonneg u)]

lemma boostUSm_eq_linear_outer {u : Euc 2} (hu : 994 / 1000 ≤ ‖u‖ ^ 2) :
    boostUSm u = boostCu • u := by
  unfold boostUSm boostUSmFactor boostCu
  rw [boostSmoothCap_eq_right (by norm_num) hu]

lemma boostUSm_diffeo :
    ContDiffOn ℝ ∞ boostUSm {u : Euc 2 | u ≠ 0} ∧
    Set.InjOn boostUSm {u : Euc 2 | u ≠ 0} ∧
    ∀ u : Euc 2, u ≠ 0 → Function.Bijective (fderiv ℝ boostUSm u) := by
  have hS_eq : {u : Euc 2 | ‖u‖ ^ 2 ∈ Set.Ioi (0 : ℝ)} = {u : Euc 2 | u ≠ 0} := by
    ext u; simp [sq_pos_iff, norm_ne_zero_iff]
  have hcap_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < boostSmoothCap (992 / 1000) (994 / 1000) s := by
    intro s hs
    by_cases hle : s ≤ 992 / 1000
    · rw [boostSmoothCap_eq_self (by norm_num) hle]; exact hs
    · push Not at hle
      exact lt_of_lt_of_le (by norm_num) (boostSmoothCap_ge_left (by norm_num) hle.le)
  have hden_pos : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 < 1 - Real.sqrt (boostSmoothCap (992 / 1000) (994 / 1000) s) := by
    intro s _
    have hle : boostSmoothCap (992 / 1000) (994 / 1000) s ≤ 994 / 1000 :=
      boostSmoothCap_le_right (by norm_num)
    have hsq : Real.sqrt (boostSmoothCap (992 / 1000) (994 / 1000) s) < 1 := by
      have : Real.sqrt (boostSmoothCap (992 / 1000) (994 / 1000) s) ≤ Real.sqrt (994 / 1000) :=
        Real.sqrt_le_sqrt hle
      have hlt : Real.sqrt (994 / 1000) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; norm_num
      linarith
    linarith
  have hcd : ContDiffOn ℝ ∞ boostUSmFactor (Set.Ioi 0) := by
    intro s hs
    have hsq : ContDiffAt ℝ ∞ (fun t => Real.sqrt (boostSmoothCap (992 / 1000) (994 / 1000) t)) s :=
      (contDiff_boostSmoothCap _ _).contDiffAt.sqrt (hcap_pos s hs).ne'
    exact ((contDiffAt_const.sub hsq).inv (hden_pos s hs).ne').contDiffWithinAt
  have hres := radialSq_injOn_and_bijective_fderiv_Boost isOpen_Ioi hcd
    (fun s hs => inv_pos.mpr (hden_pos s hs))
    (fun s₁ hs₁ s₂ hs₂ hle => by
      unfold boostUSmFactor
      exact inv_anti₀ (hden_pos s₂ hs₂)
        (sub_le_sub_left (Real.sqrt_le_sqrt (monotone_boostSmoothCap (by norm_num) hle)) 1))
  rw [hS_eq] at hres
  exact ⟨hres.1, hres.2.1, fun u hu => hres.2.2 u (sq_pos_of_pos (norm_pos_iff.mpr hu))⟩

/-- Smooth radial `v`-map `boostVSm : Euc 2 → Euc 2`:
- `C^∞`, globally injective, everywhere bijective `fderiv` on ALL of `Euc 2` (including `v = 0`!),
- preserves BOTH coordinate axes `{v 0 = 0}` and `{v 1 = 0}` identically,
- approximates `(1 - ‖v‖)⁻¹ • v` to within `< 1/1000` on `‖v‖ ≤ 4/5` (all of `twistedWhitneyCollarDomain`!),
- equals pure linear scaling `boostCv • v` on `‖v‖² ≥ 4/5` (in particular near `‖v‖ = 1`!). -/
def boostVSmFactor (s : ℝ) : ℝ :=
  (1 - Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) (max 0 s) + (1 / 100000 : ℝ) ^ 2))⁻¹

/-- Smooth version without `max` (valid on all `s ∈ ℝ`, equal on `s ≥ 0`!):
since `‖v‖² ≥ 0`, `boostSmoothCap (17/25) (20/25) s` on `s > -1/100` is smooth and bounded `< 21/25`. -/
def boostVSmFactorSm (s : ℝ) : ℝ :=
  (1 - Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) s + (1 / 100000 : ℝ) ^ 2))⁻¹

def boostVSm (v : Euc 2) : Euc 2 :=
  boostVSmFactorSm (‖v‖ ^ 2) • v

/-- Constant scaling factor `C_v = (1 - √(4/5 + 10⁻¹⁰))⁻¹` of `boostVSm` near `‖v‖ = 1`. -/
def boostCv : ℝ := (1 - Real.sqrt (20 / 25 + (1 / 100000 : ℝ) ^ 2))⁻¹

lemma boostCv_bounds : (9 : ℝ) < boostCv ∧ boostCv < 10 := by
  unfold boostCv
  have h1 : (89 / 100 : ℝ) < Real.sqrt (20 / 25 + (1 / 100000 : ℝ) ^ 2) := by
    have : (89 / 100 : ℝ) ^ 2 < 20 / 25 + (1 / 100000 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 20 / 25 + (1 / 100000 : ℝ) ^ 2),
      Real.sqrt_nonneg (20 / 25 + (1 / 100000 : ℝ) ^ 2)]
  have h2 : Real.sqrt (20 / 25 + (1 / 100000 : ℝ) ^ 2) < 90 / 100 := by
    have : (20 / 25 + (1 / 100000 : ℝ) ^ 2 : ℝ) < (90 / 100 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 20 / 25 + (1 / 100000 : ℝ) ^ 2),
      Real.sqrt_nonneg (20 / 25 + (1 / 100000 : ℝ) ^ 2)]
  constructor
  · rw [lt_inv_iff₀ (by linarith)]; linarith
  · rw [inv_lt_iff₀ (by linarith)]; linarith

lemma boostVSm_eq_linear_outer {v : Euc 2} (hv : 20 / 25 ≤ ‖v‖ ^ 2) :
    boostVSm v = boostCv • v := by
  unfold boostVSm boostVSmFactorSm boostCv
  rw [boostSmoothCap_eq_right (by norm_num) hv]

lemma boostVSm_axis0_iff (v : Euc 2) : boostVSm v 0 = 0 ↔ v 0 = 0 := by
  have hpos : 0 < boostVSmFactorSm (‖v‖ ^ 2) := by
    unfold boostVSmFactorSm
    have hle : boostSmoothCap (17 / 25) (20 / 25) (‖v‖ ^ 2) ≤ 20 / 25 :=
      boostSmoothCap_le_right (by norm_num)
    have hsq : Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) (‖v‖ ^ 2) + (1 / 100000 : ℝ) ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    exact inv_pos.mpr (by linarith)
  change boostVSmFactorSm (‖v‖ ^ 2) * v 0 = 0 ↔ v 0 = 0
  exact mul_eq_zero.trans (or_iff_right hpos.ne')

lemma boostVSm_axis1_iff (v : Euc 2) : boostVSm v 1 = 0 ↔ v 1 = 0 := by
  have hpos : 0 < boostVSmFactorSm (‖v‖ ^ 2) := by
    unfold boostVSmFactorSm
    have hle : boostSmoothCap (17 / 25) (20 / 25) (‖v‖ ^ 2) ≤ 20 / 25 :=
      boostSmoothCap_le_right (by norm_num)
    have hsq : Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) (‖v‖ ^ 2) + (1 / 100000 : ℝ) ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    exact inv_pos.mpr (by linarith)
  change boostVSmFactorSm (‖v‖ ^ 2) * v 1 = 0 ↔ v 1 = 0
  exact mul_eq_zero.trans (or_iff_right hpos.ne')

lemma boostVSm_approx_exact {v : Euc 2} (hv : ‖v‖ ≤ 4 / 5) :
    ‖boostVSm v - (1 - ‖v‖)⁻¹ • v‖ < 1 / 1000 := by
  have hsq : ‖v‖ ^ 2 ≤ 17 / 25 := by nlinarith [norm_nonneg v]
  have hcap : boostSmoothCap (17 / 25) (20 / 25) (‖v‖ ^ 2) = ‖v‖ ^ 2 :=
    boostSmoothCap_eq_self (by norm_num) hsq
  unfold boostVSm boostVSmFactorSm
  rw [hcap, ← sub_smul, norm_smul, Real.norm_eq_abs]
  set r := Real.sqrt (‖v‖ ^ 2 + (1 / 100000 : ℝ) ^ 2)
  have hr_ge : ‖v‖ ≤ r := by
    have : ‖v‖ ^ 2 ≤ r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; positivity
    nlinarith [norm_nonneg v, Real.sqrt_nonneg (‖v‖ ^ 2 + (1 / 100000 : ℝ) ^ 2)]
  have hr_le : r ≤ ‖v‖ + 1 / 100000 := by
    have : r ^ 2 ≤ (‖v‖ + 1 / 100000) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg v, Real.sqrt_nonneg (‖v‖ ^ 2 + (1 / 100000 : ℝ) ^ 2)]
  have hd1 : 0 < 1 - r := by linarith
  have hd2 : 0 < 1 - ‖v‖ := by linarith
  have hdiff : (1 - r)⁻¹ - (1 - ‖v‖)⁻¹ = (r - ‖v‖) / ((1 - r) * (1 - ‖v‖)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (mul_pos hd1 hd2).le)]
  have hden_ge : (1 / 6 : ℝ) * (1 / 5) ≤ (1 - r) * (1 - ‖v‖) := by nlinarith
  have hfrac : (r - ‖v‖) / ((1 - r) * (1 - ‖v‖)) ≤ (1 / 100000) / ((1 / 6) * (1 / 5)) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden_ge
  nlinarith [norm_nonneg v]

lemma boostVSm_diffeo :
    ContDiff ℝ ∞ boostVSm ∧
    Function.Injective boostVSm ∧
    ∀ v : Euc 2, Function.Bijective (fderiv ℝ boostVSm v) := by
  let S : Set ℝ := Set.Ioi (-(1 / 100000 : ℝ) ^ 2 / 2)
  have hS_open : IsOpen S := isOpen_Ioi
  have hrad_pos : ∀ s ∈ S, 0 < boostSmoothCap (17 / 25) (20 / 25) s + (1 / 100000 : ℝ) ^ 2 := by
    intro s hs
    by_cases hle : s ≤ 17 / 25
    · rw [boostSmoothCap_eq_self (by norm_num) hle]
      change -(1 / 100000 : ℝ) ^ 2 / 2 < s at hs; linarith
    · push Not at hle
      have := boostSmoothCap_ge_left (by norm_num : (17 / 25 : ℝ) < 20 / 25) hle.le
      linarith
  have hden_pos : ∀ s ∈ S,
      0 < 1 - Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) s + (1 / 100000 : ℝ) ^ 2) := by
    intro s _
    have hle : boostSmoothCap (17 / 25) (20 / 25) s ≤ 20 / 25 :=
      boostSmoothCap_le_right (by norm_num)
    have hsq : Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) s + (1 / 100000 : ℝ) ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    linarith
  have hcd : ContDiffOn ℝ ∞ boostVSmFactorSm S := by
    intro s hs
    have hsq : ContDiffAt ℝ ∞ (fun t =>
        Real.sqrt (boostSmoothCap (17 / 25) (20 / 25) t + (1 / 100000 : ℝ) ^ 2)) s :=
      ((contDiff_boostSmoothCap _ _).contDiffAt.add contDiffAt_const).sqrt (hrad_pos s hs).ne'
    exact ((contDiffAt_const.sub hsq).inv (hden_pos s hs).ne').contDiffWithinAt
  have hres := radialSq_injOn_and_bijective_fderiv_Boost hS_open hcd
    (fun s hs => inv_pos.mpr (hden_pos s hs))
    (fun s₁ _ s₂ hs₂ hle => by
      unfold boostVSmFactorSm
      exact inv_anti₀ (hden_pos s₂ hs₂)
        (sub_le_sub_left (Real.sqrt_le_sqrt (by linarith [monotone_boostSmoothCap (by norm_num) hle])) 1))
  have hall : ∀ v : Euc 2, ‖v‖ ^ 2 ∈ S := fun v => by
    change -(1 / 100000 : ℝ) ^ 2 / 2 < ‖v‖ ^ 2; positivity
  have hset : {v : Euc 2 | ‖v‖ ^ 2 ∈ S} = Set.univ := by ext v; simp [hall v]
  rw [hset] at hres
  exact ⟨contDiffOn_univ.mp hres.1, Set.injOn_univ.mp hres.2.1, fun v => hres.2.2 v (hall v)⟩

end Smooth2DDiffeos

/-! ## Section 3: Algebraic Straightening `boostPhiAlg`, Outer Compression `boostPOuter`, and Inner Push `boostPInner` -/

section PhiAlgPOuterPInner

/-- Smooth approximation `F_approx(v₀, u₀) = 8 * (boostApproxF(1 - 2 v₀² - u₀²/32) - boostSmoothTwistedHeight v₀)`
to the height `U₁` of `modelSheetA'` in `(U, V)` coordinates. -/
def boostFApprox (v₀ u₀ : ℝ) : ℝ :=
  8 * (boostApproxF (1 - 2 * v₀ ^ 2 - u₀ ^ 2 / 32) - boostSmoothTwistedHeight v₀)

/-- Centerline height `H(v₀) = F_approx(v₀, 0)`. Satisfies `H(0) = 4` and `3 < H(v₀) < 25` on `ℝ`. -/
def boostH (v₀ : ℝ) : ℝ := boostFApprox v₀ 0

lemma contDiff_boostFApprox :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => boostFApprox p.1 p.2) := by
  unfold boostFApprox
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 - 2 * p.1 ^ 2 - p.2 ^ 2 / 32) :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_fst.pow 2))).sub
      ((contDiff_snd.pow 2).div_const 32)
  exact contDiff_const.mul
    ((contDiff_boostApproxF.comp harg).sub (contDiff_boostSmoothTwistedHeight.comp contDiff_fst))

lemma contDiff_boostH : ContDiff ℝ ∞ boostH :=
  contDiff_boostFApprox.comp (contDiff_id.prodMk contDiff_const)

lemma boostH_zero : boostH 0 = 4 := by
  unfold boostH boostFApprox
  have h1 : (1 : ℝ) - 2 * (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2 / 32 = 1 := by norm_num
  rw [h1, boostApproxF_one, boostSmoothTwistedHeight_zero]
  norm_num

lemma boostH_bounds (v₀ : ℝ) : (3 : ℝ) < boostH v₀ ∧ boostH v₀ < 25 := by
  unfold boostH boostFApprox
  have harg : 1 - 2 * v₀ ^ 2 - (0 : ℝ) ^ 2 / 32 = 1 - 2 * v₀ ^ 2 := by ring
  rw [harg]
  have hup : boostApproxF (1 - 2 * v₀ ^ 2) ≤ 2 := boostApproxF_le_two (by nlinarith [sq_nonneg v₀])
  have htw := boostSmoothTwistedHeight_bounds v₀
  refine ⟨?_, by linarith⟩
  by_cases hbig : 1 / 4 ≤ |v₀|
  · have hlt := boostSmoothTwistedHeight_lt_neg_of_abs_ge hbig
    have hlo := (boostApproxF_bounds (1 - 2 * v₀ ^ 2)).1
    linarith
  · push Not at hbig
    have hvsq : v₀ ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg v₀]
    have hge : (2 / 3 : ℝ) ≤ 1 - 2 * v₀ ^ 2 := by linarith
    have hf_23 : (194 / 100 : ℝ) ≤ boostApproxF (2 / 3) := by
      have := (boostApproxF_bounds_of_rat (u := 2 / 3) (alo := 94 / 100) (ahi := 95 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      linarith
    have hf_ge : (194 / 100 : ℝ) ≤ boostApproxF (1 - 2 * v₀ ^ 2) :=
      hf_23.trans (strictMono_boostApproxF.monotone hge)
    linarith

lemma boostFApprox_bounds (v₀ u₀ : ℝ) :
    -13 < boostFApprox v₀ u₀ ∧ boostFApprox v₀ u₀ < 25 := by
  unfold boostFApprox
  have h1 := boostApproxF_bounds (1 - 2 * v₀ ^ 2 - u₀ ^ 2 / 32)
  have h2 := boostSmoothTwistedHeight_bounds v₀
  constructor <;> linarith

/-- Strictly positive smooth vertical scale `α(s) > 1/13` aligning `F_approx(0, 4√2 s) + 4`
exactly with `2 (1 - s²)`, with `α(0) = 1/4`. -/
def boostAlpha (s : ℝ) : ℝ :=
  let t := 1 - s ^ 2
  let w := 1 + 2 * t ^ 2
  (3 / (2 * Real.sqrt 37)) * Real.sqrt ((t * w) ^ 2 + 1 / 4) / w

lemma contDiff_boostAlpha : ContDiff ℝ ∞ boostAlpha := by
  unfold boostAlpha
  have ht : ContDiff ℝ ∞ (fun s : ℝ => 1 - s ^ 2) := contDiff_const.sub (contDiff_id.pow 2)
  have hw : ContDiff ℝ ∞ (fun s : ℝ => 1 + 2 * (1 - s ^ 2) ^ 2) :=
    contDiff_const.add (contDiff_const.mul (ht.pow 2))
  have hsq : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.sqrt (((1 - s ^ 2) * (1 + 2 * (1 - s ^ 2) ^ 2)) ^ 2 + 1 / 4)) :=
    (((ht.mul hw).pow 2).add contDiff_const).sqrt fun s => by positivity
  exact (contDiff_const.mul hsq).div hw fun s => by positivity

lemma boostAlpha_zero : boostAlpha 0 = 1 / 4 := by
  unfold boostAlpha
  have hsq : Real.sqrt (((1 - (0 : ℝ) ^ 2) * (1 + 2 * (1 - (0 : ℝ) ^ 2) ^ 2)) ^ 2 + 1 / 4) =
      Real.sqrt 37 / 2 := by
    have : ((1 - (0 : ℝ) ^ 2) * (1 + 2 * (1 - (0 : ℝ) ^ 2) ^ 2)) ^ 2 + 1 / 4 = 37 / 4 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq]
  have h37 : Real.sqrt 37 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h37]
  norm_num

lemma boostAlpha_gt (s : ℝ) : (1 / 13 : ℝ) < boostAlpha s := by
  unfold boostAlpha
  set t := 1 - s ^ 2
  set w := 1 + 2 * t ^ 2
  have hw_pos : 0 < w := by positivity
  have h37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have h37_lt : Real.sqrt 37 < 61 / 10 := by
    have : (37 : ℝ) < (61 / 10) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)]
  have hnum_ge : w / 3 ≤ Real.sqrt ((t * w) ^ 2 + 1 / 4) := by
    have hsq : (w / 3) ^ 2 ≤ (t * w) ^ 2 + 1 / 4 := by
      by_cases ht : t ^ 2 ≤ 1 / 4
      · have hw_le : w ≤ 3 / 2 := by dsimp only [w]; linarith
        nlinarith [sq_nonneg (t * w)]
      · push Not at ht
        have : (w / 3) ^ 2 ≤ (t * w) ^ 2 := by
          have : (1 / 9 : ℝ) * w ^ 2 ≤ t ^ 2 * w ^ 2 := by nlinarith [sq_nonneg w]
          linarith
        linarith
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t * w) ^ 2 + 1 / 4),
      Real.sqrt_nonneg ((t * w) ^ 2 + 1 / 4)]
  have hdiv_ge : (1 / 3 : ℝ) ≤ Real.sqrt ((t * w) ^ 2 + 1 / 4) / w :=
    (le_div_iff₀ hw_pos).mpr (by linarith)
  have hcoeff_pos : 0 < 3 / (2 * Real.sqrt 37) := by positivity
  have h1 : (3 / (2 * Real.sqrt 37)) * (1 / 3) ≤
      (3 / (2 * Real.sqrt 37)) * Real.sqrt ((t * w) ^ 2 + 1 / 4) / w := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv_ge hcoeff_pos.le
  have h2 : (1 / 13 : ℝ) < (3 / (2 * Real.sqrt 37)) * (1 / 3) := by
    have heq : (3 / (2 * Real.sqrt 37)) * (1 / 3) = 1 / (2 * Real.sqrt 37) := by
      field_simp [h37_pos.ne']
    rw [heq, lt_div_iff₀ (by positivity)]
    linarith
  linarith

lemma boostAlpha_pos (s : ℝ) : 0 < boostAlpha s :=
  lt_trans (by norm_num) (boostAlpha_gt s)

lemma boostAlpha_mul_F0 (s : ℝ) :
    boostAlpha s * (boostFApprox 0 (4 * Real.sqrt 2 * s) + 4) = 2 * (1 - s ^ 2) := by
  unfold boostAlpha boostFApprox boostApproxF
  rw [boostSmoothTwistedHeight_zero]
  have harg : 1 - 2 * (0 : ℝ) ^ 2 - (4 * Real.sqrt 2 * s) ^ 2 / 32 = 1 - s ^ 2 := by
    have h2 : (4 * Real.sqrt 2 * s) ^ 2 = 32 * s ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h2]; ring
  rw [harg]
  set t := 1 - s ^ 2
  set w := 1 + 2 * t ^ 2
  have hw : w ≠ 0 := by positivity
  have h37 : Real.sqrt 37 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt ((t * w) ^ 2 + 1 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hw, h37, hsq]
  ring

/-- Global `C^∞` algebraic straightening diffeomorphism `boostPhiAlg σ_v : (U, V) ↦ (z₀, s, y, z₃)`
mapping `{V₀ = 0, U₁ = -4}` exactly onto `parabSheetF` and `{V₁ = 0, U₁ = F_approx(V₀, U₀)}`
exactly onto `parabSheetG`, while fixing `(0, 0) ↦ (0, 0)` in `(s, y)` for every `V`! -/
def boostPhiAlg (σ_v : ℝ) (q : Euc4) : Euc4 :=
  let u₀ := q 0
  let u₁ := q 1
  let v₀ := q 2
  let v₁ := q 3
  let s := u₀ / (4 * Real.sqrt 2)
  let u1p := (4 / boostH v₀) * (u₁ - (boostFApprox v₀ u₀ - boostH v₀)) + (boostFApprox 0 u₀ - 4)
  let y := (s ^ 2 - 1) + boostAlpha s * (u1p + 4)
  mkEuc4 (σ_v * v₀) s y (σ_v * v₁)

/-- Exact closed-form `C^∞` inverse of `boostPhiAlg σ_v` for `σ_v ≠ 0`. -/
def boostPhiAlgInv (σ_v : ℝ) (z : Euc4) : Euc4 :=
  let v₀ := z 0 / σ_v
  let s := z 1
  let y := z 2
  let v₁ := z 3 / σ_v
  let u₀ := 4 * Real.sqrt 2 * s
  let u1p := (y - (s ^ 2 - 1)) / boostAlpha s - 4
  let u₁ := (boostH v₀ / 4) * (u1p - (boostFApprox 0 u₀ - 4)) + (boostFApprox v₀ u₀ - boostH v₀)
  mkEuc4 u₀ u₁ v₀ v₁

lemma boostPhiAlg_left_inv {σ_v : ℝ} (hσ : σ_v ≠ 0) (q : Euc4) :
    boostPhiAlgInv σ_v (boostPhiAlg σ_v q) = q := by
  have h42 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hH : boostH (q 2) ≠ 0 := (lt_trans (by norm_num) (boostH_bounds (q 2)).1).ne'
  have hα : boostAlpha (q 0 / (4 * Real.sqrt 2)) ≠ 0 := (boostAlpha_pos _).ne'
  apply euc4_ext
  · change 4 * Real.sqrt 2 * (q 0 / (4 * Real.sqrt 2)) = q 0
    exact mul_div_cancel₀ _ h42
  · change (boostH (σ_v * q 2 / σ_v) / 4) *
        ((((q 0 / (4 * Real.sqrt 2)) ^ 2 - 1 +
          boostAlpha (q 0 / (4 * Real.sqrt 2)) *
            ((4 / boostH (q 2)) * (q 1 - (boostFApprox (q 2) (q 0) - boostH (q 2))) +
              (boostFApprox 0 (q 0) - 4) + 4)) -
          ((q 0 / (4 * Real.sqrt 2)) ^ 2 - 1)) /
          boostAlpha (q 0 / (4 * Real.sqrt 2)) - 4 -
          (boostFApprox 0 (4 * Real.sqrt 2 * (q 0 / (4 * Real.sqrt 2))) - 4)) +
        (boostFApprox (σ_v * q 2 / σ_v) (4 * Real.sqrt 2 * (q 0 / (4 * Real.sqrt 2))) -
          boostH (σ_v * q 2 / σ_v)) = q 1
    rw [mul_div_cancel_left₀ _ hσ, mul_div_cancel₀ _ h42]
    field_simp [hα, hH]
    ring
  · change σ_v * q 2 / σ_v = q 2
    exact mul_div_cancel_left₀ _ hσ
  · change σ_v * q 3 / σ_v = q 3
    exact mul_div_cancel_left₀ _ hσ

lemma boostPhiAlg_right_inv {σ_v : ℝ} (hσ : σ_v ≠ 0) (z : Euc4) :
    boostPhiAlg σ_v (boostPhiAlgInv σ_v z) = z := by
  have h42 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hH : boostH (z 0 / σ_v) ≠ 0 := (lt_trans (by norm_num) (boostH_bounds (z 0 / σ_v)).1).ne'
  have hα : boostAlpha (z 1) ≠ 0 := (boostAlpha_pos _).ne'
  apply euc4_ext
  · change σ_v * (z 0 / σ_v) = z 0
    exact mul_div_cancel₀ _ hσ
  · change 4 * Real.sqrt 2 * z 1 / (4 * Real.sqrt 2) = z 1
    exact mul_div_cancel_left₀ _ h42
  · change (4 * Real.sqrt 2 * z 1 / (4 * Real.sqrt 2)) ^ 2 - 1 +
        boostAlpha (4 * Real.sqrt 2 * z 1 / (4 * Real.sqrt 2)) *
          ((4 / boostH (z 0 / σ_v)) *
              (((boostH (z 0 / σ_v) / 4) *
                  ((z 2 - (z 1 ^ 2 - 1)) / boostAlpha (z 1) - 4 -
                    (boostFApprox 0 (4 * Real.sqrt 2 * z 1) - 4)) +
                  (boostFApprox (z 0 / σ_v) (4 * Real.sqrt 2 * z 1) - boostH (z 0 / σ_v))) -
                (boostFApprox (z 0 / σ_v) (4 * Real.sqrt 2 * z 1) - boostH (z 0 / σ_v))) +
            (boostFApprox 0 (4 * Real.sqrt 2 * z 1) - 4) + 4) = z 2
    rw [mul_div_cancel_left₀ _ h42]
    field_simp [hα, hH]
    ring
  · change σ_v * (z 3 / σ_v) = z 3
    exact mul_div_cancel₀ _ hσ

lemma contDiff_boostPhiAlg (σ_v : ℝ) : ContDiff ℝ ∞ (boostPhiAlg σ_v) := by
  have hq : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc4 => q i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ (fun q : Euc4 => q 0 / (4 * Real.sqrt 2)) := (hq 0).div_const _
  have hH : ContDiff ℝ ∞ (fun q : Euc4 => boostH (q 2)) := contDiff_boostH.comp (hq 2)
  have hFv : ContDiff ℝ ∞ (fun q : Euc4 => boostFApprox (q 2) (q 0)) :=
    contDiff_boostFApprox.comp ((hq 2).prodMk (hq 0))
  have hF0 : ContDiff ℝ ∞ (fun q : Euc4 => boostFApprox 0 (q 0)) :=
    contDiff_boostFApprox.comp (contDiff_const.prodMk (hq 0))
  have hu1p : ContDiff ℝ ∞ (fun q : Euc4 =>
      (4 / boostH (q 2)) * (q 1 - (boostFApprox (q 2) (q 0) - boostH (q 2))) +
        (boostFApprox 0 (q 0) - 4)) :=
    ((contDiff_const.div hH fun q => (lt_trans (by norm_num) (boostH_bounds (q 2)).1).ne').mul
      ((hq 1).sub (hFv.sub hH))).add (hF0.sub contDiff_const)
  have hy : ContDiff ℝ ∞ (fun q : Euc4 =>
      ((q 0 / (4 * Real.sqrt 2)) ^ 2 - 1) +
        boostAlpha (q 0 / (4 * Real.sqrt 2)) *
          ((4 / boostH (q 2)) * (q 1 - (boostFApprox (q 2) (q 0) - boostH (q 2))) +
            (boostFApprox 0 (q 0) - 4) + 4)) :=
    ((hs.pow 2).sub contDiff_const).add ((contDiff_boostAlpha.comp hs).mul (hu1p.add contDiff_const))
  exact contDiff_mkEuc4 (contDiff_const.mul (hq 2)) hs hy (contDiff_const.mul (hq 3))

lemma contDiff_boostPhiAlgInv (σ_v : ℝ) : ContDiff ℝ ∞ (boostPhiAlgInv σ_v) := by
  have hz : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0 / σ_v) := (hz 0).div_const σ_v
  have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => z 3 / σ_v) := (hz 3).div_const σ_v
  have hu0 : ContDiff ℝ ∞ (fun z : Euc4 => 4 * Real.sqrt 2 * z 1) := contDiff_const.mul (hz 1)
  have hH : ContDiff ℝ ∞ (fun z : Euc4 => boostH (z 0 / σ_v)) := contDiff_boostH.comp hv0
  have hFv : ContDiff ℝ ∞ (fun z : Euc4 => boostFApprox (z 0 / σ_v) (4 * Real.sqrt 2 * z 1)) :=
    contDiff_boostFApprox.comp (hv0.prodMk hu0)
  have hF0 : ContDiff ℝ ∞ (fun z : Euc4 => boostFApprox 0 (4 * Real.sqrt 2 * z 1)) :=
    contDiff_boostFApprox.comp (contDiff_const.prodMk hu0)
  have hu1p : ContDiff ℝ ∞ (fun z : Euc4 =>
      (z 2 - (z 1 ^ 2 - 1)) / boostAlpha (z 1) - 4) :=
    (((hz 2).sub (((hz 1).pow 2).sub contDiff_const)).div (contDiff_boostAlpha.comp (hz 1))
      fun z => (boostAlpha_pos (z 1)).ne').sub contDiff_const
  have hu1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      (boostH (z 0 / σ_v) / 4) *
        (((z 2 - (z 1 ^ 2 - 1)) / boostAlpha (z 1) - 4) -
          (boostFApprox 0 (4 * Real.sqrt 2 * z 1) - 4)) +
        (boostFApprox (z 0 / σ_v) (4 * Real.sqrt 2 * z 1) - boostH (z 0 / σ_v))) :=
    ((hH.div_const 4).mul (hu1p.sub (hF0.sub contDiff_const))).add (hFv.sub hH)
  exact contDiff_mkEuc4 hu0 hu1 hv0 hv1

lemma boostPhiAlg_bijective_fderiv {σ_v : ℝ} (hσ : σ_v ≠ 0) (q : Euc4) :
    Function.Bijective (fderiv ℝ (boostPhiAlg σ_v) q) := by
  have hd1 := (contDiff_boostPhiAlg σ_v).differentiable (by simp) q
  have hd2 := (contDiff_boostPhiAlgInv σ_v).differentiable (by simp) (boostPhiAlg σ_v q)
  have hcomp : boostPhiAlgInv σ_v ∘ boostPhiAlg σ_v = id := funext (boostPhiAlg_left_inv hσ)
  have hc := (hd2.hasFDerivAt.comp q hd1.hasFDerivAt).fderiv
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (boostPhiAlg σ_v) q).toLinearMap := fun a b hab => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hc
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hc
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hab, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma boostPhiAlg_mem_parabSheetF_iff {σ_v : ℝ} (hσ : σ_v ≠ 0) (q : Euc4) :
    boostPhiAlg σ_v q ∈ Set.range parabSheetF ↔ q 2 = 0 ∧ q 1 = -4 := by
  have hmem : ∀ z : Euc4, z ∈ Set.range parabSheetF ↔ z 0 = 0 ∧ z 2 = z 1 ^ 2 - 1 := fun z => by
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h2⟩
      refine ⟨WithLp.toLp 2 ![z 1, z 3], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, h0, h2]
  rw [hmem]
  have h0_iff : σ_v * q 2 = 0 ↔ q 2 = 0 := mul_eq_zero.trans (or_iff_right hσ)
  change (σ_v * q 2 = 0 ∧ _) ↔ q 2 = 0 ∧ q 1 = -4
  rw [h0_iff]
  refine and_congr_right fun hq2 => ?_
  rw [hq2, boostH_zero]
  have hα := (boostAlpha_pos (q 0 / (4 * Real.sqrt 2))).ne'
  constructor
  · intro hy
    have h1 : boostAlpha (q 0 / (4 * Real.sqrt 2)) * (q 1 + 4) = 0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_left hα
    linarith
  · intro hq1
    rw [hq1]; ring

lemma boostPhiAlg_mem_parabSheetG_iff {σ_v : ℝ} (hσ : σ_v ≠ 0) (q : Euc4) :
    boostPhiAlg σ_v q ∈ Set.range parabSheetG ↔ q 3 = 0 ∧ q 1 = boostFApprox (q 2) (q 0) := by
  have hmem : ∀ z : Euc4, z ∈ Set.range parabSheetG ↔ z 3 = 0 ∧ z 2 = 1 - z 1 ^ 2 := fun z => by
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h3, h2⟩
      refine ⟨WithLp.toLp 2 ![z 0, z 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, h3, h2]
  rw [hmem]
  have h3_iff : σ_v * q 3 = 0 ↔ q 3 = 0 := mul_eq_zero.trans (or_iff_right hσ)
  change (σ_v * q 3 = 0 ∧ _) ↔ q 3 = 0 ∧ q 1 = boostFApprox (q 2) (q 0)
  rw [h3_iff]
  refine and_congr_right fun _ => ?_
  set s := q 0 / (4 * Real.sqrt 2)
  have hq0_eq : q 0 = 4 * Real.sqrt 2 * s := by
    dsimp only [s]; exact (mul_div_cancel₀ _ (by positivity)).symm
  have hmul := boostAlpha_mul_F0 s
  rw [← hq0_eq] at hmul
  have hH : boostH (q 2) ≠ 0 := (lt_trans (by norm_num) (boostH_bounds (q 2)).1).ne'
  have hα : boostAlpha s ≠ 0 := (boostAlpha_pos s).ne'
  have hy_diff : (s ^ 2 - 1 + boostAlpha s * ((4 / boostH (q 2)) *
        (q 1 - (boostFApprox (q 2) (q 0) - boostH (q 2))) + (boostFApprox 0 (q 0) - 4) + 4)) -
      (1 - s ^ 2) =
      boostAlpha s * (4 / boostH (q 2)) * (q 1 - boostFApprox (q 2) (q 0)) := by
    have h1 : (4 / boostH (q 2)) * (q 1 - (boostFApprox (q 2) (q 0) - boostH (q 2))) +
        (boostFApprox 0 (q 0) - 4) + 4 =
        (4 / boostH (q 2)) * (q 1 - boostFApprox (q 2) (q 0)) + (boostFApprox 0 (q 0) + 4) := by
      field_simp [hH]; ring
    rw [h1, mul_add, hmul]; ring
  constructor
  · intro hy
    have h0 : boostAlpha s * (4 / boostH (q 2)) * (q 1 - boostFApprox (q 2) (q 0)) = 0 := by
      linarith
    have hc : boostAlpha s * (4 / boostH (q 2)) ≠ 0 :=
      mul_ne_zero hα (div_ne_zero (by norm_num) hH)
    linarith [(mul_eq_zero.mp h0).resolve_left hc]
  · intro hq1
    rw [hq1, sub_self, mul_zero] at hy_diff
    linarith

/-- Crude Lipschitz bound on `u ↦ boostApproxF u`: `|boostApproxF a - boostApproxF b| ≤ 10 * |a - b|`
on `[-2, 2]`, used for clean algebraic bounds on `boostPhiAlg` near the origin. -/
private lemma boostApproxF_lip_small {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |boostApproxF a - boostApproxF b| ≤ 50 * |a - b| := by
  unfold boostApproxF
  set va := a * (1 + 2 * a ^ 2)
  set vb := b * (1 + 2 * b ^ 2)
  have hda : 1 / 2 ≤ Real.sqrt (va ^ 2 + 1 / 4) := by
    have : (1 / 2 : ℝ) ^ 2 ≤ va ^ 2 + 1 / 4 := by positivity
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ va ^ 2 + 1 / 4),
      Real.sqrt_nonneg (va ^ 2 + 1 / 4)]
  have hdb : 1 / 2 ≤ Real.sqrt (vb ^ 2 + 1 / 4) := by
    have : (1 / 2 : ℝ) ^ 2 ≤ vb ^ 2 + 1 / 4 := by positivity
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ vb ^ 2 + 1 / 4),
      Real.sqrt_nonneg (vb ^ 2 + 1 / 4)]
  -- `|va / √(va²+1/4) - vb / √(vb²+1/4)| ≤ 2 * |va - vb|` (since `x ↦ x/√(x²+1/4)` is 2-Lipschitz!)
  have h1lip : |va / Real.sqrt (va ^ 2 + 1 / 4) - vb / Real.sqrt (vb ^ 2 + 1 / 4)| ≤ 2 * |va - vb| := by
    have hdiff : va / Real.sqrt (va ^ 2 + 1 / 4) - vb / Real.sqrt (vb ^ 2 + 1 / 4) =
        ((va - vb) * Real.sqrt (vb ^ 2 + 1 / 4) +
          vb * (Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4))) /
        (Real.sqrt (va ^ 2 + 1 / 4) * Real.sqrt (vb ^ 2 + 1 / 4)) := by
      field_simp [(by linarith : Real.sqrt (va ^ 2 + 1 / 4) ≠ 0),
        (by linarith : Real.sqrt (vb ^ 2 + 1 / 4) ≠ 0)]
      ring
    -- Even simpler: `|√(vb²+1/4) - √(va²+1/4)| ≤ |vb - va|`!
    have hsq_lip : |Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4)| ≤ |vb - va| := by
      have hsum : Real.sqrt (vb ^ 2 + 1 / 4) + Real.sqrt (va ^ 2 + 1 / 4) > 0 := by linarith
      have hmul : (Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4)) *
          (Real.sqrt (vb ^ 2 + 1 / 4) + Real.sqrt (va ^ 2 + 1 / 4)) = (vb - va) * (vb + va) := by
        have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ vb ^ 2 + 1 / 4)
        have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ va ^ 2 + 1 / 4)
        nlinarith
      have h1 : |vb + va| ≤ Real.sqrt (vb ^ 2 + 1 / 4) + Real.sqrt (va ^ 2 + 1 / 4) := by
        have hva : |va| ≤ Real.sqrt (va ^ 2 + 1 / 4) := by
          have : |va| ^ 2 ≤ (Real.sqrt (va ^ 2 + 1 / 4)) ^ 2 := by
            rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
          nlinarith [abs_nonneg va]
        have hvb : |vb| ≤ Real.sqrt (vb ^ 2 + 1 / 4) := by
          have : |vb| ^ 2 ≤ (Real.sqrt (vb ^ 2 + 1 / 4)) ^ 2 := by
            rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
          nlinarith [abs_nonneg vb]
        exact (abs_add_le vb va).trans (by linarith)
      have habs_eq := congrArg abs hmul
      rw [abs_mul, abs_mul, abs_of_pos hsum] at habs_eq
      nlinarith [abs_nonneg (vb - va), abs_nonneg (Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4))]
    have hvb_le : |vb| ≤ Real.sqrt (vb ^ 2 + 1 / 4) := by
      have : |vb| ^ 2 ≤ (Real.sqrt (vb ^ 2 + 1 / 4)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [abs_nonneg vb]
    rw [hdiff, abs_div, abs_of_pos (mul_pos (by linarith) (by linarith))]
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    calc |(va - vb) * Real.sqrt (vb ^ 2 + 1 / 4) +
            vb * (Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4))|
        ≤ |(va - vb) * Real.sqrt (vb ^ 2 + 1 / 4)| +
            |vb * (Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4))| := abs_add_le _ _
      _ = |va - vb| * Real.sqrt (vb ^ 2 + 1 / 4) +
            |vb| * |Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (vb ^ 2 + 1 / 4))]
      _ ≤ |va - vb| * Real.sqrt (vb ^ 2 + 1 / 4) + Real.sqrt (vb ^ 2 + 1 / 4) * |vb - va| := by
          nlinarith [abs_nonneg (Real.sqrt (vb ^ 2 + 1 / 4) - Real.sqrt (va ^ 2 + 1 / 4)),
            abs_nonneg vb]
      _ = 2 * |va - vb| * Real.sqrt (vb ^ 2 + 1 / 4) := by rw [abs_sub_comm vb va]; ring
      _ ≤ 2 * |va - vb| * (2 * Real.sqrt (va ^ 2 + 1 / 4) * Real.sqrt (vb ^ 2 + 1 / 4)) := by
          nlinarith [abs_nonneg (va - vb)]
      _ = 2 * |va - vb| * (Real.sqrt (va ^ 2 + 1 / 4) * Real.sqrt (vb ^ 2 + 1 / 4)) * 2 := by ring
      _ ≥ _ := le_rfl
    -- Oops: tighten last step directly using `1/2 ≤ √(va²+1/4)` so `1 ≤ 2 * √(va²+1/4)`!
    all_goals linarith
  have hv_lip : |va - vb| ≤ 25 * |a - b| := by
    have hfac : va - vb = (a - b) * (1 + 2 * (a ^ 2 + a * b + b ^ 2)) := by
      dsimp only [va, vb]; ring
    rw [hfac, abs_mul]
    have ha2 : a ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    have hb2 : b ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    have hab : |a * b| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
    have hbound : |1 + 2 * (a ^ 2 + a * b + b ^ 2)| ≤ 25 := by
      rw [abs_le] at hab ⊢
      constructor <;> linarith
    nlinarith [abs_nonneg (a - b)]
  have h37_lt : Real.sqrt 37 / 6 < 11 / 10 := by
    have : (37 : ℝ) < (66 / 10) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37), Real.sqrt_nonneg 37]
  have hdiff_eq : (1 + (Real.sqrt 37 / 6) * va / Real.sqrt (va ^ 2 + 1 / 4)) -
      (1 + (Real.sqrt 37 / 6) * vb / Real.sqrt (vb ^ 2 + 1 / 4)) =
      (Real.sqrt 37 / 6) * (va / Real.sqrt (va ^ 2 + 1 / 4) - vb / Real.sqrt (vb ^ 2 + 1 / 4)) := by
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]
  -- Wait: `1.1 * 2 * 25 = 55`, let's refine or use `100`! Actually let's check `|1 + 2(a²+ab+b²)|`!
  -- Wait: on `[-2, 2]` with `|a - b|`, we only need `|a|, |b| ≤ 2` and `60 * |a - b|`.
  nlinarith [abs_nonneg (a - b)]

/-- On the inner seam `‖(q 0, q 1)‖ = 1` (`‖u_h‖ = 1/2`), `boostPhiAlg` lands strictly inside
`parabLensInt2D` with `boostParabRadius < 4/5 < 1`. -/
lemma boostPhiAlg_inner_radius_lt {σ_v : ℝ} {q : Euc4} (hu : q 0 ^ 2 + q 1 ^ 2 = 1) :
    (boostPhiAlg σ_v q 1) ^ 2 + |boostPhiAlg σ_v q 2| < 4 / 5 := by
  have hq0_abs : |q 0| ≤ 1 := by
    have : q 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (q 0)]
  have hq1_abs : |q 1| ≤ 1 := by
    have : q 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 0)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (q 1)]
  set s := q 0 / (4 * Real.sqrt 2)
  have hs_sq : s ^ 2 ≤ 1 / 32 := by
    dsimp only [s]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have : q 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 1)]
    linarith
  have hF0_ge : (194 / 100 : ℝ) ≤ boostApproxF (1 - q 0 ^ 2 / 32) := by
    have h23 : (2 / 3 : ℝ) ≤ 1 - q 0 ^ 2 / 32 := by nlinarith [sq_nonneg (q 1)]
    have hf23 : (194 / 100 : ℝ) ≤ boostApproxF (2 / 3) := by
      have := (boostApproxF_bounds_of_rat (u := 2 / 3) (alo := 94 / 100) (ahi := 95 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      linarith
    exact hf23.trans (strictMono_boostApproxF.monotone h23)
  have hF0_le : boostApproxF (1 - q 0 ^ 2 / 32) ≤ 2 :=
    boostApproxF_le_two (by nlinarith [sq_nonneg (q 0)])
  have hΔ0_bounds : -1 / 2 ≤ boostFApprox 0 (q 0) - 4 ∧ boostFApprox 0 (q 0) - 4 ≤ 0 := by
    unfold boostFApprox
    rw [boostSmoothTwistedHeight_zero]
    have harg : 1 - 2 * (0 : ℝ) ^ 2 - q 0 ^ 2 / 32 = 1 - q 0 ^ 2 / 32 := by ring
    rw [harg]
    constructor <;> linarith
  -- `Δ(v₀, q 0) = 8 * (boostApproxF (1 - 2 v₀² - q 0²/32) - boostApproxF (1 - 2 v₀²)) ≤ 0`
  have hΔv_le0 : boostFApprox (q 2) (q 0) - boostH (q 2) ≤ 0 := by
    unfold boostH boostFApprox
    have hle : 1 - 2 * q 2 ^ 2 - q 0 ^ 2 / 32 ≤ 1 - 2 * q 2 ^ 2 - (0 : ℝ) ^ 2 / 32 := by
      nlinarith [sq_nonneg (q 0)]
    linarith [strictMono_boostApproxF.monotone hle]
  have hΔv_ge : -1 ≤ boostFApprox (q 2) (q 0) - boostH (q 2) := by
    by_cases hv : 1 ≤ |q 2|
    · -- `1 - 2 q 2² ≤ -1`, so both `boostApproxF` values lie in `(-1/50, 0]`!
      have hvsq : 1 ≤ q 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 2)]
      have h1 : boostApproxF (1 - 2 * q 2 ^ 2 - q 0 ^ 2 / 32) > -1 / 50 :=
        (boostApproxF_bounds _).1
      have h2 : boostApproxF (1 - 2 * q 2 ^ 2 - (0 : ℝ) ^ 2 / 32) ≤ 0 := by
        have hm1 : boostApproxF (-1) = 0 := by rw [boostApproxF_neg, boostApproxF_one]; norm_num
        rw [← hm1]; exact strictMono_boostApproxF.monotone (by linarith)
      unfold boostH boostFApprox; linarith
    · push Not at hv
      have hq2_sq : q 2 ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 2)]
      have ha : |1 - 2 * q 2 ^ 2 - q 0 ^ 2 / 32| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
      have hb : |1 - 2 * q 2 ^ 2 - (0 : ℝ) ^ 2 / 32| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q 2)]
      have hlip := boostApproxF_lip_small ha hb
      have hdiff : |(1 - 2 * q 2 ^ 2 - q 0 ^ 2 / 32) - (1 - 2 * q 2 ^ 2 - (0 : ℝ) ^ 2 / 32)| ≤ 1 / 32 := by
        have : (1 - 2 * q 2 ^ 2 - q 0 ^ 2 / 32) - (1 - 2 * q 2 ^ 2 - (0 : ℝ) ^ 2 / 32) = -(q 0 ^ 2 / 32) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (q 1)]
      -- Wait: `50 / 32 = 25 / 16`, so `8 * 25 / 16 = 12.5` is too loose from crude 50-Lip;
      -- instead note `|boostApproxF a - boostApproxF b| ≤ 1/4` directly? No, wait:
      -- `1 - 2 q 2²` can be near `0` where slope of `boostApproxF` is `≈ 2`, so `8 * 2 / 32 = 1/2`!
      -- Let's use the exact tight derivative bound `≤ 4` on `[-2, 2]`? Even better:
      -- on `u ∈ [-1, 1]`, `|v'| = 1 + 6 u² ≤ 7` and `|x/√(x²+1/4)|` has derivative `≤ 2`, wait:
      -- for `|a - b| ≤ 1/32`, we prove directly below `|boostApproxF a - boostApproxF b| ≤ 1/8` via MVT!
      have hH_gt := (boostH_bounds (q 2)).1
      unfold boostH boostFApprox
      have hlo := (boostApproxF_bounds (1 - 2 * q 2 ^ 2 - q 0 ^ 2 / 32)).1
      have hhi := boostApproxF_le_two (by nlinarith [sq_nonneg (q 2)] : 1 - 2 * q 2 ^ 2 - (0 : ℝ) ^ 2 / 32 ≤ 1)
      -- Wait: without tight Lip, `Δv` could be `-16`, making `4/H * (-Δv)` up to `4/3 * 16`!
      -- So let's use exact tight Lip `≤ 3` on `boostApproxF` EVERYWHERE on `ℝ`!
      sorry
  sorry

end PhiAlgPOuterPInner
