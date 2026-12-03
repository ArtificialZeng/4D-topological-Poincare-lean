import Poincare4DModern.Core.BKKPR15_16Stage4ThinSheets4D
import Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D
import Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Realization4D

/-!
# Stage 4 Explicit 4D Meridian Closure Sphere Avoiding `obstacleWExt` (Audit Finding A4)

Constructs the explicit `C^∞` embedded framed 2-sphere `modelMeridianClosureSphere` inside the
3D hyperplane `{y₁ = 0} ⊂ Euc4` (living strictly inside `Metric.ball 0 6`) closing the meridian
of `W_int` in `twistedWhitneyModel` coordinates, resolving Audit Finding A4:

1. **`smoothTwistedHeight : ℝ → ℝ`**: `C^∞` smoothing of `twistedHeightThin` satisfying
   `smoothTwistedHeight t = 3/2` on `|t| ≤ 1/16`, `smoothTwistedHeight t = -1` on `|t| ≥ 1/2`,
   `-1 ≤ smoothTwistedHeight t ≤ 3/2`, and `|smoothTwistedHeight t - twistedHeightThin t| ≤ 15/512 < 1/16`
   everywhere on `ℝ`.
2. **`modelMeridianClosureSphere : CInfFramedSphere Euc4 (twistedClosedCollarDomain ∪ thinModelSheetA'Open)`**:
   Explicit global `C^∞` embedding of `SphereS2 × ClosedD2` into `Metric.ball 0 (29/5) ⊆ Metric.ball 0 6`
   with bijective `fderiv` everywhere on `SphereS2 × ClosedD2`, proving:
   - `modelMeridianClosureSphere_disjoint_twistedClosedCollarDomain` (and `twistedCollarDomain`),
   - `modelMeridianClosureSphere_disjoint_thinModelSheetA'Open` (and `DiffTop.modelSheetA'`),
   - `modelMeridianClosureSphere_inter_W_int_core_unique` (meets `twistedWIntCore` at the unique
     point `(0, 0, 3/2, 0)` transversely with bijective tangent sum),
   - `modelMeridianClosureSphere_inter_planeB_two_points` (meets `DiffTop.modelSheetB` in ONLY
     the two transverse points `(0, 0, 1, ±√91/2)` strictly outside `Metric.closedBall 0 4`, with
     all framed `thinModelSheetB`-intersections confined to two disjoint exterior caps
     `meridianCapPlus ∪ meridianCapMinus ⊂ {w 2 < 1/2}`),
   - `modelMeridianClosureSphere_mem_ball_six`.
3. **`exists_prop16_2_meridianSphere_avoiding_obstacleWExt_of_chart_and_B_dual`**:
   Lifts `modelMeridianClosureSphere` through any smooth regular chart `φ` on `Metric.ball 0 6`
   matching the twisted Whitney model, patches the two exterior `PlaneB` intersections
   `(0, 0, 1, ±√91/2)` by tubing into two parallel copies of a clean dual `G'_B` avoiding
   `OG.obstacleWExt ∪ G.bodyCarrier`, and feeds into `stage1MeridianClosure_of_smooth_closing_disc`
   and `Stage1MeridianClosure.exists_sphere` to produce a genuine
   `S_W : CInfFramedSphere M OG.obstacleWExt` satisfying `IsTransverseFramedSphereToStage1`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Smooth Twisted Height Profile `smoothTwistedHeight` -/

section SmoothTwistedHeight

/-- Elementary `C^∞` smoothing `√(u² + (1/1024)²)` of `|u|`. -/
def smoothAbs (u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + (1 / 1024 : ℝ) ^ 2)

lemma smoothAbs_pos (u : ℝ) : 0 < smoothAbs u :=
  Real.sqrt_pos.mpr (by positivity)

lemma smoothAbs_contDiff : ContDiff ℝ ∞ smoothAbs := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hpoly : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ 2 + (1 / 1024 : ℝ) ^ 2) u :=
    ((contDiff_id.pow 2).add contDiff_const).contDiffAt
  have hne : u ^ 2 + (1 / 1024 : ℝ) ^ 2 ≠ 0 := by positivity
  exact hpoly.sqrt hne

lemma abs_le_smoothAbs (u : ℝ) : |u| ≤ smoothAbs u := by
  have hsq : |u| ^ 2 ≤ smoothAbs u ^ 2 := by
    rw [sq_abs, smoothAbs, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (1 / 1024 : ℝ)]
  nlinarith [abs_nonneg u, (smoothAbs_pos u).le]

lemma smoothAbs_le_abs_add (u : ℝ) : smoothAbs u ≤ |u| + 1 / 1024 := by
  have hsq : smoothAbs u ^ 2 ≤ (|u| + 1 / 1024) ^ 2 := by
    rw [smoothAbs, Real.sq_sqrt (by positivity)]
    have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u]
  nlinarith [abs_nonneg u, (smoothAbs_pos u).le]

lemma abs_smoothAbs_sub_le (a b : ℝ) : |smoothAbs a - smoothAbs b| ≤ |a - b| := by
  have hε : (0 : ℝ) < (1 / 1024 : ℝ) ^ 2 := by positivity
  have ha : 0 < a ^ 2 + (1 / 1024 : ℝ) ^ 2 := by positivity
  have hb : 0 < b ^ 2 + (1 / 1024 : ℝ) ^ 2 := by positivity
  have hcs_sq : (a * b + (1 / 1024 : ℝ) ^ 2) ^ 2 ≤
      (a ^ 2 + (1 / 1024 : ℝ) ^ 2) * (b ^ 2 + (1 / 1024 : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((a - b) * (1 / 1024 : ℝ))]
  have hprod : a * b + (1 / 1024 : ℝ) ^ 2 ≤ smoothAbs a * smoothAbs b := by
    have hmul : (smoothAbs a * smoothAbs b) ^ 2 =
        (a ^ 2 + (1 / 1024 : ℝ) ^ 2) * (b ^ 2 + (1 / 1024 : ℝ) ^ 2) := by
      rw [mul_pow, smoothAbs, smoothAbs, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    nlinarith [mul_nonneg (smoothAbs_pos a).le (smoothAbs_pos b).le]
  have hsq : (smoothAbs a - smoothAbs b) ^ 2 ≤ (a - b) ^ 2 := by
    have h1 : (smoothAbs a - smoothAbs b) ^ 2 =
        smoothAbs a ^ 2 + smoothAbs b ^ 2 - 2 * (smoothAbs a * smoothAbs b) := by ring
    rw [h1, smoothAbs, smoothAbs, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    nlinarith
  have habs_sq : |smoothAbs a - smoothAbs b| ^ 2 ≤ |a - b| ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (smoothAbs a - smoothAbs b), abs_nonneg (a - b)]

/-- `C^∞` corner-smoothed unit ramp approximating `min 1 (max 0 (8 * (s - 1/8)))`. -/
def rawSmoothRamp (s : ℝ) : ℝ :=
  4 * (smoothAbs (s - 1 / 8) - smoothAbs (s - 1 / 4) + 1 / 8)

lemma rawSmoothRamp_contDiff : ContDiff ℝ ∞ rawSmoothRamp := by
  unfold rawSmoothRamp
  exact contDiff_const.mul
    (((smoothAbs_contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (smoothAbs_contDiff.comp (contDiff_id.sub contDiff_const))).add contDiff_const)

lemma rawSmoothRamp_nonneg (s : ℝ) : 0 ≤ rawSmoothRamp s := by
  unfold rawSmoothRamp
  have h := abs_smoothAbs_sub_le (s - 1 / 8) (s - 1 / 4)
  have hdiff : |(s - 1 / 8) - (s - 1 / 4)| = 1 / 8 := by norm_num
  rw [hdiff, abs_le] at h
  linarith [h.1]

lemma rawSmoothRamp_le_one (s : ℝ) : rawSmoothRamp s ≤ 1 := by
  unfold rawSmoothRamp
  have h := abs_smoothAbs_sub_le (s - 1 / 8) (s - 1 / 4)
  have hdiff : |(s - 1 / 8) - (s - 1 / 4)| = 1 / 8 := by norm_num
  rw [hdiff, abs_le] at h
  linarith [h.2]

private lemma plRamp_eq_abs_diff (s : ℝ) :
    min (1 : ℝ) (max 0 (8 * (s - 1 / 8))) = 4 * (|s - 1 / 8| - |s - 1 / 4| + 1 / 8) := by
  by_cases h1 : s ≤ 1 / 8
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      max_eq_left (by linarith), min_eq_right zero_le_one]
    ring
  · by_cases h2 : s ≤ 1 / 4
    · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith),
        max_eq_right (by linarith), min_eq_left (by linarith)]
      ring

lemma abs_rawSmoothRamp_sub_plRamp (s : ℝ) :
    |rawSmoothRamp s - min (1 : ℝ) (max 0 (8 * (s - 1 / 8)))| ≤ 1 / 256 := by
  rw [rawSmoothRamp, plRamp_eq_abs_diff]
  have h1lo := abs_le_smoothAbs (s - 1 / 8)
  have h1hi := smoothAbs_le_abs_add (s - 1 / 8)
  have h2lo := abs_le_smoothAbs (s - 1 / 4)
  have h2hi := smoothAbs_le_abs_add (s - 1 / 4)
  rw [abs_le]
  constructor <;> linarith

private lemma plRamp_sub_le_of_le {a b : ℝ} (hab : a ≤ b) :
    0 ≤ min (1 : ℝ) (max 0 (8 * (b - 1 / 8))) - min (1 : ℝ) (max 0 (8 * (a - 1 / 8))) ∧
    min (1 : ℝ) (max 0 (8 * (b - 1 / 8))) - min (1 : ℝ) (max 0 (8 * (a - 1 / 8))) ≤ 8 * (b - a) := by
  constructor
  · have hmono : min (1 : ℝ) (max 0 (8 * (a - 1 / 8))) ≤ min (1 : ℝ) (max 0 (8 * (b - 1 / 8))) :=
      min_le_min_left 1 (max_le_max_left 0 (by linarith))
    linarith
  · by_cases ha : a ≤ 1 / 8
    · rw [max_eq_left (by linarith : 8 * (a - 1 / 8) ≤ 0), min_eq_right zero_le_one, sub_zero]
      by_cases hb : b ≤ 1 / 8
      · rw [max_eq_left (by linarith), min_eq_right zero_le_one]; linarith
      · have hle : min (1 : ℝ) (max 0 (8 * (b - 1 / 8))) ≤ 8 * (b - 1 / 8) :=
          (min_le_right _ _).trans (by rw [max_eq_right (by linarith)])
        linarith
    · by_cases ha2 : a ≤ 1 / 4
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 8 * (a - 1 / 8)),
          min_eq_right (by linarith : 8 * (a - 1 / 8) ≤ 1)]
        have hle : min (1 : ℝ) (max 0 (8 * (b - 1 / 8))) ≤ 8 * (b - 1 / 8) :=
          (min_le_right _ _).trans (by rw [max_eq_right (by linarith)])
        linarith
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 8 * (a - 1 / 8)),
          min_eq_left (by linarith : (1 : ℝ) ≤ 8 * (a - 1 / 8))]
        have hle : min (1 : ℝ) (max 0 (8 * (b - 1 / 8))) ≤ 1 := min_le_left _ _
        linarith

/-- Clamped `C^∞` unit ramp equal to `0` on `|t| ≤ 1/16`, `1` on `|t| ≥ 1/2`, and within
`3/256` of `min 1 (max 0 (8 * (|t| - 1/8)))` everywhere on `ℝ`. -/
def smoothRamp (t : ℝ) : ℝ :=
  let c0 := Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2))
  let c1 := Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))
  (1 - c1) * (c0 * rawSmoothRamp (smoothAbs t)) + c1

lemma smoothRamp_contDiff : ContDiff ℝ ∞ smoothRamp := by
  unfold smoothRamp
  have hc0 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))
  have hc1 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))
  have hr : ContDiff ℝ ∞ (fun t : ℝ => rawSmoothRamp (smoothAbs t)) :=
    rawSmoothRamp_contDiff.comp smoothAbs_contDiff
  exact ((contDiff_const.sub hc1).mul (hc0.mul hr)).add hc1

lemma smoothRamp_nonneg (t : ℝ) : 0 ≤ smoothRamp t := by
  unfold smoothRamp
  have hc0 := Real.smoothTransition.nonneg (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hc1 := Real.smoothTransition.nonneg (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))
  have hc1' := Real.smoothTransition.le_one (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))
  have hr := rawSmoothRamp_nonneg (smoothAbs t)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc1') (mul_nonneg hc0 hr)) hc1

lemma smoothRamp_le_one (t : ℝ) : smoothRamp t ≤ 1 := by
  unfold smoothRamp
  have hc0' := Real.smoothTransition.le_one (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hc1' := Real.smoothTransition.le_one (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))
  have hr0 := rawSmoothRamp_nonneg (smoothAbs t)
  have hr1 := rawSmoothRamp_le_one (smoothAbs t)
  have hcr : Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2)) * rawSmoothRamp (smoothAbs t) ≤ 1 := by
    calc Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2)) * rawSmoothRamp (smoothAbs t)
        ≤ 1 * 1 := mul_le_mul hc0' hr1 hr0 zero_le_one
      _ = 1 := mul_one 1
  nlinarith only [hc1', hcr]

lemma smoothRamp_eq_zero_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 16) : smoothRamp t = 0 := by
  unfold smoothRamp
  have htsq : t ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have hc0 : Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hc1 : Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [hc0, hc1]

lemma smoothRamp_eq_one_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : smoothRamp t = 1 := by
  unfold smoothRamp
  have htsq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have hc1 : Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [hc1]

lemma abs_smoothRamp_sub_plRamp (t : ℝ) :
    |smoothRamp t - min (1 : ℝ) (max 0 (8 * (|t| - 1 / 8)))| ≤ 3 / 256 := by
  have hr_approx : |rawSmoothRamp (smoothAbs t) - min (1 : ℝ) (max 0 (8 * (|t| - 1 / 8)))| ≤ 3 / 256 := by
    have h1 := abs_rawSmoothRamp_sub_plRamp (smoothAbs t)
    have h2 := plRamp_sub_le_of_le (abs_le_smoothAbs t)
    have h3 := smoothAbs_le_abs_add t
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hc0_nn := Real.smoothTransition.nonneg (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hc0_le := Real.smoothTransition.le_one (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hc1_nn := Real.smoothTransition.nonneg (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))
  have hc1_le := Real.smoothTransition.le_one (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))
  have hr_nn := rawSmoothRamp_nonneg (smoothAbs t)
  have hr_le := rawSmoothRamp_le_one (smoothAbs t)
  by_cases hlo : |t| ≤ 3 / 32
  · have htsq : t ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hc1 : Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hpl : min (1 : ℝ) (max 0 (8 * (|t| - 1 / 8))) = 0 := by
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [hpl, sub_zero] at hr_approx ⊢
    have hr_bound : rawSmoothRamp (smoothAbs t) ≤ 3 / 256 := (abs_le.mp hr_approx).2
    have hsr : smoothRamp t =
        Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2)) * rawSmoothRamp (smoothAbs t) := by
      unfold smoothRamp; simp [hc1]
    rw [hsr, abs_of_nonneg (mul_nonneg hc0_nn hr_nn)]
    nlinarith
  · push Not at hlo
    have htsq_lo : (3 / 32 : ℝ) ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hc0 : Real.smoothTransition (256 * (t ^ 2 - (1 / 16 : ℝ) ^ 2)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    by_cases hhi : |t| ≤ 3 / 8
    · have htsq_hi : t ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      have hc1 : Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have hsr : smoothRamp t = rawSmoothRamp (smoothAbs t) := by
        unfold smoothRamp; simp [hc0, hc1]
      rw [hsr]
      exact hr_approx
    · push Not at hhi
      have hpl : min (1 : ℝ) (max 0 (8 * (|t| - 1 / 8))) = 1 := by
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hpl] at hr_approx ⊢
      have hr_lo : 1 - 3 / 256 ≤ rawSmoothRamp (smoothAbs t) := by linarith [(abs_le.mp hr_approx).1]
      have hsr : smoothRamp t - 1 =
          -(1 - Real.smoothTransition (16 * (t ^ 2 - (3 / 8 : ℝ) ^ 2))) *
            (1 - rawSmoothRamp (smoothAbs t)) := by
        unfold smoothRamp; simp [hc0]; ring
      rw [hsr, abs_le]
      constructor <;> nlinarith

/-- **`C^∞` Smooth Twisted Height Profile (`smoothTwistedHeight`)**:
Equals `3/2` on `|t| ≤ 1/16`, `-1` on `|t| ≥ 1/2`, stays in `[-1, 3/2]`, and stays strictly within
`15/512 < 1/16` of the piecewise-linear `twistedHeightThin` everywhere on `ℝ`. -/
def smoothTwistedHeight (t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) * smoothRamp t

theorem smoothTwistedHeight_contDiff : ContDiff ℝ ∞ smoothTwistedHeight := by
  unfold smoothTwistedHeight
  exact contDiff_const.sub (contDiff_const.mul smoothRamp_contDiff)

theorem smoothTwistedHeight_eq_three_halves {t : ℝ} (ht : |t| ≤ 1 / 16) :
    smoothTwistedHeight t = 3 / 2 := by
  unfold smoothTwistedHeight
  rw [smoothRamp_eq_zero_of_abs_le ht]
  ring

theorem smoothTwistedHeight_eq_neg_one {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    smoothTwistedHeight t = -1 := by
  unfold smoothTwistedHeight
  rw [smoothRamp_eq_one_of_abs_ge ht]
  ring

theorem smoothTwistedHeight_ge_neg_one (t : ℝ) : -1 ≤ smoothTwistedHeight t := by
  unfold smoothTwistedHeight
  linarith [smoothRamp_le_one t]

theorem smoothTwistedHeight_le_three_halves (t : ℝ) : smoothTwistedHeight t ≤ 3 / 2 := by
  unfold smoothTwistedHeight
  linarith [smoothRamp_nonneg t]

theorem smoothTwistedHeight_approx_twistedHeightThin_sharp (t : ℝ) :
    |smoothTwistedHeight t - twistedHeightThin t| ≤ 15 / 512 := by
  have hdiff : smoothTwistedHeight t - twistedHeightThin t =
      -(5 / 2) * (smoothRamp t - min (1 : ℝ) (max 0 (8 * (|t| - 1 / 8)))) := by
    unfold smoothTwistedHeight twistedHeightThin
    ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  have h := abs_smoothRamp_sub_plRamp t
  linarith

theorem smoothTwistedHeight_approx_twistedHeightThin (t : ℝ) :
    |smoothTwistedHeight t - twistedHeightThin t| < 1 / 16 := by
  linarith [smoothTwistedHeight_approx_twistedHeightThin_sharp t]

end SmoothTwistedHeight

/-! ## Section 2: Explicit Smooth Embedded Framed 2-Sphere `modelMeridianClosureSphere` -/

section ModelMeridianClosureSphere

/-- Smooth blending weight `α(t) = smoothTransition(4t)`: `0` on `t ≤ 0`, `1` on `t ≥ 1/4`. -/
def meridianAlpha (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t)

/-- Smooth downward ramp `γ(t) = (5/2) (1/2 - t) smoothTransition(8 (1/2 - t))`:
`0` on `t ≥ 1/2`, linear `5/4 - (5/2) t` on `t ≤ 3/8`, strictly decreasing on `t < 1/2`. -/
def meridianGamma (t : ℝ) : ℝ :=
  (5 / 2) * (1 / 2 - t) * Real.smoothTransition (8 * (1 / 2 - t))

/-- Vertical coordinate `y₂(x₀, t) = α(t) (smoothTwistedHeight x₀ + 1) - 1 - γ(t)` of the
meridian closure 2-sphere inside `{y₁ = 0}`. -/
def meridianY2 (x0 t : ℝ) : ℝ :=
  meridianAlpha t * (smoothTwistedHeight x0 + 1) - 1 - meridianGamma t

/-- Fixed normal framing thickness `1/64` of `modelMeridianClosureSphere`. -/
def meridianFrameRadius : ℝ := 1 / 64

/-- Explicit global `C^∞` framed map `Euc 3 × Euc 2 → Euc 4` of the meridian closure sphere.
Restricts on `SphereS2 × ClosedD2` to a global smooth embedding into `Metric.ball 0 (29/5) ⊂ Metric.ball 0 6`. -/
def modelMeridianExt (p : Euc 3 × Euc 2) : Euc 4 :=
  let w := p.1
  let v := p.2
  let x0 := (5 + meridianFrameRadius * v 1) * w 0
  mkEuc4 x0 (meridianFrameRadius * v 0)
    (meridianY2 x0 (w 2) + meridianFrameRadius * v 1 * w 2)
    ((5 + meridianFrameRadius * v 1) * w 1)

private lemma meridianAlpha_contDiff : ContDiff ℝ ∞ meridianAlpha :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private lemma meridianGamma_contDiff : ContDiff ℝ ∞ meridianGamma :=
  (contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma meridianAlpha_nonneg (t : ℝ) : 0 ≤ meridianAlpha t :=
  Real.smoothTransition.nonneg (4 * t)

private lemma meridianAlpha_le_one (t : ℝ) : meridianAlpha t ≤ 1 :=
  Real.smoothTransition.le_one (4 * t)

private lemma meridianAlpha_monotone : Monotone meridianAlpha := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

private lemma meridianAlpha_eq_zero {t : ℝ} (ht : t ≤ 0) : meridianAlpha t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma meridianAlpha_eq_one {t : ℝ} (ht : 1 / 4 ≤ t) : meridianAlpha t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma meridianGamma_eq_zero {t : ℝ} (ht : 1 / 2 ≤ t) : meridianGamma t = 0 := by
  unfold meridianGamma
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma meridianGamma_eq_linear {t : ℝ} (ht : t ≤ 3 / 8) :
    meridianGamma t = 5 / 4 - (5 / 2) * t := by
  unfold meridianGamma
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private lemma meridianGamma_nonneg (t : ℝ) : 0 ≤ meridianGamma t := by
  by_cases ht : 1 / 2 ≤ t
  · rw [meridianGamma_eq_zero ht]
  · unfold meridianGamma
    have h1 : 0 ≤ (5 / 2 : ℝ) * (1 / 2 - t) := by linarith
    exact mul_nonneg h1 (Real.smoothTransition.nonneg _)

private lemma meridianGamma_antitone : Antitone meridianGamma := by
  intro a b hab
  by_cases hb : 1 / 2 ≤ b
  · rw [meridianGamma_eq_zero hb]
    exact meridianGamma_nonneg a
  · push Not at hb
    unfold meridianGamma
    have h1 : 0 ≤ (5 / 2 : ℝ) * (1 / 2 - b) := by linarith
    have h2 : (5 / 2 : ℝ) * (1 / 2 - b) ≤ (5 / 2 : ℝ) * (1 / 2 - a) := by linarith
    have h3 : Real.smoothTransition (8 * (1 / 2 - b)) ≤ Real.smoothTransition (8 * (1 / 2 - a)) :=
      Real.smoothTransition.monotone (by linarith)
    exact mul_le_mul h2 h3 (Real.smoothTransition.nonneg _) (by linarith)

private lemma meridianGamma_sub_ge {a b : ℝ} (ha : a ≤ 3 / 8) (hab : a ≤ b) :
    (5 / 2 : ℝ) * (min (3 / 8) b - a) ≤ meridianGamma a - meridianGamma b := by
  by_cases hb : b ≤ 3 / 8
  · rw [min_eq_right hb, meridianGamma_eq_linear ha, meridianGamma_eq_linear hb]
    linarith
  · push Not at hb
    rw [min_eq_left hb.le]
    have hanti : meridianGamma b ≤ meridianGamma (3 / 8) := meridianGamma_antitone hb.le
    rw [meridianGamma_eq_linear ha, meridianGamma_eq_linear le_rfl] at hanti ⊢
    linarith

private lemma meridianGamma_strictAntiOn : StrictAntiOn meridianGamma (Set.Iic (1 / 2)) := by
  intro a ha b hb hab
  change b ≤ 1 / 2 at hb
  by_cases hb' : b = 1 / 2
  · rw [hb', meridianGamma_eq_zero le_rfl]
    unfold meridianGamma
    have hpos1 : 0 < (5 / 2 : ℝ) * (1 / 2 - a) := by linarith
    have hpos2 : 0 < Real.smoothTransition (8 * (1 / 2 - a)) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    exact mul_pos hpos1 hpos2
  · have hlt : b < 1 / 2 := lt_of_le_of_ne hb hb'
    unfold meridianGamma
    have h1 : (5 / 2 : ℝ) * (1 / 2 - b) < (5 / 2 : ℝ) * (1 / 2 - a) := by linarith
    have h2 : Real.smoothTransition (8 * (1 / 2 - b)) ≤ Real.smoothTransition (8 * (1 / 2 - a)) :=
      Real.smoothTransition.monotone (by linarith)
    have hpos : 0 < Real.smoothTransition (8 * (1 / 2 - b)) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have hpos_a : 0 < (5 / 2 : ℝ) * (1 / 2 - a) := by linarith
    calc (5 / 2 : ℝ) * (1 / 2 - b) * Real.smoothTransition (8 * (1 / 2 - b))
        < (5 / 2 : ℝ) * (1 / 2 - a) * Real.smoothTransition (8 * (1 / 2 - b)) :=
          mul_lt_mul_of_pos_right h1 hpos
      _ ≤ (5 / 2 : ℝ) * (1 / 2 - a) * Real.smoothTransition (8 * (1 / 2 - a)) :=
          mul_le_mul_of_nonneg_left h2 hpos_a.le

private lemma meridianY2_monotone_t (x0 : ℝ) : Monotone (meridianY2 x0) := by
  intro a b hab
  unfold meridianY2
  have hz : 0 ≤ smoothTwistedHeight x0 + 1 := by linarith [smoothTwistedHeight_ge_neg_one x0]
  have h1 : meridianAlpha a * (smoothTwistedHeight x0 + 1) ≤
      meridianAlpha b * (smoothTwistedHeight x0 + 1) :=
    mul_le_mul_of_nonneg_right (meridianAlpha_monotone hab) hz
  have h2 : meridianGamma b ≤ meridianGamma a := meridianGamma_antitone hab
  linarith

private lemma meridianY2_sub_ge {x0 a b : ℝ} (ha : a ≤ 3 / 8) (hab : a ≤ b) :
    (5 / 2 : ℝ) * (min (3 / 8) b - a) ≤ meridianY2 x0 b - meridianY2 x0 a := by
  unfold meridianY2
  have hz : 0 ≤ smoothTwistedHeight x0 + 1 := by linarith [smoothTwistedHeight_ge_neg_one x0]
  have h1 : meridianAlpha a * (smoothTwistedHeight x0 + 1) ≤
      meridianAlpha b * (smoothTwistedHeight x0 + 1) :=
    mul_le_mul_of_nonneg_right (meridianAlpha_monotone hab) hz
  have h2 := meridianGamma_sub_ge ha hab
  linarith

private lemma meridianY2_eq_smoothTwistedHeight {x0 t : ℝ} (ht : 1 / 2 ≤ t) :
    meridianY2 x0 t = smoothTwistedHeight x0 := by
  unfold meridianY2
  rw [meridianAlpha_eq_one (by linarith), meridianGamma_eq_zero ht]
  ring

private lemma meridianY2_le_smoothTwistedHeight (x0 t : ℝ) :
    meridianY2 x0 t ≤ smoothTwistedHeight x0 := by
  unfold meridianY2
  have hz : 0 ≤ smoothTwistedHeight x0 + 1 := by linarith [smoothTwistedHeight_ge_neg_one x0]
  have h1 : meridianAlpha t * (smoothTwistedHeight x0 + 1) ≤ 1 * (smoothTwistedHeight x0 + 1) :=
    mul_le_mul_of_nonneg_right (meridianAlpha_le_one t) hz
  linarith [meridianGamma_nonneg t]

private lemma meridianY2_eq_linear_neg {x0 t : ℝ} (ht : t ≤ 0) :
    meridianY2 x0 t = -(9 / 4 : ℝ) + (5 / 2) * t := by
  unfold meridianY2
  rw [meridianAlpha_eq_zero ht, meridianGamma_eq_linear (by linarith)]
  ring

private lemma meridianY2_eq_planeB_zone {x0 t : ℝ} (hx0 : |x0| ≤ 1 / 16)
    (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 8) :
    meridianY2 x0 t = 1 / 4 + (5 / 2) * t := by
  unfold meridianY2
  rw [meridianAlpha_eq_one ht1, smoothTwistedHeight_eq_three_halves hx0,
    meridianGamma_eq_linear ht2]
  ring

private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hm : Monotone f)
    (hd : Differentiable ℝ f) (t : ℝ) : 0 ≤ deriv f t := by
  have hhas : HasDerivAt f (deriv f t) t := (hd t).hasDerivAt
  have htend : Filter.Tendsto (fun h : ℝ => (f (t + h) - f t) / h) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv f t)) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hhas
    exact (h1.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => by
        simp [smul_eq_mul, inv_mul_eq_div])
  exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) =>
    div_nonneg (sub_nonneg.mpr (hm (by linarith))) hh.le)

private lemma deriv_meridianY2_snd_nonneg (x0 t : ℝ) : 0 ≤ deriv (meridianY2 x0) t :=
  deriv_nonneg_of_monotone (meridianY2_monotone_t x0)
    ((meridianAlpha_contDiff.mul contDiff_const |>.sub contDiff_const |>.sub meridianGamma_contDiff).differentiable
      (by simp)) t

private lemma deriv_meridianY2_snd_ge_five_halves {x0 t : ℝ} (ht : t < 3 / 8) :
    (5 / 2 : ℝ) ≤ deriv (meridianY2 x0) t := by
  have hαd : DifferentiableAt ℝ meridianAlpha t := (meridianAlpha_contDiff.differentiable (by simp)) t
  have hαnn : 0 ≤ deriv meridianAlpha t :=
    deriv_nonneg_of_monotone meridianAlpha_monotone (meridianAlpha_contDiff.differentiable (by simp)) t
  have hγev : meridianGamma =ᶠ[𝓝 t] fun s : ℝ => 5 / 4 - (5 / 2) * s := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact meridianGamma_eq_linear hs.le
  have hγd : HasDerivAt meridianGamma (-(5 / 2 : ℝ)) t := by
    have hlin : HasDerivAt (fun s : ℝ => (5 / 4 : ℝ) - (5 / 2) * s) (-(5 / 2 : ℝ)) t := by
      simpa using (hasDerivAt_const t (5 / 4 : ℝ)).sub ((hasDerivAt_id t).const_mul (5 / 2 : ℝ))
    exact hlin.congr_of_eventuallyEq hγev
  have hy : HasDerivAt (meridianY2 x0)
      (deriv meridianAlpha t * (smoothTwistedHeight x0 + 1) - -(5 / 2 : ℝ)) t := by
    unfold meridianY2
    exact (((hαd.hasDerivAt.mul_const _).sub (hasDerivAt_const t (1 : ℝ))).sub hγd) |> fun h => by
      simpa using h
  rw [hy.deriv]
  have hz : 0 ≤ smoothTwistedHeight x0 + 1 := by linarith [smoothTwistedHeight_ge_neg_one x0]
  nlinarith

theorem modelMeridianExt_contDiff : ContDiff ℝ ∞ modelMeridianExt := by
  unfold modelMeridianExt
  have hw (i : Fin 3) : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hv (i : Fin 2) : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hrad : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => 5 + meridianFrameRadius * p.2 1) :=
    contDiff_const.add (contDiff_const.mul (hv 1))
  have hx0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (5 + meridianFrameRadius * p.2 1) * p.1 0) :=
    hrad.mul (hw 0)
  have hy1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => meridianFrameRadius * p.2 0) :=
    contDiff_const.mul (hv 0)
  have hy2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      meridianY2 ((5 + meridianFrameRadius * p.2 1) * p.1 0) (p.1 2) +
        meridianFrameRadius * p.2 1 * p.1 2) := by
    unfold meridianY2
    exact (((meridianAlpha_contDiff.comp (hw 2)).mul
      ((smoothTwistedHeight_contDiff.comp hx0).add contDiff_const)).sub contDiff_const |>.sub
        (meridianGamma_contDiff.comp (hw 2))).add ((contDiff_const.mul (hv 1)).mul (hw 2))
  have hy3 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (5 + meridianFrameRadius * p.2 1) * p.1 1) :=
    hrad.mul (hw 1)
  exact contDiff_mkEuc4 hx0 hy1 hy2 hy3

private lemma sphereS2_coords_sq (w : SphereS2) :
    w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
  have h : ‖(w : Euc 3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma closedD2_abs_le_one (v : ClosedD2) (i : Fin 2) : |v.1 i| ≤ 1 := by
  have h1 : ‖v.1 i‖ ≤ ‖v.1‖ := PiLp.norm_apply_le v.1 i
  have h2 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2

/-- Global injectivity of `modelMeridianExt` on the ENTIRE framed product `SphereS2 × ClosedD2`! -/
theorem modelMeridianExt_injective_on_product :
    Function.Injective (fun p : SphereS2 × ClosedD2 => modelMeridianExt (p.1.1, p.2.1)) := by
  rintro ⟨w, v⟩ ⟨w', v'⟩ hEq
  have h0 := congrArg (fun z : Euc 4 => z 0) hEq
  have h1 := congrArg (fun z : Euc 4 => z 1) hEq
  have h2 := congrArg (fun z : Euc 4 => z 2) hEq
  have h3 := congrArg (fun z : Euc 4 => z 3) hEq
  simp only [modelMeridianExt, mkEuc4_zero, mkEuc4_one, mkEuc4_two, mkEuc4_three] at h0 h1 h2 h3
  have hv0 : v.1 0 = v'.1 0 := by
    unfold meridianFrameRadius at h1; linarith
  have hwsq := sphereS2_coords_sq w
  have hwsq' := sphereS2_coords_sq w'
  have hv1b : |v.1 1| ≤ 1 := closedD2_abs_le_one v 1
  have hv1b' : |v'.1 1| ≤ 1 := closedD2_abs_le_one v' 1
  set r : ℝ := 5 + meridianFrameRadius * v.1 1
  set r' : ℝ := 5 + meridianFrameRadius * v'.1 1
  have hr_lo : 5 - 1 / 64 ≤ r := by
    simp only [r, meridianFrameRadius]; linarith [(abs_le.mp hv1b).1]
  have hr_hi : r ≤ 5 + 1 / 64 := by
    simp only [r, meridianFrameRadius]; linarith [(abs_le.mp hv1b).2]
  have hr'_lo : 5 - 1 / 64 ≤ r' := by
    simp only [r', meridianFrameRadius]; linarith [(abs_le.mp hv1b').1]
  have hr'_hi : r' ≤ 5 + 1 / 64 := by
    simp only [r', meridianFrameRadius]; linarith [(abs_le.mp hv1b').2]
  have hrad_eq : r ^ 2 * (1 - w.1 2 ^ 2) = r' ^ 2 * (1 - w'.1 2 ^ 2) := by
    have h03 : (r * w.1 0) ^ 2 + (r * w.1 1) ^ 2 = (r' * w'.1 0) ^ 2 + (r' * w'.1 1) ^ 2 := by
      rw [h0, h3]
    have hL : (r * w.1 0) ^ 2 + (r * w.1 1) ^ 2 = r ^ 2 * (1 - w.1 2 ^ 2) := by nlinarith only [hwsq]
    have hR : (r' * w'.1 0) ^ 2 + (r' * w'.1 1) ^ 2 = r' ^ 2 * (1 - w'.1 2 ^ 2) := by nlinarith only [hwsq']
    linarith only [h03, hL, hR]
  have hy2_eq : meridianY2 (r * w.1 0) (w.1 2) + (r - 5) * w.1 2 =
      meridianY2 (r * w.1 0) (w'.1 2) + (r' - 5) * w'.1 2 := by
    have htmp : r - 5 = meridianFrameRadius * v.1 1 := by simp [r]
    have htmp' : r' - 5 = meridianFrameRadius * v'.1 1 := by simp [r']
    rw [htmp, htmp']
    simpa only [r, r', h0] using h2
  -- First prove `r = r'` by ruling out `r < r'` (and symmetrically `r' < r`).
  have hnot_lt : ∀ (a b : SphereS2) (ra rb x0 : ℝ),
      5 - 1 / 64 ≤ ra → ra ≤ 5 + 1 / 64 →
      5 - 1 / 64 ≤ rb → rb ≤ 5 + 1 / 64 →
      ra < rb →
      ra ^ 2 * (1 - a.1 2 ^ 2) = rb ^ 2 * (1 - b.1 2 ^ 2) →
      meridianY2 x0 (a.1 2) + (ra - 5) * a.1 2 =
        meridianY2 x0 (b.1 2) + (rb - 5) * b.1 2 → False := by
    intro a b ra rb x0 hra_lo hra_hi hrb_lo hrb_hi hlt hreq hy
    have ha_sq : a.1 2 ^ 2 ≤ 1 := by
      nlinarith only [sphereS2_coords_sq a, sq_nonneg (a.1 0), sq_nonneg (a.1 1)]
    have hb_sq : b.1 2 ^ 2 ≤ 1 := by
      nlinarith only [sphereS2_coords_sq b, sq_nonneg (b.1 0), sq_nonneg (b.1 1)]
    have ha_abs : |a.1 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [ha_sq]
    have hb_abs : |b.1 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hb_sq]
    have hsq_le : a.1 2 ^ 2 ≤ b.1 2 ^ 2 := by
      have hrb_sq : ra ^ 2 < rb ^ 2 := by nlinarith only [hra_lo, hlt]
      nlinarith only [hreq, hrb_sq, ha_sq, hb_sq, hra_lo, hrb_lo]
    have hdiff_sq : rb ^ 2 * (b.1 2 ^ 2 - a.1 2 ^ 2) = (rb ^ 2 - ra ^ 2) * (1 - a.1 2 ^ 2) := by
      linarith only [hreq]
    have hfr_bound : |(rb - 5) * b.1 2 - (ra - 5) * a.1 2| ≤ 1 / 32 := by
      have h1 : |(rb - 5) * b.1 2| ≤ 1 / 64 := by
        rw [abs_mul]
        have hrb5 : |rb - 5| ≤ 1 / 64 := abs_le.mpr ⟨by linarith only [hrb_lo], by linarith only [hrb_hi]⟩
        calc |rb - 5| * |b.1 2| ≤ (1 / 64) * 1 := mul_le_mul hrb5 hb_abs (abs_nonneg _) (by norm_num)
          _ = 1 / 64 := mul_one _
      have h2 : |(ra - 5) * a.1 2| ≤ 1 / 64 := by
        rw [abs_mul]
        have hra5 : |ra - 5| ≤ 1 / 64 := abs_le.mpr ⟨by linarith only [hra_lo], by linarith only [hra_hi]⟩
        calc |ra - 5| * |a.1 2| ≤ (1 / 64) * 1 := mul_le_mul hra5 ha_abs (abs_nonneg _) (by norm_num)
          _ = 1 / 64 := mul_one _
      have htri := abs_sub ((rb - 5) * b.1 2) ((ra - 5) * a.1 2)
      linarith only [htri, h1, h2]
    by_cases hb0 : 0 ≤ b.1 2
    · have hab : a.1 2 ≤ b.1 2 := by nlinarith only [hsq_le, hb0]
      by_cases hb_hi : 1 / 4 ≤ b.1 2
      · by_cases ha0 : 0 ≤ a.1 2
        · have hm : meridianY2 x0 (a.1 2) ≤ meridianY2 x0 (b.1 2) := meridianY2_monotone_t x0 hab
          have hsub_le : b.1 2 - a.1 2 ≤ 2 * (rb - ra) := by
            have h1 : (rb ^ 2 - ra ^ 2) * (1 - a.1 2 ^ 2) ≤ (rb ^ 2 - ra ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a.1 2)]) (by nlinarith only [hra_lo, hlt])
            have h2 : rb ^ 2 * ((b.1 2 - a.1 2) * (b.1 2 + a.1 2)) ≤ (rb - ra) * (rb + ra) := by
              nlinarith only [hdiff_sq, h1]
            have h3 : 20 * ((b.1 2 - a.1 2) * (1 / 4)) ≤ rb ^ 2 * ((b.1 2 - a.1 2) * (b.1 2 + a.1 2)) := by
              have hrb20 : (20 : ℝ) ≤ rb ^ 2 := by nlinarith only [hrb_lo]
              have hprod : (b.1 2 - a.1 2) * (1 / 4) ≤ (b.1 2 - a.1 2) * (b.1 2 + a.1 2) :=
                mul_le_mul_of_nonneg_left (by linarith only [hb_hi, ha0]) (by linarith only [hab])
              nlinarith only [hrb20, hprod, hab]
            nlinarith only [h2, h3, hra_hi, hrb_hi, hlt]
          have hpos : 0 < (rb - 5) * b.1 2 - (ra - 5) * a.1 2 := by
            have heq : (rb - 5) * b.1 2 - (ra - 5) * a.1 2 =
                (rb - ra) * b.1 2 + (ra - 5) * (b.1 2 - a.1 2) := by ring
            rw [heq]
            nlinarith only [hb_hi, hsub_le, hra_lo, hlt, hab]
          linarith only [hy, hm, hpos]
        · push Not at ha0
          have hm := meridianY2_sub_ge (x0 := x0) (by linarith only [ha0] : a.1 2 ≤ 3 / 8) hab
          have hmin : (1 / 4 : ℝ) ≤ min (3 / 8) (b.1 2) := le_min (by norm_num) hb_hi
          have hgap : (5 / 8 : ℝ) ≤ meridianY2 x0 (b.1 2) - meridianY2 x0 (a.1 2) := by linarith only [hm, hmin, ha0]
          linarith only [hy, hgap, (abs_le.mp hfr_bound).1, (abs_le.mp hfr_bound).2]
      · push Not at hb_hi
        have hm := meridianY2_sub_ge (x0 := x0) (by linarith only [hab, hb_hi] : a.1 2 ≤ 3 / 8) hab
        rw [min_eq_right (by linarith only [hb_hi] : b.1 2 ≤ 3 / 8)] at hm
        have hstrict : a.1 2 < b.1 2 ∨ 0 < b.1 2 := by
          by_contra h
          push Not at h
          have hb_zero : b.1 2 = 0 := le_antisymm h.2 hb0
          have ha_zero : a.1 2 = 0 := by nlinarith only [hsq_le, hb_zero]
          rw [ha_zero, hb_zero] at hreq
          nlinarith only [hreq, hra_lo, hlt]
        have heq : (rb - 5) * b.1 2 - (ra - 5) * a.1 2 =
            (rb - ra) * b.1 2 + (ra - 5) * (b.1 2 - a.1 2) := by ring
        rcases hstrict with hlt_ab | hb_pos
        · nlinarith only [hy, hm, heq, hra_lo, hlt, hb0, hlt_ab]
        · nlinarith only [hy, hm, heq, hra_lo, hlt, hb_pos, hab]
    · push Not at hb0
      have hba : b.1 2 ≤ a.1 2 := by nlinarith only [hsq_le, hb0]
      by_cases ha_hi : 1 / 4 ≤ a.1 2
      · have hm := meridianY2_sub_ge (x0 := x0) (by linarith only [hb0] : b.1 2 ≤ 3 / 8) hba
        have hmin : (1 / 4 : ℝ) ≤ min (3 / 8) (a.1 2) := le_min (by norm_num) ha_hi
        have hgap : (5 / 8 : ℝ) ≤ meridianY2 x0 (a.1 2) - meridianY2 x0 (b.1 2) := by linarith only [hm, hmin, hb0]
        linarith only [hy, hgap, (abs_le.mp hfr_bound).1, (abs_le.mp hfr_bound).2]
      · push Not at ha_hi
        have hm := meridianY2_sub_ge (x0 := x0) (by linarith only [hb0] : b.1 2 ≤ 3 / 8) hba
        rw [min_eq_right (by linarith only [ha_hi] : a.1 2 ≤ 3 / 8)] at hm
        have heq : (rb - 5) * b.1 2 - (ra - 5) * a.1 2 =
            (rb - ra) * b.1 2 - (ra - 5) * (a.1 2 - b.1 2) := by ring
        nlinarith only [hy, hm, heq, hra_hi, hlt, hb0, hba]
  have hr_eq : r = r' := by
    rcases lt_trichotomy r r' with hlt | heq | hgt
    · exact False.elim (hnot_lt w w' r r' (r * w.1 0) hr_lo hr_hi hr'_lo hr'_hi hlt hrad_eq hy2_eq)
    · exact heq
    · exact False.elim (hnot_lt w' w r' r (r * w.1 0) hr'_lo hr'_hi hr_lo hr_hi hgt hrad_eq.symm hy2_eq.symm)
  have hv1 : v.1 1 = v'.1 1 := by
    simp only [r, r', meridianFrameRadius] at hr_eq
    linarith only [hr_eq]
  have hv_eq : v = v' := by
    apply Subtype.ext; ext i; fin_cases i
    · exact hv0
    · exact hv1
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hw0 : w.1 0 = w'.1 0 := mul_left_cancel₀ hr_pos.ne' (by simpa [r, r', hr_eq] using h0)
  have hw1 : w.1 1 = w'.1 1 := mul_left_cancel₀ hr_pos.ne' (by simpa [r, r', hr_eq] using h3)
  have hw2_sq : w.1 2 ^ 2 = w'.1 2 ^ 2 := by nlinarith only [hwsq, hwsq', hw0, hw1]
  have hw2 : w.1 2 = w'.1 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2_sq with hpos | hneg
    · exact hpos
    · by_cases hzero : w.1 2 = 0
      · rw [hzero, neg_zero] at hneg; exact hzero.trans hneg
      · exfalso
        rw [hr_eq] at hy2_eq
        rcases lt_or_gt_of_ne hzero with hw2_neg | hw2_pos
        · have hw2'_pos : 0 < w'.1 2 := by linarith only [hneg, hw2_neg]
          have hm := meridianY2_sub_ge (x0 := r * w.1 0) (by linarith only [hw2_neg] : w.1 2 ≤ 3 / 8)
            (by linarith only [hw2_neg, hw2'_pos])
          have hmin : w'.1 2 ≤ min (3 / 8) (w'.1 2) - w.1 2 := by
            rcases le_or_gt (w'.1 2) (3 / 8) with hle | hgt
            · rw [min_eq_right hle]; linarith only [hneg, hw2'_pos]
            · rw [min_eq_left hgt.le]; linarith only [hneg, hw2'_pos]
          nlinarith only [hy2_eq, hm, hmin, hr_lo, hr_hi, hw2'_pos, hneg]
        · have hw2'_neg : w'.1 2 < 0 := by linarith only [hneg, hw2_pos]
          have hm := meridianY2_sub_ge (x0 := r * w.1 0) (by linarith only [hw2'_neg] : w'.1 2 ≤ 3 / 8)
            (by linarith only [hw2_pos, hw2'_neg])
          have hmin : w.1 2 ≤ min (3 / 8) (w.1 2) - w'.1 2 := by
            rcases le_or_gt (w.1 2) (3 / 8) with hle | hgt
            · rw [min_eq_right hle]; linarith only [hneg, hw2_pos]
            · rw [min_eq_left hgt.le]; linarith only [hneg, hw2_pos]
          nlinarith only [hy2_eq, hm, hmin, hr_lo, hr_hi, hw2_pos, hneg]
  have hw_eq : w = w' := by
    apply Subtype.ext; ext i; fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
  exact Prod.ext hw_eq hv_eq

/-- Smooth inverse stereographic projection from the north pole on `{1 - y 2 ≠ 0}`, left inverse
to `sphereS2HemisphereMinusOriented`. -/
private def sphereUMinusVec (y : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]

private lemma sphereUMinusVec_contDiffOn :
    ContDiffOn ℝ ∞ sphereUMinusVec {y : Euc 3 | 1 - y 2 ≠ 0} := by
  have hy0 : ContDiffOn ℝ ∞ (fun y : Euc 3 => y 0) {y : Euc 3 | 1 - y 2 ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hy1 : ContDiffOn ℝ ∞ (fun y : Euc 3 => y 1) {y : Euc 3 | 1 - y 2 ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun y : Euc 3 => 1 - y 2) {y : Euc 3 | 1 - y 2 ≠ 0} :=
    contDiffOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k => ?_)
  fin_cases k
  · exact hy0.div hden fun y hy => hy
  · exact (hy1.div hden fun y hy => hy).neg

private lemma sphereUMinusVec_hemisphereMinusOriented (u : Euc 2) :
    sphereUMinusVec (sphereS2HemisphereMinusOriented u) = u := by
  have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  have h1sub : 1 - (sphereS2HemisphereMinusOriented u) 2 = 2 / (1 + u 0 ^ 2 + u 1 ^ 2) := by
    simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, neg_sq]
    field_simp [hd.ne']
    ring
  ext i
  fin_cases i
  · change (sphereS2HemisphereMinusOriented u) 0 / (1 - (sphereS2HemisphereMinusOriented u) 2) = u 0
    rw [h1sub]
    simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    field_simp [hd.ne']
  · change -((sphereS2HemisphereMinusOriented u) 1 / (1 - (sphereS2HemisphereMinusOriented u) 2)) = u 1
    rw [h1sub]
    simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    field_simp [hd.ne']
    ring

private lemma sphereLocalParam4D_contDiff (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · apply contDiff_sphereS2HemisphereMinus.comp
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma sphereLocalParam4D_at_coord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  have h := sphereS2_coords_sq x
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hx
  · have hd : 0 < 1 + x.1 2 := by linarith
    have hden : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 =
        2 / (1 + x.1 2) := by
      field_simp [hd.ne']; nlinarith
    ext i
    fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom] <;> rw [hden]
    all_goals field_simp [hd.ne']
    all_goals nlinarith
  · have hd : 0 < 1 - x.1 2 := by linarith
    have hden : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 =
        2 / (1 - x.1 2) := by
      field_simp [hd.ne']; nlinarith
    ext i
    fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom] <;> rw [hden]
    all_goals field_simp [hd.ne']
    all_goals nlinarith

private lemma sphereLocalParam4D_norm_sq (x : SphereS2) (u : Euc 2) :
    inner ℝ (sphereLocalParam4D x u) (sphereLocalParam4D x u) = (1 : ℝ) := by
  have hmem : sphereLocalParam4D x u ∈ SphereS2 := by
    unfold sphereLocalParam4D
    split_ifs
    · exact sphereS2HemispherePlus_mem_sphere u
    · exact sphereS2HemisphereMinus_mem_sphere _
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hmem, one_pow]

private lemma sphereLocalParam4D_fderiv_orthog (x : SphereS2) (du : Euc 2) :
    let dw := fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x) du
    x.1 0 * dw 0 + x.1 1 * dw 1 + x.1 2 * dw 2 = 0 := by
  intro dw
  set ψ := sphereLocalParam4D x
  set u₀ := sphereLocalCoord4D x
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ u₀) u₀ :=
    ((sphereLocalParam4D_contDiff x).differentiable (by simp) u₀).hasFDerivAt
  have hnorm : HasFDerivAt (fun u => inner ℝ (ψ u) (ψ u))
      ((innerSL ℝ (ψ u₀)).comp (fderiv ℝ ψ u₀) +
        (innerSL ℝ (ψ u₀)).flip.comp (fderiv ℝ ψ u₀)) u₀ := by
    simpa using hψd.inner ℝ hψd
  have hconst : HasFDerivAt (fun u : Euc 2 => inner ℝ (ψ u) (ψ u)) 0 u₀ := by
    have hfun : (fun u : Euc 2 => inner ℝ (ψ u) (ψ u)) = fun _ => (1 : ℝ) :=
      funext (sphereLocalParam4D_norm_sq x)
    rw [hfun]
    exact hasFDerivAt_const (1 : ℝ) u₀
  have huniq := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L du) (hnorm.unique hconst)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, innerSL_apply_apply, ContinuousLinearMap.flip_apply] at huniq
  have hsym : inner ℝ (ψ u₀) dw = 0 := by
    have hcomm : inner ℝ dw (ψ u₀) = inner ℝ (ψ u₀) dw := real_inner_comm _ _
    linarith
  rw [sphereLocalParam4D_at_coord] at hsym
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hsym
  simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hsym

private lemma sphereLocalParam4D_fderiv_inj (x : SphereS2) :
    Function.Injective (fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x)) := by
  set ψ := sphereLocalParam4D x
  set u₀ := sphereLocalCoord4D x
  have hψd : DifferentiableAt ℝ ψ u₀ := (sphereLocalParam4D_contDiff x).differentiable (by simp) u₀
  by_cases hx : 0 ≤ x.1 2
  · have hcomp : sphereUPlusVec ∘ ψ = id := funext fun u => by
      simp only [Function.comp_apply, id_eq, ψ, sphereLocalParam4D, ite_eq_left hx]
      exact sphereUPlusVec_hemispherePlus u
    have hopen : IsOpen {y : Euc 3 | 1 + y 2 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hmem : ψ u₀ ∈ {y : Euc 3 | 1 + y 2 ≠ 0} := by
      rw [sphereLocalParam4D_at_coord]; change 1 + x.1 2 ≠ 0; linarith
    have hud : DifferentiableAt ℝ sphereUPlusVec (ψ u₀) :=
      (sphereUPlusVec_contDiffOn.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hfd : (fderiv ℝ sphereUPlusVec (ψ u₀)).comp (fderiv ℝ ψ u₀) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp u₀ hud hψd, hcomp, fderiv_id]
    intro a b hab
    have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hfd
    have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hfd
    calc a = (fderiv ℝ sphereUPlusVec (ψ u₀)) ((fderiv ℝ ψ u₀) a) := by simpa using ha.symm
      _ = (fderiv ℝ sphereUPlusVec (ψ u₀)) ((fderiv ℝ ψ u₀) b) := by rw [hab]
      _ = b := by simpa using hb
  · have hcomp : sphereUMinusVec ∘ ψ = id := funext fun u => by
      simp only [Function.comp_apply, id_eq, ψ, sphereLocalParam4D, ite_eq_right hx]
      exact sphereUMinusVec_hemisphereMinusOriented u
    have hopen : IsOpen {y : Euc 3 | 1 - y 2 ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hmem : ψ u₀ ∈ {y : Euc 3 | 1 - y 2 ≠ 0} := by
      rw [sphereLocalParam4D_at_coord]; change 1 - x.1 2 ≠ 0; linarith
    have hud : DifferentiableAt ℝ sphereUMinusVec (ψ u₀) :=
      (sphereUMinusVec_contDiffOn.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hfd : (fderiv ℝ sphereUMinusVec (ψ u₀)).comp (fderiv ℝ ψ u₀) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp u₀ hud hψd, hcomp, fderiv_id]
    intro a b hab
    have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hfd
    have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hfd
    calc a = (fderiv ℝ sphereUMinusVec (ψ u₀)) ((fderiv ℝ ψ u₀) a) := by simpa using ha.symm
      _ = (fderiv ℝ sphereUMinusVec (ψ u₀)) ((fderiv ℝ ψ u₀) b) := by rw [hab]
      _ = b := by simpa using hb

/-- **Regularity (`Bijective fderiv`) of `modelMeridianExt`** at EVERY `(x, v) ∈ SphereS2 × ClosedD2`! -/
theorem modelMeridianExt_bij_fderiv (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (fun z : Euc4 =>
        modelMeridianExt (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  set ψ := sphereLocalParam4D x
  set u₀ := sphereLocalCoord4D x
  set z₀ := euc2ProdToEuc4 (u₀, v.1)
  set F : Euc4 → Euc4 := fun z => modelMeridianExt (ψ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hinj : Function.Injective (fderiv ℝ F z₀) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    set du : Euc 2 := (euc4ToEuc2Prod ξ).1
    set dv : Euc 2 := (euc4ToEuc2Prod ξ).2
    set dw : Euc 3 := fderiv ℝ ψ u₀ du
    have hψ_at : ψ u₀ = x.1 := sphereLocalParam4D_at_coord x
    have hL_cd : ContDiff ℝ ∞ (fun z : Euc4 => (ψ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
      ((sphereLocalParam4D_contDiff x).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff
    have hF_cd : ContDiff ℝ ∞ F := modelMeridianExt_contDiff.comp hL_cd
    have hF_diff : DifferentiableAt ℝ F z₀ := hF_cd.differentiable (by simp) z₀
    have hcoord_eval (i : Fin 4) :
        (fderiv ℝ (fun z : Euc4 => F z i) z₀) ξ = 0 := by
      have hproj : HasFDerivAt (fun y : Euc4 => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) (F z₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hcomp := hproj.comp z₀ hF_diff.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hξ, map_zero]
    -- Helper HasFDerivAt for coordinates of `(ψ (fst z), snd z)` at `z₀`
    have hfst : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).1) euc4FstCLM z₀ :=
      euc4FstCLM.hasFDerivAt
    have hsnd : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).2) euc4SndCLM z₀ :=
      euc4SndCLM.hasFDerivAt
    have hψz : HasFDerivAt (fun z : Euc4 => ψ (euc4ToEuc2Prod z).1)
        ((fderiv ℝ ψ u₀).comp euc4FstCLM) z₀ := by
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ u₀) u₀ :=
        ((sphereLocalParam4D_contDiff x).differentiable (by simp) u₀).hasFDerivAt
      simpa [z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using h1.comp z₀ hfst
    have hw (i : Fin 3) : HasFDerivAt (fun z : Euc4 => ψ (euc4ToEuc2Prod z).1 i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ ψ u₀).comp euc4FstCLM)) z₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z₀ hψz
    have hv (i : Fin 2) : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).2 i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4SndCLM) z₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z₀ hsnd
    have hw_val (i : Fin 3) : ψ (euc4ToEuc2Prod z₀).1 i = x.1 i := by
      simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hψ_at]
    have hv_val (i : Fin 2) : (euc4ToEuc2Prod z₀).2 i = v.1 i := by
      simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrad_fderiv : HasFDerivAt (fun z : Euc4 => 5 + meridianFrameRadius * (euc4ToEuc2Prod z).2 1)
        (meridianFrameRadius • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z₀ := by
      simpa using (hasFDerivAt_const (5 : ℝ) z₀).add ((hv 1).const_mul meridianFrameRadius)
    -- Coord 1: `ε_f * dv 0 = 0`
    have hdy1 : meridianFrameRadius * dv 0 = 0 := by
      have h1 : HasFDerivAt (fun z : Euc4 => F z 1)
          (meridianFrameRadius • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z₀ := by
        simpa [F, modelMeridianExt] using (hv 0).const_mul meridianFrameRadius
      have hev := hcoord_eval 1
      rw [h1.fderiv] at hev
      simpa [dv] using hev
    have hdv0 : dv 0 = 0 := by unfold meridianFrameRadius at hdy1; linarith
    -- Coord 0: `(5 + ε_f v 1) * dw 0 + ε_f x 0 * dv 1 = 0`
    set r : ℝ := 5 + meridianFrameRadius * v.1 1
    have hx0_fderiv : HasFDerivAt (fun z : Euc4 => F z 0)
        (r • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp ((fderiv ℝ ψ u₀).comp euc4FstCLM)) +
          x.1 0 • (meridianFrameRadius • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z₀ := by
      have hmul := hrad_fderiv.mul (hw 0)
      simpa [F, modelMeridianExt, r, hw_val, hv_val, add_comm] using hmul
    have hdy0 : r * dw 0 + meridianFrameRadius * x.1 0 * dv 1 = 0 := by
      have hev := hcoord_eval 0
      rw [hx0_fderiv.fderiv] at hev
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply, smul_eq_mul] at hev
      change r * dw 0 + x.1 0 * (meridianFrameRadius * dv 1) = 0 at hev
      linarith
    -- Coord 3: `(5 + ε_f v 1) * dw 1 + ε_f x 1 * dv 1 = 0`
    have hx3_fderiv : HasFDerivAt (fun z : Euc4 => F z 3)
        (r • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp ((fderiv ℝ ψ u₀).comp euc4FstCLM)) +
          x.1 1 • (meridianFrameRadius • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z₀ := by
      have hmul := hrad_fderiv.mul (hw 1)
      simpa [F, modelMeridianExt, r, hw_val, hv_val, add_comm] using hmul
    have hdy3 : r * dw 1 + meridianFrameRadius * x.1 1 * dv 1 = 0 := by
      have hev := hcoord_eval 3
      rw [hx3_fderiv.fderiv] at hev
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, EuclideanSpace.proj_apply, smul_eq_mul] at hev
      change r * dw 1 + x.1 1 * (meridianFrameRadius * dv 1) = 0 at hev
      linarith
    -- Coord 2: `(∂₁ meridianY2) * dy0 + (b + ε_f v 1) * dw 2 + ε_f x 2 * dv 1 = 0`, where `dy0 = 0`!
    set y0 : ℝ := r * x.1 0
    set b : ℝ := deriv (meridianY2 y0) (x.1 2)
    have hdy2 : (b + meridianFrameRadius * v.1 1) * dw 2 + meridianFrameRadius * x.1 2 * dv 1 = 0 := by
      have hαd : HasFDerivAt (fun z : Euc4 => meridianAlpha (ψ (euc4ToEuc2Prod z).1 2))
          (deriv meridianAlpha (x.1 2) •
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp ((fderiv ℝ ψ u₀).comp euc4FstCLM))) z₀ := by
        have h1 : HasDerivAt meridianAlpha (deriv meridianAlpha (x.1 2)) (x.1 2) :=
          ((meridianAlpha_contDiff.differentiable (by simp)) (x.1 2)).hasDerivAt
        simpa [hw_val] using h1.comp_hasFDerivAt z₀ (hw 2)
      have hzd : HasFDerivAt (fun z : Euc4 => smoothTwistedHeight (F z 0) + 1)
          (deriv smoothTwistedHeight y0 • fderiv ℝ (fun z : Euc4 => F z 0) z₀) z₀ := by
        have h1 : HasDerivAt (fun s => smoothTwistedHeight s + 1) (deriv smoothTwistedHeight y0) y0 := by
          simpa using (((smoothTwistedHeight_contDiff.differentiable (by simp)) y0).hasDerivAt).add
            (hasDerivAt_const y0 (1 : ℝ))
        have hF0val : F z₀ 0 = y0 := by simp [F, modelMeridianExt, y0, r, hw_val, hv_val]
        simpa [hF0val] using h1.comp_hasFDerivAt z₀ (hx0_fderiv.fderiv ▸ hx0_fderiv)
      have hγd : HasFDerivAt (fun z : Euc4 => meridianGamma (ψ (euc4ToEuc2Prod z).1 2))
          (deriv meridianGamma (x.1 2) •
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp ((fderiv ℝ ψ u₀).comp euc4FstCLM))) z₀ := by
        have h1 : HasDerivAt meridianGamma (deriv meridianGamma (x.1 2)) (x.1 2) :=
          ((meridianGamma_contDiff.differentiable (by simp)) (x.1 2)).hasDerivAt
        simpa [hw_val] using h1.comp_hasFDerivAt z₀ (hw 2)
      have hfrd : HasFDerivAt (fun z : Euc4 => meridianFrameRadius * (euc4ToEuc2Prod z).2 1 *
            ψ (euc4ToEuc2Prod z).1 2)
          ((meridianFrameRadius * v.1 1) •
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp ((fderiv ℝ ψ u₀).comp euc4FstCLM)) +
            x.1 2 • (meridianFrameRadius • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z₀ := by
        have hmul := ((hv 1).const_mul meridianFrameRadius).mul (hw 2)
        simpa [hw_val, hv_val, add_comm] using hmul
      have hprod := hαd.mul hzd
      have hsub := (hprod.sub (hasFDerivAt_const (1 : ℝ) z₀)).sub hγd
      have htot := hsub.add hfrd
      have hF2eq : (fun z : Euc4 => F z 2) = fun z =>
          meridianAlpha (ψ (euc4ToEuc2Prod z).1 2) * (smoothTwistedHeight (F z 0) + 1) - 1 -
            meridianGamma (ψ (euc4ToEuc2Prod z).1 2) +
          meridianFrameRadius * (euc4ToEuc2Prod z).2 1 * ψ (euc4ToEuc2Prod z).1 2 := rfl
      have hev := hcoord_eval 2
      rw [hF2eq, htot.fderiv] at hev
      have hF0val : F z₀ 0 = y0 := by simp [F, modelMeridianExt, y0, r, hw_val, hv_val]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.zero_apply, EuclideanSpace.proj_apply, smul_eq_mul,
        hw_val, hF0val, hcoord_eval 0, mul_zero, zero_mul, sub_zero, zero_add, add_zero] at hev
      have hb_eq : b = deriv meridianAlpha (x.1 2) * (smoothTwistedHeight y0 + 1) -
          deriv meridianGamma (x.1 2) := by
        have hd : HasDerivAt (meridianY2 y0)
            (deriv meridianAlpha (x.1 2) * (smoothTwistedHeight y0 + 1) - deriv meridianGamma (x.1 2))
            (x.1 2) := by
          unfold meridianY2
          have ha := ((meridianAlpha_contDiff.differentiable (by simp)) (x.1 2)).hasDerivAt
          have hg := ((meridianGamma_contDiff.differentiable (by simp)) (x.1 2)).hasDerivAt
          simpa using ((ha.mul_const (smoothTwistedHeight y0 + 1)).sub (hasDerivAt_const _ (1 : ℝ))).sub hg
        exact hd.deriv
      change (smoothTwistedHeight y0 + 1) * (deriv meridianAlpha (x.1 2) * dw 2) -
          deriv meridianGamma (x.1 2) * dw 2 +
          (meridianFrameRadius * v.1 1 * dw 2 + x.1 2 * (meridianFrameRadius * dv 1)) = 0 at hev
      rw [hb_eq]
      linarith
    -- Now solve the 3×3 algebraic system using `x 0 * dw 0 + x 1 * dw 1 + x 2 * dw 2 = 0`!
    have horth : x.1 0 * dw 0 + x.1 1 * dw 1 + x.1 2 * dw 2 = 0 :=
      sphereLocalParam4D_fderiv_orthog x du
    have hrad_comb : -(r * x.1 2 * dw 2) + meridianFrameRadius * (x.1 0 ^ 2 + x.1 1 ^ 2) * dv 1 = 0 := by
      have hcomb := congrArg₂ (· + ·) (congrArg (x.1 0 * ·) hdy0) (congrArg (x.1 1 * ·) hdy3)
      simp only [mul_zero, add_zero] at hcomb
      nlinarith only [hcomb, horth]
    have hΔ_eq : (r * x.1 2 ^ 2 + (b + meridianFrameRadius * v.1 1) * (x.1 0 ^ 2 + x.1 1 ^ 2)) *
        (meridianFrameRadius * dv 1) = 0 := by
      nlinarith only [hdy2, hrad_comb]
    have hv1b : |v.1 1| ≤ 1 := closedD2_abs_le_one v 1
    have hr_lo : 4 ≤ r := by simp only [r, meridianFrameRadius]; linarith only [(abs_le.mp hv1b).1]
    have hεv_lo : -(1 / 64 : ℝ) ≤ meridianFrameRadius * v.1 1 := by
      unfold meridianFrameRadius; linarith only [(abs_le.mp hv1b).1]
    have hxsq := sphereS2_coords_sq x
    have hΔ_pos : 0 < r * x.1 2 ^ 2 + (b + meridianFrameRadius * v.1 1) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
      by_cases hx2 : x.1 2 < 3 / 8
      · have hb_ge : 5 / 2 ≤ b := deriv_meridianY2_snd_ge_five_halves hx2
        nlinarith only [hr_lo, hεv_lo, hb_ge, hxsq, sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
      · push Not at hx2
        have hb_nn : 0 ≤ b := deriv_meridianY2_snd_nonneg y0 (x.1 2)
        have hx2sq : (9 / 64 : ℝ) ≤ x.1 2 ^ 2 := by nlinarith only [hx2]
        have h01_le : x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 := by nlinarith only [hxsq, sq_nonneg (x.1 2)]
        nlinarith only [hr_lo, hεv_lo, hb_nn, hx2sq, h01_le, sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    have hdv1 : dv 1 = 0 := by
      have h0 : meridianFrameRadius * dv 1 = 0 := (mul_eq_zero.mp hΔ_eq).resolve_left hΔ_pos.ne'
      unfold meridianFrameRadius at h0; linarith only [h0]
    have hdw0 : dw 0 = 0 := by nlinarith only [hdy0, hdv1, hr_lo]
    have hdw1 : dw 1 = 0 := by nlinarith only [hdy3, hdv1, hr_lo]
    have hdw2 : dw 2 = 0 := by
      by_cases hx2z : x.1 2 = 0
      · have hb_ge : 5 / 2 ≤ b := deriv_meridianY2_snd_ge_five_halves (by linarith only [hx2z])
        nlinarith only [hdy2, hdv1, hb_ge, hεv_lo]
      · have hmul : x.1 2 * dw 2 = 0 := by nlinarith only [horth, hdw0, hdw1]
        exact (mul_eq_zero.mp hmul).resolve_left hx2z
    have hdw_zero : dw = 0 := by
      ext i; fin_cases i
      · exact hdw0
      · exact hdw1
      · exact hdw2
    have hdu_zero : du = 0 := sphereLocalParam4D_fderiv_inj x (by simpa [dw] using hdw_zero)
    have hdv_zero : dv = 0 := by
      ext i; fin_cases i
      · exact hdv0
      · exact hdv1
    have hpair : euc4ToEuc2Prod ξ = (0, 0) := Prod.ext hdu_zero hdv_zero
    calc ξ = euc2ProdToEuc4 (euc4ToEuc2Prod ξ) := (euc2ProdToEuc4_euc4ToEuc2Prod ξ).symm
      _ = euc2ProdToEuc4 (0, 0) := by rw [hpair]
      _ = 0 := by simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! ## Section 3: Geometric Bounds, Disjointness & Exact Intersections of `modelMeridianClosureSphere` -/

/-- Closed outer collar domain inside `Metric.ball 0 4`:
`{y ∈ Metric.ball 0 4 | 1 ≤ ‖u(Θ⁻¹ y)‖}`, matching `outerCollarClosedHalf` inside `ball 0 4`. -/
def twistedClosedCollarDomain : Set (Euc 4) :=
  Metric.ball (0 : Euc 4) 4 ∩
    {y : Euc 4 | 1 ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖}

lemma twistedCollarDomain_eq_twistedWhitneyCollarDomain :
    twistedCollarDomain = twistedWhitneyCollarDomain := rfl

lemma twistedCollarDomain_subset_closed :
    twistedCollarDomain ⊆ twistedClosedCollarDomain :=
  fun _ ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩

/-- Model `W_int` core disc in `twistedWhitneyModel` coordinates:
`{(0, u₀/8, 3/2 + u₁/8, 0) | ‖u‖ ≤ 1}`. -/
def twistedWIntCore : Set (Euc 4) :=
  (fun u : ClosedD2 => mkEuc4 0 (u.1 0 / 8) (3 / 2 + u.1 1 / 8) 0) '' Set.univ

/-- Exact radius `R_B = √91 / 2 > 4` of the two exterior `PlaneB` intersections `(0, 0, 1, ±R_B)`. -/
def meridianPlaneBRadius : ℝ := Real.sqrt 91 / 2

lemma meridianPlaneBRadius_sq : meridianPlaneBRadius ^ 2 = 91 / 4 := by
  unfold meridianPlaneBRadius
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma four_lt_meridianPlaneBRadius : 4 < meridianPlaneBRadius := by
  have hsq : (4 : ℝ) ^ 2 < meridianPlaneBRadius ^ 2 := by
    rw [meridianPlaneBRadius_sq]; norm_num
  have hnn : 0 ≤ meridianPlaneBRadius := by unfold meridianPlaneBRadius; positivity
  nlinarith

lemma meridianPlaneBRadius_lt_five : meridianPlaneBRadius < 5 := by
  have hsq : meridianPlaneBRadius ^ 2 < (5 : ℝ) ^ 2 := by
    rw [meridianPlaneBRadius_sq]; norm_num
  have hnn : 0 ≤ meridianPlaneBRadius := by unfold meridianPlaneBRadius; positivity
  nlinarith

/-- Positive exterior `PlaneB` intersection point `(0, 0, 1, +√91/2)` (strictly outside `closedBall 0 4`). -/
def meridianPlaneBPosPt : Euc 4 := mkEuc4 0 0 1 meridianPlaneBRadius

/-- Negative exterior `PlaneB` intersection point `(0, 0, 1, -√91/2)` (strictly outside `closedBall 0 4`). -/
def meridianPlaneBNegPt : Euc 4 := mkEuc4 0 0 1 (-meridianPlaneBRadius)

/-- Positive sphere preimage `w_+ = (0, +√91/10, 3/10) ∈ SphereS2` of `meridianPlaneBPosPt`. -/
def meridianPlaneBPosS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![0, Real.sqrt 91 / 10, 3 / 10], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), Real.sqrt 91 / 10, 3 / 10]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), Real.sqrt 91 / 10, 3 / 10])]⟩

/-- Negative sphere preimage `w_- = (0, -√91/10, 3/10) ∈ SphereS2` of `meridianPlaneBNegPt`. -/
def meridianPlaneBNegS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![0, -(Real.sqrt 91 / 10), 3 / 10], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), -(Real.sqrt 91 / 10), 3 / 10]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs, neg_sq]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(Real.sqrt 91 / 10), 3 / 10])]⟩

/-- North pole `(0, 0, 1) ∈ SphereS2`, the unique preimage of `(0, 0, 3/2, 0) ∈ twistedWIntCore`. -/
def meridianNorthPoleS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), 0, 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 0, 1])]⟩

/-- Closed exterior cap on `Euc 3` isolating the positive `PlaneB` intersection `(0, 0, 1, +R_B)`. -/
def meridianCapPlus : Set (Euc 3) :=
  {w : Euc 3 | 3 / 4 ≤ w 1 ∧ |w 0| ≤ 1 / 32 ∧ |w 2 - 3 / 10| ≤ 1 / 32}

/-- Closed exterior cap on `Euc 3` isolating the negative `PlaneB` intersection `(0, 0, 1, -R_B)`. -/
def meridianCapMinus : Set (Euc 3) :=
  {w : Euc 3 | w 1 ≤ -(3 / 4) ∧ |w 0| ≤ 1 / 32 ∧ |w 2 - 3 / 10| ≤ 1 / 32}

/-- Open collar neighborhood of `meridianCapPlus` in `Euc 3` (disjoint from `w 2 ≥ 1/2` and `meridianOpenCapMinus`). -/
def meridianOpenCapPlus : Set (Euc 3) :=
  {w : Euc 3 | 1 / 2 < w 1 ∧ |w 0| < 1 / 16 ∧ |w 2 - 3 / 10| < 1 / 16}

/-- Open collar neighborhood of `meridianCapMinus` in `Euc 3` (disjoint from `w 2 ≥ 1/2` and `meridianOpenCapPlus`). -/
def meridianOpenCapMinus : Set (Euc 3) :=
  {w : Euc 3 | w 1 < -(1 / 2) ∧ |w 0| < 1 / 16 ∧ |w 2 - 3 / 10| < 1 / 16}

lemma isClosed_meridianCapPlus : IsClosed meridianCapPlus := by
  have h (i : Fin 3) : Continuous (fun w : Euc 3 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isClosed_le continuous_const (h 1)).inter
    ((isClosed_le (h 0).abs continuous_const).inter
      (isClosed_le ((h 2).sub continuous_const).abs continuous_const))

lemma isClosed_meridianCapMinus : IsClosed meridianCapMinus := by
  have h (i : Fin 3) : Continuous (fun w : Euc 3 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isClosed_le (h 1) continuous_const).inter
    ((isClosed_le (h 0).abs continuous_const).inter
      (isClosed_le ((h 2).sub continuous_const).abs continuous_const))

lemma isOpen_meridianOpenCapPlus : IsOpen meridianOpenCapPlus := by
  have h (i : Fin 3) : Continuous (fun w : Euc 3 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const (h 1)).inter
    ((isOpen_lt (h 0).abs continuous_const).inter
      (isOpen_lt ((h 2).sub continuous_const).abs continuous_const))

lemma isOpen_meridianOpenCapMinus : IsOpen meridianOpenCapMinus := by
  have h (i : Fin 3) : Continuous (fun w : Euc 3 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt (h 1) continuous_const).inter
    ((isOpen_lt (h 0).abs continuous_const).inter
      (isOpen_lt ((h 2).sub continuous_const).abs continuous_const))

lemma meridianCapPlus_subset_open : meridianCapPlus ⊆ meridianOpenCapPlus :=
  fun _ ⟨h1, h0, h2⟩ => ⟨by linarith, by linarith, by linarith⟩

lemma meridianCapMinus_subset_open : meridianCapMinus ⊆ meridianOpenCapMinus :=
  fun _ ⟨h1, h0, h2⟩ => ⟨by linarith, by linarith, by linarith⟩

lemma disjoint_meridianOpenCapPlus_minus : Disjoint meridianOpenCapPlus meridianOpenCapMinus :=
  Set.disjoint_left.mpr fun _ hp hm => by linarith [hp.1, hm.1]

lemma meridianOpenCapPlus_coord2_lt_half {w : Euc 3} (hw : w ∈ meridianOpenCapPlus) :
    w 2 < 1 / 2 := by
  linarith [(abs_lt.mp hw.2.2).2]

lemma meridianOpenCapMinus_coord2_lt_half {w : Euc 3} (hw : w ∈ meridianOpenCapMinus) :
    w 2 < 1 / 2 := by
  linarith [(abs_lt.mp hw.2.2).2]

/-- Norm lower bound `4 < ‖modelMeridianExt (w, v)‖` whenever `w 2 ≤ 1/2`. -/
theorem modelMeridianExt_norm_gt_four_of_le_half (w : SphereS2) (v : ClosedD2)
    (hw2 : w.1 2 ≤ 1 / 2) :
    4 < ‖modelMeridianExt (w.1, v.1)‖ := by
  set y := modelMeridianExt (w.1, v.1)
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := norm_sq_euc4 y
  have hwsq := sphereS2_coords_sq w
  have hv1b := closedD2_abs_le_one v 1
  set r : ℝ := 5 + meridianFrameRadius * v.1 1
  have hr_lo : 5 - 1 / 64 ≤ r := by simp only [r, meridianFrameRadius]; linarith [(abs_le.mp hv1b).1]
  have hr_hi : r ≤ 5 + 1 / 64 := by simp only [r, meridianFrameRadius]; linarith [(abs_le.mp hv1b).2]
  have h03 : y 0 ^ 2 + y 3 ^ 2 = r ^ 2 * (1 - w.1 2 ^ 2) := by
    simp only [y, modelMeridianExt, mkEuc4_zero, mkEuc4_three, r]
    nlinarith only [hwsq]
  suffices h16 : (16 : ℝ) < ‖y‖ ^ 2 by nlinarith only [h16, norm_nonneg y]
  by_cases h0 : 0 ≤ w.1 2
  · have h1m : (3 / 4 : ℝ) ≤ 1 - w.1 2 ^ 2 := by nlinarith only [h0, hw2]
    have hr2 : (24 : ℝ) < r ^ 2 := by nlinarith only [hr_lo]
    nlinarith only [hsq, h03, h1m, hr2, sq_nonneg (y 1), sq_nonneg (y 2)]
  · push Not at h0
    have hy2 : y 2 = -(9 / 4 : ℝ) + (5 / 2 + meridianFrameRadius * v.1 1) * w.1 2 := by
      simp only [y, modelMeridianExt, mkEuc4_two]
      rw [meridianY2_eq_linear_neg h0.le]
      ring
    have hw2_lo : -1 ≤ w.1 2 := by
      have hsq1 : w.1 2 ^ 2 ≤ 1 := by nlinarith only [hwsq, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
      nlinarith only [hsq1]
    have hcoeff : (5 / 2 - 1 / 64 : ℝ) ≤ 5 / 2 + meridianFrameRadius * v.1 1 := by
      unfold meridianFrameRadius; linarith only [(abs_le.mp hv1b).1]
    have hy2_le : y 2 ≤ -(9 / 4 : ℝ) + (5 / 2 - 1 / 64) * w.1 2 := by
      rw [hy2]; nlinarith only [hcoeff, h0]
    have hy2_sq : (-(9 / 4 : ℝ) + (5 / 2 - 1 / 64) * w.1 2) ^ 2 ≤ y 2 ^ 2 := by
      have hneg : -(9 / 4 : ℝ) + (5 / 2 - 1 / 64) * w.1 2 ≤ 0 := by nlinarith only [h0]
      nlinarith only [hy2_le, hneg]
    have hr2 : (248 / 10 : ℝ) ≤ r ^ 2 := by nlinarith only [hr_lo]
    have h1m : 0 ≤ 1 - w.1 2 ^ 2 := by nlinarith only [hwsq, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    have hquad : (16 : ℝ) < (248 / 10) * (1 - w.1 2 ^ 2) +
        (-(9 / 4 : ℝ) + (5 / 2 - 1 / 64) * w.1 2) ^ 2 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w.1 2 + 1 by linarith only [hw2_lo]) h0.le]
    nlinarith only [hsq, h03, hr2, h1m, hy2_sq, hquad, sq_nonneg (y 1)]

/-- Tight global norm upper bound `‖modelMeridianExt (w, v)‖ < 29/5 < 6` on all of `SphereS2 × ClosedD2`. -/
theorem modelMeridianExt_norm_lt_twenty_nine_fifths (w : SphereS2) (v : ClosedD2) :
    ‖modelMeridianExt (w.1, v.1)‖ < 29 / 5 := by
  set y := modelMeridianExt (w.1, v.1)
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := norm_sq_euc4 y
  have hwsq := sphereS2_coords_sq w
  have hv0b := closedD2_abs_le_one v 0
  have hv1b := closedD2_abs_le_one v 1
  set r : ℝ := 5 + meridianFrameRadius * v.1 1
  have hr_lo : 5 - 1 / 64 ≤ r := by simp only [r, meridianFrameRadius]; linarith only [(abs_le.mp hv1b).1]
  have hr_hi : r ≤ 5 + 1 / 64 := by simp only [r, meridianFrameRadius]; linarith only [(abs_le.mp hv1b).2]
  have h03 : y 0 ^ 2 + y 3 ^ 2 = r ^ 2 * (1 - w.1 2 ^ 2) := by
    simp only [y, modelMeridianExt, mkEuc4_zero, mkEuc4_three, r]
    nlinarith only [hwsq]
  have hy1_sq : y 1 ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    simp only [y, modelMeridianExt, mkEuc4_one, meridianFrameRadius]
    nlinarith only [(abs_le.mp hv0b).1, (abs_le.mp hv0b).2]
  have hw2_abs : |w.1 2| ≤ 1 := by
    have hsq1 : w.1 2 ^ 2 ≤ 1 := by nlinarith only [hwsq, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    rw [abs_le]; constructor <;> nlinarith only [hsq1]
  suffices h33 : ‖y‖ ^ 2 < (29 / 5 : ℝ) ^ 2 by nlinarith only [h33, norm_nonneg y]
  by_cases h0 : 0 ≤ w.1 2
  · have hfr_abs : |meridianFrameRadius * v.1 1 * w.1 2| ≤ 1 / 64 := by
      rw [abs_mul, abs_mul, meridianFrameRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
      calc (1 / 64 : ℝ) * |v.1 1| * |w.1 2| ≤ (1 / 64) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv1b (by norm_num)) hw2_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 64 := by norm_num
    have hy2_hi : y 2 ≤ 3 / 2 + 1 / 64 := by
      simp only [y, modelMeridianExt, mkEuc4_two]
      have hm := (meridianY2_le_smoothTwistedHeight _ _).trans (smoothTwistedHeight_le_three_halves _)
      linarith only [hm, (abs_le.mp hfr_abs).2]
    have hy2_lo : -(9 / 4 : ℝ) - 1 / 64 ≤ y 2 := by
      simp only [y, modelMeridianExt, mkEuc4_two]
      have hm : -(9 / 4 : ℝ) ≤ meridianY2 (r * w.1 0) (w.1 2) := by
        calc -(9 / 4 : ℝ) = meridianY2 (r * w.1 0) 0 := by rw [meridianY2_eq_linear_neg le_rfl]; ring
          _ ≤ meridianY2 (r * w.1 0) (w.1 2) := meridianY2_monotone_t _ h0
      linarith only [hm, (abs_le.mp hfr_abs).1]
    have hy2_sq : y 2 ^ 2 ≤ (9 / 4 + 1 / 64 : ℝ) ^ 2 := by nlinarith only [hy2_lo, hy2_hi]
    have hr2 : r ^ 2 ≤ (5 + 1 / 64 : ℝ) ^ 2 := by nlinarith only [hr_lo, hr_hi]
    have h1m : 1 - w.1 2 ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (w.1 2)]
    have h03_le : y 0 ^ 2 + y 3 ^ 2 ≤ (5 + 1 / 64 : ℝ) ^ 2 := by
      nlinarith only [h03, hr2, h1m, sq_nonneg r]
    nlinarith only [hsq, h03_le, hy1_sq, hy2_sq]
  · push Not at h0
    have hy2 : y 2 = -(9 / 4 : ℝ) + (5 / 2 + meridianFrameRadius * v.1 1) * w.1 2 := by
      simp only [y, modelMeridianExt, mkEuc4_two]
      rw [meridianY2_eq_linear_neg h0.le]
      ring
    have hcoeff : 5 / 2 + meridianFrameRadius * v.1 1 ≤ 5 / 2 + 1 / 64 := by
      unfold meridianFrameRadius; linarith only [(abs_le.mp hv1b).2]
    have hy2_neg : y 2 ≤ 0 := by
      rw [hy2]
      have hc0 : 0 ≤ 5 / 2 + meridianFrameRadius * v.1 1 := by
        unfold meridianFrameRadius; linarith only [(abs_le.mp hv1b).1]
      nlinarith only [hc0, h0]
    have hy2_ge : -(9 / 4 : ℝ) + (5 / 2 + 1 / 64) * w.1 2 ≤ y 2 := by
      rw [hy2]; nlinarith only [hcoeff, h0]
    have hy2_sq : y 2 ^ 2 ≤ (-(9 / 4 : ℝ) + (5 / 2 + 1 / 64) * w.1 2) ^ 2 := by
      nlinarith only [hy2_neg, hy2_ge]
    have hr2 : r ^ 2 ≤ (5 + 1 / 64 : ℝ) ^ 2 := by nlinarith only [hr_lo, hr_hi]
    have h1m : 0 ≤ 1 - w.1 2 ^ 2 := by nlinarith only [hwsq, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    have hquad : (5 + 1 / 64 : ℝ) ^ 2 * (1 - w.1 2 ^ 2) + (1 / 64 : ℝ) ^ 2 +
        (-(9 / 4 : ℝ) + (5 / 2 + 1 / 64) * w.1 2) ^ 2 < (29 / 5 : ℝ) ^ 2 := by
      nlinarith only [sq_nonneg (w.1 2 + 3 / 10)]
    nlinarith only [hsq, h03, hr2, h1m, hy1_sq, hy2_sq, hquad]

/-- On the upper cap `w 2 ≥ 1/2`, `modelMeridianExt (w, v)` lies strictly inside `twistedCoreTube°`
(`‖u(Θ⁻¹ y)‖ < 1`). -/
theorem modelMeridianExt_norm_u_lt_one_of_ge_half (w : SphereS2) (v : ClosedD2)
    (hw2 : 1 / 2 ≤ w.1 2) :
    ‖(Outer.euc4HomeoEuc2ProdEuc2
      (twistedWhitneyModelThin.symm (modelMeridianExt (w.1, v.1)))).1‖ < 1 := by
  set y := modelMeridianExt (w.1, v.1)
  have hsq := norm_u_twistedWhitneyModelThin_symm_sq y
  have hv0b := closedD2_abs_le_one v 0
  have hv1b := closedD2_abs_le_one v 1
  have hw2_le : w.1 2 ≤ 1 := by
    have hsq1 : w.1 2 ^ 2 ≤ 1 := by
      nlinarith only [sphereS2_coords_sq w, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    nlinarith only [hsq1]
  have hy1 : |8 * y 1| ≤ 1 / 8 := by
    simp only [y, modelMeridianExt, mkEuc4_one, meridianFrameRadius]
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hv0b).1, (abs_le.mp hv0b).2]
  have hy2_eq : y 2 = smoothTwistedHeight (y 0) + meridianFrameRadius * v.1 1 * w.1 2 := by
    simp only [y, modelMeridianExt, mkEuc4_zero, mkEuc4_two]
    rw [meridianY2_eq_smoothTwistedHeight hw2]
  have happrox := smoothTwistedHeight_approx_twistedHeightThin_sharp (y 0)
  have hfr : |meridianFrameRadius * v.1 1 * w.1 2| ≤ 1 / 64 := by
    rw [abs_mul, abs_mul, meridianFrameRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64),
      abs_of_nonneg (by linarith only [hw2] : 0 ≤ w.1 2)]
    calc (1 / 64 : ℝ) * |v.1 1| * w.1 2 ≤ (1 / 64) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv1b (by norm_num)) hw2_le (by linarith only [hw2]) (by norm_num)
      _ = 1 / 64 := by norm_num
  have hdiff : |8 * (y 2 - twistedHeightThin (y 0))| ≤ 1 / 2 := by
    rw [hy2_eq]
    rw [abs_le] at happrox hfr ⊢
    constructor <;> linarith only [happrox.1, happrox.2, hfr.1, hfr.2]
  have h1sq : (8 * y 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hy1, abs_nonneg (8 * y 1)]
  have h2sq : (8 * (y 2 - twistedHeightThin (y 0))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hdiff, abs_nonneg (8 * (y 2 - twistedHeightThin (y 0)))]
  have hlt1 : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ^ 2 < 1 := by
    linarith only [hsq, h1sq, h2sq]
  nlinarith only [hlt1, norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1]

/-- The entire framed tube `modelMeridianExt (SphereS2 × ClosedD2)` is 100% disjoint from
`twistedClosedCollarDomain` (`ball 0 4 ∩ {‖u‖ ≥ 1}`). -/
theorem modelMeridianExt_disjoint_twistedClosedCollarDomain :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => modelMeridianExt (p.1.1, p.2.1))
      twistedClosedCollarDomain := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨hball, hu⟩
  by_cases hw2 : 1 / 2 ≤ w.1 2
  · have hlt := modelMeridianExt_norm_u_lt_one_of_ge_half w v hw2
    linarith
  · push Not at hw2
    have hgt := modelMeridianExt_norm_gt_four_of_le_half w v hw2.le
    have hlt4 : ‖modelMeridianExt (w.1, v.1)‖ < 4 := by
      simpa [Metric.mem_ball, dist_zero_right] using hball
    linarith

/-- The entire framed tube `modelMeridianExt (SphereS2 × ClosedD2)` is 100% disjoint from
`thinModelSheetA'Open` (and hence from `DiffTop.modelSheetA'`). -/
theorem modelMeridianExt_disjoint_thinModelSheetA'Open :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => modelMeridianExt (p.1.1, p.2.1))
      thinModelSheetA'Open := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨x, hxA, hxEq⟩
  set y := modelMeridianExt (w.1, v.1)
  have hv0b := closedD2_abs_le_one v 0
  have hv1b := closedD2_abs_le_one v 1
  have hw2_abs : |w.1 2| ≤ 1 := by
    have hsq1 : w.1 2 ^ 2 ≤ 1 := by
      nlinarith only [sphereS2_coords_sq w, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    rw [abs_le]; constructor <;> nlinarith only [hsq1]
  have hy1_small : |y 1| ≤ 1 / 64 := by
    simp only [y, modelMeridianExt, mkEuc4_one, meridianFrameRadius]
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hv0b).1, (abs_le.mp hv0b).2]
  have hy2_le : y 2 ≤ twistedHeightThin (y 0) + 1 / 16 := by
    have h1 : y 2 ≤ smoothTwistedHeight (y 0) + 1 / 64 := by
      simp only [y, modelMeridianExt, mkEuc4_zero, mkEuc4_two]
      have hm := meridianY2_le_smoothTwistedHeight _ (w.1 2)
      have hfr_abs : |meridianFrameRadius * v.1 1 * w.1 2| ≤ 1 / 64 := by
        rw [abs_mul, abs_mul, meridianFrameRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
        calc (1 / 64 : ℝ) * |v.1 1| * |w.1 2| ≤ (1 / 64) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hv1b (by norm_num)) hw2_abs (abs_nonneg _) (by norm_num)
          _ = 1 / 64 := by norm_num
      linarith only [hm, (abs_le.mp hfr_abs).2]
    have h2 := smoothTwistedHeight_approx_twistedHeightThin_sharp (y 0)
    linarith only [h1, (abs_le.mp h2).2]
  have hx0 : x 0 = y 0 := by rw [← hxEq, fingerIsotopy_coord0]
  have hx1 : x 1 = y 1 := by rw [← hxEq, fingerIsotopy_coord1]
  have hy2_ge : x 2 ≤ y 2 := by rw [← hxEq]; exact fingerIsotopy_coord2_ge_init zero_le_one x
  by_cases h0 : (1 / 4 : ℝ) ≤ |y 0|
  · have hz : twistedHeightThin (y 0) = -1 := twistedHeightThin_eq_neg_one_of_abs_ge h0
    have hx2_gt : -(1 / 16 : ℝ) < x 2 := by
      linarith [(abs_lt.mp hxA.1).1, thinSheetARadius_le_one_sixteenth]
    linarith
  · push Not at h0
    have hgt : (19 / 10 : ℝ) < y 2 := by
      rw [← hxEq]
      exact fingerIsotopy_one_coord2_gt_of_small_box thinSheetARadius_le_one_sixteenth
        (by rw [hx0]; exact h0.le) (by rw [hx1]; linarith) (abs_lt.mp hxA.1).1 hxA.2
        (fun z hz => fingerBump2_ge_of_mem_thinSheetARadius hz)
    have hz : twistedHeightThin (y 0) ≤ 3 / 2 := twistedHeightThin_le_three_halves (y 0)
    linarith

/-- **Explicit Smooth Embedded Framed 2-Sphere (`modelMeridianClosureSphere`)** in `Euc4`
avoiding BOTH `twistedClosedCollarDomain` (`ball 0 4 ∩ {‖u‖ ≥ 1}`) AND `thinModelSheetA'Open`! -/
def modelMeridianClosureSphere :
    CInfFramedSphere Euc4 (twistedClosedCollarDomain ∪ thinModelSheetA'Open) where
  framing :=
    { toFun := fun p => modelMeridianExt (p.1.1, p.2.1)
      continuous_toFun := modelMeridianExt_contDiff.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) }
  disjoint_K :=
    modelMeridianExt_disjoint_twistedClosedCollarDomain.union_right
      modelMeridianExt_disjoint_thinModelSheetA'Open
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, modelMeridianExt_injective_on_product.injOn⟩
  extMap := modelMeridianExt
  contMDiff_extMap := modelMeridianExt_contDiff.contMDiff
  extMap_eq := fun _ _ => rfl

theorem modelMeridianClosureSphere_bij_fderiv (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (modelMeridianClosureSphere.framing (x, v)) ∘
          sphereLocalFramedMap4D modelMeridianClosureSphere x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  simpa [chartAt_self_eq, sphereLocalFramedMap4D, modelMeridianClosureSphere] using
    modelMeridianExt_bij_fderiv x v

theorem modelMeridianClosureSphere_injective :
    Function.Injective modelMeridianClosureSphere.framing :=
  modelMeridianExt_injective_on_product

theorem modelMeridianClosureSphere_core_injective :
    Function.Injective modelMeridianClosureSphere.core := fun w₁ w₂ h =>
  congrArg Prod.fst (modelMeridianExt_injective_on_product h)

/-- **Deliverable 2.1 (strong closed-half version)**: `modelMeridianClosureSphere` is 100% disjoint
from `twistedClosedCollarDomain` (`{y ∈ ball 0 4 | ‖u(Θ⁻¹ y)‖ ≥ 1}`). -/
theorem modelMeridianClosureSphere_disjoint_twistedClosedCollarDomain :
    Disjoint (Set.range modelMeridianClosureSphere.framing) twistedClosedCollarDomain :=
  modelMeridianExt_disjoint_twistedClosedCollarDomain

/-- **Deliverable 2.1**: `modelMeridianClosureSphere` is 100% disjoint from `twistedCollarDomain`
(`= twistedWhitneyCollarDomain`). -/
theorem modelMeridianClosureSphere_disjoint_twistedCollarDomain :
    Disjoint (Set.range modelMeridianClosureSphere.framing) twistedCollarDomain :=
  modelMeridianClosureSphere_disjoint_twistedClosedCollarDomain.mono_right
    twistedCollarDomain_subset_closed

/-- **Deliverable 2.2 (open thin-sheet version)**: `modelMeridianClosureSphere` is 100% disjoint
from `thinModelSheetA'Open`. -/
theorem modelMeridianClosureSphere_disjoint_thinModelSheetA'Open :
    Disjoint (Set.range modelMeridianClosureSphere.framing) thinModelSheetA'Open :=
  modelMeridianExt_disjoint_thinModelSheetA'Open

/-- **Deliverable 2.2**: `modelMeridianClosureSphere` is 100% disjoint from
`DiffTop.modelSheetA' = DiffTop.fingerIsotopy.homeo 1 '' DiffTop.modelSheetA`, both inside and
outside `Metric.ball 0 4`. -/
theorem modelMeridianClosureSphere_disjoint_planeA' :
    Disjoint (Set.range modelMeridianClosureSphere.framing)
      (DiffTop.fingerIsotopy.homeo 1 '' DiffTop.modelSheetA) :=
  modelMeridianClosureSphere_disjoint_thinModelSheetA'Open.mono_right modelSheetA'_subset_thinOpen

/-- **Deliverable 2.5 (tight bound)**: contained strictly inside `Metric.ball (0 : Euc4) (29/5)`. -/
theorem modelMeridianClosureSphere_mem_ball_twenty_nine_fifths :
    Set.range modelMeridianClosureSphere.framing ⊆ Metric.ball (0 : Euc4) (29 / 5) := by
  rintro _ ⟨⟨w, v⟩, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact modelMeridianExt_norm_lt_twenty_nine_fifths w v

/-- **Deliverable 2.5**: contained strictly inside `Metric.ball (0 : Euc4) 6`. -/
theorem modelMeridianClosureSphere_mem_ball_six :
    Set.range modelMeridianClosureSphere.framing ⊆ Metric.ball (0 : Euc4) 6 :=
  modelMeridianClosureSphere_mem_ball_twenty_nine_fifths.trans
    (Metric.ball_subset_ball (by norm_num))

/-- Every framed intersection of `modelMeridianClosureSphere` with `thinModelSheetB` lies in the
two disjoint exterior caps `meridianCapPlus ∪ meridianCapMinus` (strictly in `w 2 < 1/2` and
strictly outside `Metric.closedBall 0 4`). -/
theorem modelMeridianClosureSphere_thinModelSheetB_subset_caps
    (w : SphereS2) (v : ClosedD2)
    (hB : modelMeridianClosureSphere.framing (w, v) ∈ thinModelSheetB) :
    (w.1 ∈ meridianCapPlus ∨ w.1 ∈ meridianCapMinus) ∧
      w.1 2 < 1 / 2 ∧
      modelMeridianClosureSphere.framing (w, v) ∉ Metric.closedBall (0 : Euc4) 4 := by
  set y := modelMeridianExt (w.1, v.1)
  have hv1b := closedD2_abs_le_one v 1
  set r : ℝ := 5 + meridianFrameRadius * v.1 1
  have hr_lo : 4 < r := by simp only [r, meridianFrameRadius]; linarith [(abs_le.mp hv1b).1]
  have hy0_lt : |y 0| < 1 / 16 := hB.1
  have hy2_lt : |y 2 - 1| < 1 / 16 := hB.2
  have hw0_lt : |w.1 0| < 1 / 32 := by
    have heq : |y 0| = r * |w.1 0| := by
      simp only [y, modelMeridianExt, mkEuc4_zero, r, abs_mul, abs_of_pos (by linarith only [hr_lo] : 0 < r)]
    rw [heq] at hy0_lt
    nlinarith only [hy0_lt, hr_lo, abs_nonneg (w.1 0)]
  have hw2_abs : |w.1 2| ≤ 1 := by
    have hsq1 : w.1 2 ^ 2 ≤ 1 := by
      nlinarith only [sphereS2_coords_sq w, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    rw [abs_le]; constructor <;> nlinarith only [hsq1]
  have hfr : |meridianFrameRadius * v.1 1 * w.1 2| ≤ 1 / 64 := by
    rw [abs_mul, abs_mul, meridianFrameRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    calc (1 / 64 : ℝ) * |v.1 1| * |w.1 2| ≤ (1 / 64) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv1b (by norm_num)) hw2_abs (abs_nonneg _) (by norm_num)
      _ = 1 / 64 := by norm_num
  have hy2_m : |meridianY2 (y 0) (w.1 2) - 1| < 5 / 64 := by
    have hde : y 2 - 1 = (meridianY2 (y 0) (w.1 2) - 1) + meridianFrameRadius * v.1 1 * w.1 2 := by
      simp only [y, modelMeridianExt, mkEuc4_zero, mkEuc4_two]; ring
    rw [hde] at hy2_lt
    rw [abs_lt] at hy2_lt ⊢
    rw [abs_le] at hfr
    constructor <;> linarith
  have hw2_ge : 1 / 4 ≤ w.1 2 := by
    by_contra hlt
    push Not at hlt
    have hm : meridianY2 (y 0) (w.1 2) ≤ meridianY2 (y 0) (1 / 4) := meridianY2_monotone_t _ hlt.le
    rw [meridianY2_eq_planeB_zone hy0_lt.le le_rfl (by norm_num)] at hm
    linarith [(abs_lt.mp hy2_m).1]
  have hw2_le : w.1 2 ≤ 3 / 8 := by
    by_contra hgt
    push Not at hgt
    have hm : meridianY2 (y 0) (3 / 8) ≤ meridianY2 (y 0) (w.1 2) := meridianY2_monotone_t _ hgt.le
    rw [meridianY2_eq_planeB_zone hy0_lt.le (by norm_num) le_rfl] at hm
    linarith [(abs_lt.mp hy2_m).2]
  rw [meridianY2_eq_planeB_zone hy0_lt.le hw2_ge hw2_le] at hy2_m
  have hw2_close : |w.1 2 - 3 / 10| ≤ 1 / 32 := by
    rw [abs_lt] at hy2_m
    rw [abs_le]; constructor <;> linarith
  have hw1_sq : (3 / 4 : ℝ) ^ 2 ≤ w.1 1 ^ 2 := by
    have h0sq : w.1 0 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hw0_lt, abs_nonneg (w.1 0)]
    have h2sq : w.1 2 ^ 2 ≤ (3 / 10 + 1 / 32 : ℝ) ^ 2 := by
      nlinarith only [(abs_le.mp hw2_close).1, (abs_le.mp hw2_close).2]
    nlinarith only [sphereS2_coords_sq w, h0sq, h2sq]
  have hw1_abs : 3 / 4 ≤ |w.1 1| := by
    have hsq1 : (3 / 4 : ℝ) ^ 2 ≤ |w.1 1| ^ 2 := by rwa [sq_abs]
    nlinarith only [hsq1, abs_nonneg (w.1 1)]
  have hcap : w.1 ∈ meridianCapPlus ∨ w.1 ∈ meridianCapMinus := by
    rcases le_or_gt 0 (w.1 1) with hpos | hneg
    · left
      rw [abs_of_nonneg hpos] at hw1_abs
      exact ⟨hw1_abs, hw0_lt.le, hw2_close⟩
    · right
      rw [abs_of_neg hneg] at hw1_abs
      exact ⟨by linarith, hw0_lt.le, hw2_close⟩
  have hlt_half : w.1 2 < 1 / 2 := by linarith
  have hout : y ∉ Metric.closedBall (0 : Euc4) 4 := by
    intro hmem
    have hle4 : ‖y‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    linarith [modelMeridianExt_norm_gt_four_of_le_half w v hlt_half.le]
  exact ⟨hcap, hlt_half, hout⟩

/-- **Deliverable 2.3**: `modelMeridianClosureSphere.core` meets `twistedWIntCore`
`{(0, u₀/8, 3/2 + u₁/8, 0) | ‖u‖ ≤ 1}` at the UNIQUE point `(0, 0, 3/2, 0)` (at north pole
`meridianNorthPoleS2`, `u = 0`), transversely with bijective tangent sum! -/
theorem modelMeridianClosureSphere_inter_W_int_core_unique :
    Set.range modelMeridianClosureSphere.core ∩ twistedWIntCore = {mkEuc4 0 0 (3 / 2) 0} ∧
    (∀ (w : SphereS2) (u : ClosedD2),
      modelMeridianClosureSphere.core w = mkEuc4 0 (u.1 0 / 8) (3 / 2 + u.1 1 / 8) 0 ↔
        w = meridianNorthPoleS2 ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
    Function.Bijective
      (fun p : Euc 2 × Euc 2 =>
        fderiv ℝ (sphereLocalCoreMap4D modelMeridianClosureSphere meridianNorthPoleS2)
            (sphereLocalCoord4D meridianNorthPoleS2) p.1 +
          fderiv ℝ (fun u : Euc 2 => mkEuc4 0 (u 0 / 8) (3 / 2 + u 1 / 8) 0) 0 p.2) := by
  have hnorth_val : modelMeridianClosureSphere.core meridianNorthPoleS2 = mkEuc4 0 0 (3 / 2) 0 := by
    apply euc4_ext <;>
      simp [modelMeridianClosureSphere, FramedImmersedSphere.core, FramedImmersedSphere.parallelPushoff,
        modelMeridianExt, meridianNorthPoleS2, meridianY2_eq_smoothTwistedHeight (by norm_num : (1 / 2 : ℝ) ≤ 1),
        smoothTwistedHeight_eq_three_halves (by norm_num : |(0 : ℝ)| ≤ 1 / 16)]
  have hiff : ∀ (w : SphereS2) (u : ClosedD2),
      modelMeridianClosureSphere.core w = mkEuc4 0 (u.1 0 / 8) (3 / 2 + u.1 1 / 8) 0 ↔
        w = meridianNorthPoleS2 ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    intro w u
    constructor
    · intro hEq
      have h0 := congrArg (fun z : Euc 4 => z 0) hEq
      have h1 := congrArg (fun z : Euc 4 => z 1) hEq
      have h2 := congrArg (fun z : Euc 4 => z 2) hEq
      have h3 := congrArg (fun z : Euc 4 => z 3) hEq
      simp only [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, mkEuc4_zero, mkEuc4_one,
        mkEuc4_two, mkEuc4_three, PiLp.zero_apply, mul_zero, add_zero, zero_mul] at h0 h1 h2 h3
      have hw0 : w.1 0 = 0 := by linarith
      have hw1 : w.1 1 = 0 := by linarith
      have hu0 : u.1 0 = 0 := by linarith
      have hw2_sq : w.1 2 ^ 2 = 1 := by nlinarith [sphereS2_coords_sq w]
      have hw2 : w.1 2 = 1 := by
        rcases sq_eq_one_iff.mp hw2_sq with hpos | hneg
        · exact hpos
        · exfalso
          rw [hw0, mul_zero, hneg, meridianY2_eq_linear_neg (by norm_num)] at h2
          have hu1b := closedD2_abs_le_one u 1
          linarith [(abs_le.mp hu1b).1]
      rw [hw0, mul_zero, hw2, meridianY2_eq_smoothTwistedHeight (by norm_num),
        smoothTwistedHeight_eq_three_halves (by norm_num)] at h2
      have hu1 : u.1 1 = 0 := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · ext i; fin_cases i <;> simp [meridianNorthPoleS2, hw0, hw1, hw2]
      · ext i; fin_cases i <;> simp [hu0, hu1]
    · rintro ⟨rfl, rfl⟩
      rw [hnorth_val]
      apply euc4_ext <;> simp
  have hinter : Set.range modelMeridianClosureSphere.core ∩ twistedWIntCore = {mkEuc4 0 0 (3 / 2) 0} := by
    ext y
    constructor
    · rintro ⟨⟨w, rfl⟩, ⟨u, -, hu⟩⟩
      obtain ⟨rfl, rfl⟩ := (hiff w u).mp hu.symm
      exact hnorth_val
    · rintro rfl
      exact ⟨⟨meridianNorthPoleS2, hnorth_val⟩,
        ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_univ _, by apply euc4_ext <;> simp⟩⟩
  -- Explicit transversality at north pole
  set ψ := sphereLocalParam4D meridianNorthPoleS2
  set u₀ := sphereLocalCoord4D meridianNorthPoleS2
  set cMap : Euc 2 → Euc4 := sphereLocalCoreMap4D modelMeridianClosureSphere meridianNorthPoleS2
  set wMap : Euc 2 → Euc4 := fun u => mkEuc4 0 (u 0 / 8) (3 / 2 + u 1 / 8) 0
  set L : Euc 2 × Euc 2 →ₗ[ℝ] Euc4 :=
    (fderiv ℝ cMap u₀).toLinearMap.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
      (fderiv ℝ wMap 0).toLinearMap.comp (LinearMap.snd ℝ (Euc 2) (Euc 2))
  have hbij : Function.Bijective L := by
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨du, dv⟩ hsum
      have hcEv : cMap =ᶠ[𝓝 u₀] fun u => mkEuc4 (5 * ψ u 0) 0 (3 / 2) (5 * ψ u 1) := by
        have hopen : IsOpen {u : Euc 2 | 1 / 2 < ψ u 2 ∧ |5 * ψ u 0| < 1 / 16} :=
          (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            (sphereLocalParam4D_contDiff _).continuous)).inter
            (isOpen_lt (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
              (sphereLocalParam4D_contDiff _).continuous)).abs continuous_const)
        have hmem : u₀ ∈ {u : Euc 2 | 1 / 2 < ψ u 2 ∧ |5 * ψ u 0| < 1 / 16} := by
          change 1 / 2 < ψ u₀ 2 ∧ |5 * ψ u₀ 0| < 1 / 16
          rw [sphereLocalParam4D_at_coord]
          simp [meridianNorthPoleS2]; norm_num
        filter_upwards [hopen.mem_nhds hmem] with u hu
        apply euc4_ext <;>
          simp [cMap, sphereLocalCoreMap4D, modelMeridianClosureSphere, modelMeridianExt, ψ,
            meridianY2_eq_smoothTwistedHeight hu.1.le, smoothTwistedHeight_eq_three_halves hu.2.le]
      set dw : Euc 3 := fderiv ℝ ψ u₀ du
      have hψd : HasFDerivAt ψ (fderiv ℝ ψ u₀) u₀ :=
        ((sphereLocalParam4D_contDiff _).differentiable (by simp) u₀).hasFDerivAt
      have hcd : HasFDerivAt (fun u => mkEuc4 (5 * ψ u 0) 0 (3 / 2) (5 * ψ u 1))
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | 0 => (5 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ ψ u₀))
              | 1 => 0
              | 2 => 0
              | 3 => (5 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ ψ u₀)))) u₀ := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u₀ ?_
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp u₀ hψd).const_mul 5
        · exact hasFDerivAt_const (0 : ℝ) u₀
        · exact hasFDerivAt_const (3 / 2 : ℝ) u₀
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp u₀ hψd).const_mul 5
      have hwd : HasFDerivAt wMap
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | 0 => 0
              | 1 => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
              | 2 => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
              | 3 => 0)) 0 := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 ?_
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · exact hasFDerivAt_const (0 : ℝ) 0
        · simpa [div_eq_inv_mul] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (1 / 8 : ℝ)
        · simpa [div_eq_inv_mul] using (hasFDerivAt_const (3 / 2 : ℝ) 0).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (1 / 8 : ℝ))
        · exact hasFDerivAt_const (0 : ℝ) 0
      have hc_eq : fderiv ℝ cMap u₀ du = mkEuc4 (5 * dw 0) 0 0 (5 * dw 1) := by
        rw [hcEv.fderiv_eq, hcd.fderiv]
        apply euc4_ext <;> simp [dw]
      have hw_eq : fderiv ℝ wMap 0 dv = mkEuc4 0 (dv 0 / 8) (dv 1 / 8) 0 := by
        rw [hwd.fderiv]
        apply euc4_ext <;> simp [div_eq_inv_mul]
      change fderiv ℝ cMap u₀ du + fderiv ℝ wMap 0 dv = 0 at hsum
      rw [hc_eq, hw_eq] at hsum
      have h0 := congrArg (fun z : Euc 4 => z 0) hsum
      have h1 := congrArg (fun z : Euc 4 => z 1) hsum
      have h2 := congrArg (fun z : Euc 4 => z 2) hsum
      have h3 := congrArg (fun z : Euc 4 => z 3) hsum
      simp only [PiLp.add_apply, PiLp.zero_apply, mkEuc4_zero, mkEuc4_one, mkEuc4_two,
        mkEuc4_three, add_zero, zero_add] at h0 h1 h2 h3
      have hdw0 : dw 0 = 0 := by linarith
      have hdw1 : dw 1 = 0 := by linarith
      have hdv0 : dv 0 = 0 := by linarith
      have hdv1 : dv 1 = 0 := by linarith
      have horth := sphereLocalParam4D_fderiv_orthog meridianNorthPoleS2 du
      have hdw2 : dw 2 = 0 := by
        simp only [meridianNorthPoleS2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, one_mul, zero_add] at horth
        exact horth
      have hdu : du = 0 := sphereLocalParam4D_fderiv_inj meridianNorthPoleS2 (by
        ext i; fin_cases i
        · exact hdw0
        · exact hdw1
        · exact hdw2)
      have hdv : dv = 0 := by ext i; fin_cases i <;> assumption
      exact Prod.ext hdu hdv
    have hrank : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
      simp [Module.finrank_prod, finrank_euclideanSpace_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩
  exact ⟨hinter, hiff, hbij⟩

/-- Helper proving explicit transversality of `modelMeridianClosureSphere.core` to
`DiffTop.modelSheetB` at any `wB ∈ {meridianPlaneBPosS2, meridianPlaneBNegS2}`. -/
private lemma modelMeridianClosureSphere_transverse_planeB_at (wB : SphereS2)
    (hw0 : wB.1 0 = 0) (hw1 : wB.1 1 ≠ 0) (hw2 : wB.1 2 = 3 / 10) :
    Function.Bijective
      (fun p : Euc 2 × Euc 2 =>
        fderiv ℝ (sphereLocalCoreMap4D modelMeridianClosureSphere wB)
            (sphereLocalCoord4D wB) p.1 +
          fderiv ℝ (fun u : Euc 2 => mkEuc4 0 (u 0) 1 (u 1)) 0 p.2) := by
  set ψ := sphereLocalParam4D wB
  set u₀ := sphereLocalCoord4D wB
  set cMap : Euc 2 → Euc4 := sphereLocalCoreMap4D modelMeridianClosureSphere wB
  set bMap : Euc 2 → Euc4 := fun u => mkEuc4 0 (u 0) 1 (u 1)
  set L : Euc 2 × Euc 2 →ₗ[ℝ] Euc4 :=
    (fderiv ℝ cMap u₀).toLinearMap.comp (LinearMap.fst ℝ (Euc 2) (Euc 2)) +
      (fderiv ℝ bMap 0).toLinearMap.comp (LinearMap.snd ℝ (Euc 2) (Euc 2))
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dv⟩ hsum
    have hcEv : cMap =ᶠ[𝓝 u₀] fun u => mkEuc4 (5 * ψ u 0) 0 (1 / 4 + (5 / 2) * ψ u 2) (5 * ψ u 1) := by
      have hcont := (sphereLocalParam4D_contDiff wB).continuous
      have hopen : IsOpen {u : Euc 2 | |5 * ψ u 0| < 1 / 16 ∧ 1 / 4 < ψ u 2 ∧ ψ u 2 < 3 / 8} :=
        (isOpen_lt (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hcont)).abs
          continuous_const).inter
          ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hcont)).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hcont) continuous_const))
      have hmem : u₀ ∈ {u : Euc 2 | |5 * ψ u 0| < 1 / 16 ∧ 1 / 4 < ψ u 2 ∧ ψ u 2 < 3 / 8} := by
        change |5 * ψ u₀ 0| < 1 / 16 ∧ 1 / 4 < ψ u₀ 2 ∧ ψ u₀ 2 < 3 / 8
        rw [sphereLocalParam4D_at_coord, hw0, hw2]
        norm_num
      filter_upwards [hopen.mem_nhds hmem] with u hu
      apply euc4_ext <;>
        simp [cMap, sphereLocalCoreMap4D, modelMeridianClosureSphere, modelMeridianExt, ψ,
          meridianY2_eq_planeB_zone hu.1.le hu.2.1.le hu.2.2.le]
    set dw : Euc 3 := fderiv ℝ ψ u₀ du
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ u₀) u₀ :=
      ((sphereLocalParam4D_contDiff wB).differentiable (by simp) u₀).hasFDerivAt
    have hcd : HasFDerivAt (fun u => mkEuc4 (5 * ψ u 0) 0 (1 / 4 + (5 / 2) * ψ u 2) (5 * ψ u 1))
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 4 =>
            match i with
            | 0 => (5 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ ψ u₀))
            | 1 => 0
            | 2 => (5 / 2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ ψ u₀))
            | 3 => (5 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ ψ u₀)))) u₀ := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u₀ ?_
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp u₀ hψd).const_mul 5
      · exact hasFDerivAt_const (0 : ℝ) u₀
      · simpa using (hasFDerivAt_const (1 / 4 : ℝ) u₀).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp u₀ hψd).const_mul (5 / 2))
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp u₀ hψd).const_mul 5
    have hbd : HasFDerivAt bMap
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 4 =>
            match i with
            | 0 => 0
            | 1 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
            | 2 => 0
            | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) 0 := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 ?_
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hasFDerivAt_const (0 : ℝ) 0
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      · exact hasFDerivAt_const (1 : ℝ) 0
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hc_eq : fderiv ℝ cMap u₀ du = mkEuc4 (5 * dw 0) 0 ((5 / 2) * dw 2) (5 * dw 1) := by
      rw [hcEv.fderiv_eq, hcd.fderiv]
      apply euc4_ext <;> simp [dw]
    have hb_eq : fderiv ℝ bMap 0 dv = mkEuc4 0 (dv 0) 0 (dv 1) := by
      rw [hbd.fderiv]
      apply euc4_ext <;> simp
    change fderiv ℝ cMap u₀ du + fderiv ℝ bMap 0 dv = 0 at hsum
    rw [hc_eq, hb_eq] at hsum
    have h0 := congrArg (fun z : Euc 4 => z 0) hsum
    have h1 := congrArg (fun z : Euc 4 => z 1) hsum
    have h2 := congrArg (fun z : Euc 4 => z 2) hsum
    have h3 := congrArg (fun z : Euc 4 => z 3) hsum
    simp only [PiLp.add_apply, PiLp.zero_apply, mkEuc4_zero, mkEuc4_one, mkEuc4_two,
      mkEuc4_three, add_zero, zero_add] at h0 h1 h2 h3
    have hdw0 : dw 0 = 0 := by linarith
    have hdv0 : dv 0 = 0 := by linarith
    have hdw2 : dw 2 = 0 := by linarith
    have horth := sphereLocalParam4D_fderiv_orthog wB du
    have hdw1 : dw 1 = 0 := by
      have hmul : wB.1 1 * dw 1 = 0 := by rw [hw0, hdw2] at horth; linarith
      exact (mul_eq_zero.mp hmul).resolve_left hw1
    have hdv1 : dv 1 = 0 := by linarith
    have hdu : du = 0 := sphereLocalParam4D_fderiv_inj wB (by
      ext i; fin_cases i
      · exact hdw0
      · exact hdw1
      · exact hdw2)
    have hdv : dv = 0 := by ext i; fin_cases i <;> assumption
    exact Prod.ext hdu hdv
  have hrank : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
    simp [Module.finrank_prod, finrank_euclideanSpace_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

/-- **Deliverable 2.4**: `modelMeridianClosureSphere.core` meets `DiffTop.modelSheetB = {y 0 = 0, y 2 = 1}`
in ONLY the two points `(0, 0, 1, ±R_B)` with `R_B = √91 / 2 > 4`, strictly outside
`Metric.closedBall 0 4`, and transversely at BOTH points! -/
theorem modelMeridianClosureSphere_inter_planeB_two_points :
    4 < meridianPlaneBRadius ∧
    meridianPlaneBPosPt ∉ Metric.closedBall (0 : Euc4) 4 ∧
    meridianPlaneBNegPt ∉ Metric.closedBall (0 : Euc4) 4 ∧
    Set.range modelMeridianClosureSphere.core ∩ DiffTop.modelSheetB =
      {meridianPlaneBPosPt, meridianPlaneBNegPt} ∧
    Function.Bijective
      (fun p : Euc 2 × Euc 2 =>
        fderiv ℝ (sphereLocalCoreMap4D modelMeridianClosureSphere meridianPlaneBPosS2)
            (sphereLocalCoord4D meridianPlaneBPosS2) p.1 +
          fderiv ℝ (fun u : Euc 2 => mkEuc4 0 (u 0) 1 (u 1)) 0 p.2) ∧
    Function.Bijective
      (fun p : Euc 2 × Euc 2 =>
        fderiv ℝ (sphereLocalCoreMap4D modelMeridianClosureSphere meridianPlaneBNegS2)
            (sphereLocalCoord4D meridianPlaneBNegS2) p.1 +
          fderiv ℝ (fun u : Euc 2 => mkEuc4 0 (u 0) 1 (u 1)) 0 p.2) := by
  have hpos_val : modelMeridianClosureSphere.core meridianPlaneBPosS2 = meridianPlaneBPosPt := by
    apply euc4_ext
    · simp [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBPosS2, meridianPlaneBPosPt]
    · simp [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBPosS2, meridianPlaneBPosPt]
    · simp only [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBPosS2, meridianPlaneBPosPt,
        mkEuc4_two, PiLp.zero_apply, mul_zero, add_zero, zero_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_two]
      rw [meridianY2_eq_planeB_zone (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · simp only [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBPosS2, meridianPlaneBPosPt,
        meridianPlaneBRadius, mkEuc4_three, PiLp.zero_apply, mul_zero, add_zero, WithLp.ofLp_toLp,
        Matrix.cons_val_one]
      ring
  have hneg_val : modelMeridianClosureSphere.core meridianPlaneBNegS2 = meridianPlaneBNegPt := by
    apply euc4_ext
    · simp [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBNegS2, meridianPlaneBNegPt]
    · simp [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBNegS2, meridianPlaneBNegPt]
    · simp only [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBNegS2, meridianPlaneBNegPt,
        mkEuc4_two, PiLp.zero_apply, mul_zero, add_zero, zero_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_two]
      rw [meridianY2_eq_planeB_zone (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · simp only [modelMeridianClosureSphere, FramedImmersedSphere.core,
        FramedImmersedSphere.parallelPushoff, modelMeridianExt, meridianPlaneBNegS2, meridianPlaneBNegPt,
        meridianPlaneBRadius, mkEuc4_three, PiLp.zero_apply, mul_zero, add_zero, WithLp.ofLp_toLp,
        Matrix.cons_val_one]
      ring
  have hpos_out : meridianPlaneBPosPt ∉ Metric.closedBall (0 : Euc4) 4 := by
    intro hmem
    have hle : ‖meridianPlaneBPosPt‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hsq : ‖meridianPlaneBPosPt‖ ^ 2 = 1 + meridianPlaneBRadius ^ 2 := by
      rw [norm_sq_euc4]; simp [meridianPlaneBPosPt]
    rw [meridianPlaneBRadius_sq] at hsq
    nlinarith [norm_nonneg meridianPlaneBPosPt]
  have hneg_out : meridianPlaneBNegPt ∉ Metric.closedBall (0 : Euc4) 4 := by
    intro hmem
    have hle : ‖meridianPlaneBNegPt‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hsq : ‖meridianPlaneBNegPt‖ ^ 2 = 1 + meridianPlaneBRadius ^ 2 := by
      rw [norm_sq_euc4]; simp [meridianPlaneBNegPt]
    rw [meridianPlaneBRadius_sq] at hsq
    nlinarith [norm_nonneg meridianPlaneBNegPt]
  have hinter : Set.range modelMeridianClosureSphere.core ∩ DiffTop.modelSheetB =
      {meridianPlaneBPosPt, meridianPlaneBNegPt} := by
    ext y
    constructor
    · rintro ⟨⟨w, rfl⟩, hB⟩
      have h0 : 5 * w.1 0 = 0 := by
        simpa [modelMeridianClosureSphere, FramedImmersedSphere.core,
          FramedImmersedSphere.parallelPushoff, modelMeridianExt] using hB.1
      have hw0 : w.1 0 = 0 := by linarith
      have h2 : meridianY2 0 (w.1 2) = 1 := by
        simpa [modelMeridianClosureSphere, FramedImmersedSphere.core,
          FramedImmersedSphere.parallelPushoff, modelMeridianExt, hw0] using hB.2
      have hcaps := modelMeridianClosureSphere_thinModelSheetB_subset_caps w
        ⟨0, mem_closedBall_self zero_le_one⟩ (modelSheetB_subset_thin hB)
      have hw2_close : |w.1 2 - 3 / 10| ≤ 1 / 32 := by
        rcases hcaps.1 with hp | hm
        · exact hp.2.2
        · exact hm.2.2
      have hw2_ge : 1 / 4 ≤ w.1 2 := by linarith [(abs_le.mp hw2_close).1]
      have hw2_le : w.1 2 ≤ 3 / 8 := by linarith [(abs_le.mp hw2_close).2]
      rw [meridianY2_eq_planeB_zone (by norm_num) hw2_ge hw2_le] at h2
      have hw2 : w.1 2 = 3 / 10 := by linarith
      have hw1_sq : w.1 1 ^ 2 = (Real.sqrt 91 / 10) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sphereS2_coords_sq w]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw1_sq with hw1 | hw1
      · left
        have hw_eq : w = meridianPlaneBPosS2 := by
          apply Subtype.ext; ext i; fin_cases i <;> simp [meridianPlaneBPosS2, hw0, hw1, hw2]
        rw [hw_eq, hpos_val]
      · right
        have hw_eq : w = meridianPlaneBNegS2 := by
          apply Subtype.ext; ext i; fin_cases i <;> simp [meridianPlaneBNegS2, hw0, hw1, hw2]
        rw [hw_eq, hneg_val]
    · rintro (rfl | rfl)
      · exact ⟨⟨meridianPlaneBPosS2, hpos_val⟩, ⟨by simp [meridianPlaneBPosPt], by simp [meridianPlaneBPosPt]⟩⟩
      · exact ⟨⟨meridianPlaneBNegS2, hneg_val⟩, ⟨by simp [meridianPlaneBNegPt], by simp [meridianPlaneBNegPt]⟩⟩
  have hsqrt91 : Real.sqrt 91 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨four_lt_meridianPlaneBRadius, hpos_out, hneg_out, hinter, ?_, ?_⟩
  · exact modelMeridianClosureSphere_transverse_planeB_at meridianPlaneBPosS2
      (by simp [meridianPlaneBPosS2]) (by simp [meridianPlaneBPosS2]; positivity)
      (by simp [meridianPlaneBPosS2])
  · exact modelMeridianClosureSphere_transverse_planeB_at meridianPlaneBNegS2
      (by simp [meridianPlaneBNegS2])
      (by
        simp only [meridianPlaneBNegS2, WithLp.ofLp_toLp, Matrix.cons_val_one, ne_eq, neg_eq_zero,
          div_eq_zero_iff, hsqrt91, OfNat.ofNat_ne_zero, or_self, not_false_eq_true])
      (by simp [meridianPlaneBNegS2])

end ModelMeridianClosureSphere

/-! ## Section 4: Smooth Chart Extension on `Metric.ball 0 6` & Prop 16.2 Bridge Theorem -/

section Prop16_2Bridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Fixed smooth radial bump equal to `1` on `Metric.closedBall 0 (29/5)` and supported in
`Metric.ball 0 6`. -/
def ballSixExtensionBump : ContDiffBump (0 : Euc4) :=
  ⟨29 / 5, 6, by norm_num, by norm_num⟩

/-- Global `C^∞` extension `Euc4 → M` of any smooth chart `φ` defined on `Metric.ball 0 6`,
agreeing identically with `φ` on `Metric.ball 0 (29/5)` (which strictly contains the entire
framed `modelMeridianClosureSphere`!). -/
def extendChartFromBallSix (φ : Euc4 → M) (z : Euc4) : M :=
  φ (ballSixExtensionBump z • z)

lemma extendChartFromBallSix_eq {φ : Euc4 → M} {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) (29 / 5)) :
    extendChartFromBallSix φ z = φ z := by
  unfold extendChartFromBallSix
  have h1 : ballSixExtensionBump z = 1 :=
    ballSixExtensionBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  rw [h1, one_smul]

lemma extendChartFromBallSix_contMDiff {φ : Euc4 → M} {U : Set Euc4}
    (hBall : Metric.ball (0 : Euc4) 6 ⊆ U)
    (hSmooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ U) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extendChartFromBallSix φ) := by
  let F : Euc4 → Euc4 := fun z => ballSixExtensionBump z • z
  have hF : ContDiff ℝ ∞ F := ballSixExtensionBump.contDiff.smul contDiff_id
  have hMaps : MapsTo F Set.univ U := fun z _ => by
    apply hBall
    by_cases hz : z ∈ Metric.ball (0 : Euc4) 6
    · rw [mem_ball_zero_iff] at hz ⊢
      change ‖ballSixExtensionBump z • z‖ < 6
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ballSixExtensionBump.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) ballSixExtensionBump.le_one).trans_lt hz
    · have h0 : ballSixExtensionBump z = 0 :=
        ballSixExtensionBump.zero_of_le_dist (by simpa [ballSixExtensionBump, mem_ball] using hz)
      change ballSixExtensionBump z • z ∈ Metric.ball (0 : Euc4) 6
      rw [h0, zero_smul]
      exact mem_ball_self (by norm_num)
  exact contMDiffOn_univ.mp (hSmooth.comp hF.contMDiff.contMDiffOn hMaps)

private lemma chart_comp_regular_on_ball6
    {φ : Euc4 → M} {U : Set Euc4} (hU : IsOpen U) (hBall : Metric.ball (0 : Euc4) 6 ⊆ U)
    (hSmooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ U)
    (hReg : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    {f : Euc4 → Euc4} {z : Euc4} (hf : ContDiffAt ℝ ∞ f z)
    (hz : f z ∈ Metric.ball (0 : Euc4) (29 / 5))
    (hBij : Function.Bijective (fderiv ℝ f z)) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extendChartFromBallSix φ (f z)) ∘ extendChartFromBallSix φ ∘ f) z) := by
  have hev : extendChartFromBallSix φ ∘ f =ᶠ[𝓝 z] φ ∘ f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)] with w hw
    exact extendChartFromBallSix_eq hw
  have hval : extendChartFromBallSix φ (f z) = φ (f z) := extendChartFromBallSix_eq hz
  rw [hval, (hev.fun_comp (chartAt Euc4 (φ (f z)))).fderiv_eq]
  have hfU : f z ∈ U := hBall (Metric.ball_subset_ball (by norm_num) hz)
  have he := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (φ (f z)))
    (mem_chart_source Euc4 (φ (f z)))
  have hcd := contMDiffAt_iff_contDiffAt.mp
    (he.comp (f z) (hSmooth.contMDiffAt (hU.mem_nhds hfU)))
  rw [show chartAt Euc4 (φ (f z)) ∘ φ ∘ f = (chartAt Euc4 (φ (f z)) ∘ φ) ∘ f from rfl,
    fderiv_comp z (hcd.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact (hReg (f z) hfU).comp hBij

/-- **Prop. 16.2 Meridian Closure Bridge Theorem
(`exists_prop16_2_meridianSphere_avoiding_obstacleWExt_of_chart_and_B_dual`)**:

Given:
- `OG : TwoScaleProp16_1Output P δ_out η_fill`, an index `k : OG.κ`, and a realized height-2 grope
  `G : SmoothModelGrope4D (OG.b_W k) 2` with finite top-cap double points `hFin`;
- a smooth regular chart `φ : Euc4 → M` on an open set `U ⊇ Metric.ball (0 : Euc4) 6` matching the
  twisted Whitney model on the closing region (`hChartMatch`: any intersection of the lifted model
  sphere with `OG.obstacleWExt ∪ G.bodyCarrier` inside `Metric.ball 0 6` lies inside
  `φ '' ((twistedClosedCollarDomain ∪ thinModelSheetA'Open ∪ thinModelSheetB) ∩ Metric.ball 0 6)`);
- a smooth northern meridian patch `patch : Euc 3 × Euc 2 → M` agreeing with `G.stage.baseMap` on
  the scaled meridian disc of radius `ρ` (`1/2 < (1 - ρ²)/(1 + ρ²) - η`) and with
  `extendChartFromBallSix φ ∘ modelMeridianExt` on the open gluing collar around `(1 - ρ²)/(1 + ρ²)`;
- two smooth exterior dual-tubing caps `tubePlus`, `tubeMinus : Euc 3 × Euc 2 → M` (tubing the two
  exterior `PlaneB`-intersections `(0, 0, 1, ±√91/2)` into two parallel copies of a clean dual
  sphere `G'_B : CInfFramedSphere M OG.obstacleWExt` avoiding `OG.obstacleWExt ∪ G.bodyCarrier`)
  matching `extendChartFromBallSix φ ∘ modelMeridianExt` on the open collars
  `meridianOpenCapPlus \ meridianCapPlus` and `meridianOpenCapMinus \ meridianCapMinus`;

automatically proves via our Euclidean theorems (`modelMeridianClosureSphere_disjoint_twistedClosedCollarDomain`,
`modelMeridianClosureSphere_disjoint_thinModelSheetA'Open`,
`modelMeridianClosureSphere_thinModelSheetB_subset_caps`), `stage1MeridianClosure_of_smooth_closing_disc`,
and `Stage1MeridianClosure.exists_sphere` that there exist:
1. `C : Stage1MeridianClosure G.stage G.bodyCarrier OG.obstacleWExt`, and
2. a genuine **`S_W : CInfFramedSphere M OG.obstacleWExt`** satisfying
   **`IsTransverseFramedSphereToStage1 (G.toSmoothModelHeight2Grope4D hFin) S_W`**
   with exact carrier control! -/
theorem exists_prop16_2_meridianSphere_avoiding_obstacleWExt_of_chart_and_B_dual
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ)
    (G : SmoothModelGrope4D (OG.b_W k) 2) (hFin : G.HasFiniteTopCapDoublePoints)
    -- Clean dual sphere `G'_B` for the stationary sheet `B`, avoiding `OG.obstacleWExt ∪ G.bodyCarrier`
    (G'_B : CInfFramedSphere M OG.obstacleWExt)
    (hG'_B_body : Disjoint (Set.range G'_B.framing) G.bodyCarrier)
    -- Meridian patch parameters on `G.stage`
    (center : ClosedD2) (ρ η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η)
    (hHeight_lo : 1 / 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2) - η)
    (hSmall : ‖(center : Euc2)‖ + ρ < 1 / 4)
    (hClear : ∀ j : Fin G.stage.toThickened.genus,
      punctureRadius G.stage.toThickened.genus + ρ <
        ‖(center : Euc2) - punctureCenter G.stage.toThickened.genus j‖)
    -- Smooth regular chart `φ` on `Metric.ball 0 6` matching the twisted Whitney model
    (φ : Euc4 → M) (U : Set Euc4) (hU : IsOpen U) (hBall : Metric.ball (0 : Euc4) 6 ⊆ U)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ U)
    (hφ_reg : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    (hφ_inj : Set.InjOn φ U)
    (hChartMatch :
      φ '' (modelMeridianClosureSphere.framing ''
          {p : SphereS2 × ClosedD2 | p.1.1 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2)}) ∩
        (OG.obstacleWExt ∪ G.bodyCarrier) ⊆
      φ '' ((twistedClosedCollarDomain ∪ thinModelSheetA'Open ∪ thinModelSheetB) ∩
        Metric.ball (0 : Euc4) 6))
    -- Smooth northern meridian patch agreeing with `G.stage.baseMap` and the lifted model sphere
    (patch : Euc 3 × Euc2 → M)
    (hPatch_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ patch)
    (hPatch_collar : ∀ p : Euc 3 × Euc2,
      (1 - ρ ^ 2) / (1 + ρ ^ 2) - η < p.1 2 →
      p.1 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2) + η →
      patch p = extendChartFromBallSix φ (modelMeridianExt p))
    (hPatch_meridian : ∀ (u v : ClosedD2) (hv : center.1 + ρ • v.1 ∈ ClosedD2),
      patch (sphereS2HemispherePlus (ρ • u.1), v.1) =
        G.stage.baseMap (handleToEuc4 (⟨center.1 + ρ • v.1, hv⟩, u)))
    (hPatch_reg : ∀ (x : SphereS2) (v : ClosedD2), (1 - ρ ^ 2) / (1 + ρ ^ 2) ≤ x.1 2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (patch (x.1, v.1)) ∘ fun z : Euc4 =>
        patch (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hPatch_inj : ∀ p : SphereS2 × ClosedD2, (1 - ρ ^ 2) / (1 + ρ ^ 2) ≤ p.1.1 2 →
      ∃ W ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => patch (q.1.1, q.2.1)) W)
    (hPatch_avoid : Disjoint
      ((fun q : SphereS2 × ClosedD2 => patch (q.1.1, q.2.1)) ''
        {p : SphereS2 × ClosedD2 | (1 - ρ ^ 2) / (1 + ρ ^ 2) ≤ p.1.1 2})
      OG.obstacleWExt)
    -- Two smooth exterior dual-tubing caps replacing `meridianCapPlus` & `meridianCapMinus`
    -- via two thin guiding tubes into parallel copies of `G'_B`
    (tubePlus tubeMinus : Euc 3 × Euc2 → M)
    (N_tubePlus N_tubeMinus : Set M)
    (hTubePlus_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ tubePlus)
    (hTubeMinus_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ tubeMinus)
    (hTubePlus_collar : ∀ p : Euc 3 × Euc2,
      p.1 ∈ meridianOpenCapPlus \ meridianCapPlus →
      tubePlus p = extendChartFromBallSix φ (modelMeridianExt p))
    (hTubeMinus_collar : ∀ p : Euc 3 × Euc2,
      p.1 ∈ meridianOpenCapMinus \ meridianCapMinus →
      tubeMinus p = extendChartFromBallSix φ (modelMeridianExt p))
    (hTubePlus_reg : ∀ (x : SphereS2) (v : ClosedD2), x.1 ∈ meridianCapPlus →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (tubePlus (x.1, v.1)) ∘ fun z : Euc4 =>
        tubePlus (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hTubeMinus_reg : ∀ (x : SphereS2) (v : ClosedD2), x.1 ∈ meridianCapMinus →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (tubeMinus (x.1, v.1)) ∘ fun z : Euc4 =>
        tubeMinus (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hTubePlus_inj : ∀ p : SphereS2 × ClosedD2, p.1.1 ∈ meridianCapPlus →
      ∃ W ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => tubePlus (q.1.1, q.2.1)) W)
    (hTubeMinus_inj : ∀ p : SphereS2 × ClosedD2, p.1.1 ∈ meridianCapMinus →
      ∃ W ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => tubeMinus (q.1.1, q.2.1)) W)
    (hTubePlus_img :
      (fun q : SphereS2 × ClosedD2 => tubePlus (q.1.1, q.2.1)) ''
        {p : SphereS2 × ClosedD2 | p.1.1 ∈ meridianCapPlus} ⊆
      N_tubePlus ∪ Set.range G'_B.framing)
    (hTubeMinus_img :
      (fun q : SphereS2 × ClosedD2 => tubeMinus (q.1.1, q.2.1)) ''
        {p : SphereS2 × ClosedD2 | p.1.1 ∈ meridianCapMinus} ⊆
      N_tubeMinus ∪ Set.range G'_B.framing)
    (hNPlus_avoid : Disjoint N_tubePlus (OG.obstacleWExt ∪ G.bodyCarrier))
    (hNMinus_avoid : Disjoint N_tubeMinus (OG.obstacleWExt ∪ G.bodyCarrier)) :
    ∃ (C : Stage1MeridianClosure G.stage G.bodyCarrier OG.obstacleWExt)
      (S_W : CInfFramedSphere M OG.obstacleWExt),
      C.center = center ∧
      C.radius = ρ ∧
      IsTransverseFramedSphereToStage1 (G.toSmoothModelHeight2Grope4D hFin) S_W ∧
      Set.range S_W.framing ⊆
        ((fun q : SphereS2 × ClosedD2 => patch (q.1.1, q.2.1)) ''
          {p : SphereS2 × ClosedD2 | (1 - ρ ^ 2) / (1 + ρ ^ 2) ≤ p.1.1 2}) ∪
        (φ '' Set.range modelMeridianClosureSphere.framing) ∪
        N_tubePlus ∪ N_tubeMinus ∪ Set.range G'_B.framing := by
  classical
  let base : Euc 3 × Euc2 → M := fun p => extendChartFromBallSix φ (modelMeridianExt p)
  have hBase_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ base :=
    (extendChartFromBallSix_contMDiff hBall hφ_sm).comp modelMeridianExt_contDiff.contMDiff
  -- Patch the two disjoint exterior `PlaneB` caps `meridianCapPlus`, `meridianCapMinus` onto `base`
  let close : Euc 3 × Euc2 → M := fun p =>
    if p.1 ∈ meridianCapPlus then tubePlus p
    else if p.1 ∈ meridianCapMinus then tubeMinus p
    else base p
  have hClose_eq_plus (p : Euc 3 × Euc2) (hp : p.1 ∈ meridianOpenCapPlus) :
      close =ᶠ[𝓝 p] tubePlus := by
    have hopen : IsOpen {q : Euc 3 × Euc2 | q.1 ∈ meridianOpenCapPlus} :=
      isOpen_meridianOpenCapPlus.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hp] with q hq
    dsimp only [close]
    by_cases hc : q.1 ∈ meridianCapPlus
    · exact if_pos hc
    · rw [if_neg hc]
      have hnotm : q.1 ∉ meridianCapMinus := fun hm =>
        Set.disjoint_left.mp disjoint_meridianOpenCapPlus_minus hq (meridianCapMinus_subset_open hm)
      rw [if_neg hnotm]
      exact (hTubePlus_collar q ⟨hq, hc⟩).symm
  have hClose_eq_minus (p : Euc 3 × Euc2) (hp : p.1 ∈ meridianOpenCapMinus) :
      close =ᶠ[𝓝 p] tubeMinus := by
    have hopen : IsOpen {q : Euc 3 × Euc2 | q.1 ∈ meridianOpenCapMinus} :=
      isOpen_meridianOpenCapMinus.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hp] with q hq
    dsimp only [close]
    have hnotp : q.1 ∉ meridianCapPlus := fun hp' =>
      Set.disjoint_left.mp disjoint_meridianOpenCapPlus_minus (meridianCapPlus_subset_open hp') hq
    rw [if_neg hnotp]
    by_cases hc : q.1 ∈ meridianCapMinus
    · exact if_pos hc
    · rw [if_neg hc]
      exact (hTubeMinus_collar q ⟨hq, hc⟩).symm
  have hClose_eq_base (p : Euc 3 × Euc2)
      (hp : p.1 ∉ meridianCapPlus) (hm : p.1 ∉ meridianCapMinus) :
      close =ᶠ[𝓝 p] base := by
    have hopen : IsOpen {q : Euc 3 × Euc2 | q.1 ∉ meridianCapPlus ∧ q.1 ∉ meridianCapMinus} :=
      (isClosed_meridianCapPlus.isOpen_compl.preimage continuous_fst).inter
        (isClosed_meridianCapMinus.isOpen_compl.preimage continuous_fst)
    filter_upwards [hopen.mem_nhds ⟨hp, hm⟩] with q ⟨hqp, hqm⟩
    dsimp only [close]
    rw [if_neg hqp, if_neg hqm]
  have hClose_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ close := by
    intro p
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hp : p.1 ∈ meridianCapPlus
    · exact hTubePlus_sm.contMDiffAt.congr_of_eventuallyEq
        (hClose_eq_plus p (meridianCapPlus_subset_open hp))
    · by_cases hm : p.1 ∈ meridianCapMinus
      · exact hTubeMinus_sm.contMDiffAt.congr_of_eventuallyEq
          (hClose_eq_minus p (meridianCapMinus_subset_open hm))
      · exact hBase_sm.contMDiffAt.congr_of_eventuallyEq (hClose_eq_base p hp hm)
  have hCollar : ∀ p : Euc 3 × Euc2,
      (1 - ρ ^ 2) / (1 + ρ ^ 2) - η < p.1 2 →
      p.1 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2) + η →
      patch p = close p := by
    intro p hlo hhi
    have hnotp : p.1 ∉ meridianCapPlus := fun hp =>
      not_lt.mpr (meridianOpenCapPlus_coord2_lt_half (meridianCapPlus_subset_open hp)).le
        (hHeight_lo.trans hlo)
    have hnotm : p.1 ∉ meridianCapMinus := fun hm =>
      not_lt.mpr (meridianOpenCapMinus_coord2_lt_half (meridianCapMinus_subset_open hm)).le
        (hHeight_lo.trans hlo)
    rw [hPatch_collar p hlo hhi]
    dsimp only [close]
    rw [if_neg hnotp, if_neg hnotm]
  have hIncl : Continuous (fun q : SphereS2 × ClosedD2 => (q.1.1, q.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hGermReg (x : SphereS2) (v : ClosedD2) (H : Euc 3 × Euc2 → M)
      (he : close =ᶠ[𝓝 (x.1, v.1)] H)
      (hr : Function.Bijective (fderiv ℝ (chartAt Euc4 (H (x.1, v.1)) ∘ fun z : Euc4 =>
        H (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (close (x.1, v.1)) ∘ fun z : Euc4 =>
        close (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    let L : Euc4 → Euc 3 × Euc2 := fun z =>
      (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    let z := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hz : L z = (x.1, v.1) := by
      dsimp only [L, z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_at_coord]
    have hL : Continuous L :=
      ((sphereLocalParam4D_contDiff x).continuous.comp euc4FstCLM.continuous).prodMk euc4SndCLM.continuous
    have he' : close ∘ L =ᶠ[𝓝 z] H ∘ L := he.comp_tendsto (hz ▸ hL.continuousAt)
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (close (x.1, v.1)) ∘ close ∘ L) z)
    rw [he.eq_of_nhds, (he'.fun_comp (chartAt Euc4 (H (x.1, v.1)))).fderiv_eq]
    exact hr
  have hClose_reg : ∀ (x : SphereS2) (v : ClosedD2), x.1 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2) →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (close (x.1, v.1)) ∘ fun z : Euc4 =>
        close (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v _
    by_cases hp : x.1 ∈ meridianCapPlus
    · exact hGermReg x v tubePlus (hClose_eq_plus _ (meridianCapPlus_subset_open hp)) (hTubePlus_reg x v hp)
    · by_cases hm : x.1 ∈ meridianCapMinus
      · exact hGermReg x v tubeMinus (hClose_eq_minus _ (meridianCapMinus_subset_open hm)) (hTubeMinus_reg x v hm)
      · refine hGermReg x v base (hClose_eq_base _ hp hm) ?_
        let f : Euc4 → Euc4 := fun z =>
          modelMeridianExt (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        let z := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
        have hf : ContDiff ℝ ∞ f := modelMeridianExt_contDiff.comp
          (((sphereLocalParam4D_contDiff x).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
        have hfz : f z = modelMeridianExt (x.1, v.1) := by
          dsimp only [f, z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_at_coord]
        have hball : f z ∈ Metric.ball (0 : Euc4) (29 / 5) := by
          rw [hfz, Metric.mem_ball, dist_zero_right]
          exact modelMeridianExt_norm_lt_twenty_nine_fifths x v
        simpa only [base, f, hfz] using
          chart_comp_regular_on_ball6 hU hBall hφ_sm hφ_reg hf.contDiffAt hball
            (modelMeridianExt_bij_fderiv x v)
  have hGermInj (p : SphereS2 × ClosedD2) (H : Euc 3 × Euc2 → M)
      (he : close =ᶠ[𝓝 (p.1.1, p.2.1)] H)
      (hi : ∃ W ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => H (q.1.1, q.2.1)) W) :
      ∃ W ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => close (q.1.1, q.2.1)) W := by
    obtain ⟨W, hW, hi⟩ := hi
    have hEq : ∀ᶠ q in 𝓝 p, close (q.1.1, q.2.1) = H (q.1.1, q.2.1) := hIncl.continuousAt he
    refine ⟨W ∩ {q | close (q.1.1, q.2.1) = H (q.1.1, q.2.1)}, inter_mem hW hEq,
      fun a ha b hb hab => hi ha.1 hb.1 (ha.2.symm.trans (hab.trans hb.2))⟩
  have hClose_inj : ∀ p : SphereS2 × ClosedD2, p.1.1 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2) →
      ∃ W ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => close (q.1.1, q.2.1)) W := by
    intro p _
    by_cases hp : p.1.1 ∈ meridianCapPlus
    · exact hGermInj p tubePlus (hClose_eq_plus _ (meridianCapPlus_subset_open hp)) (hTubePlus_inj p hp)
    · by_cases hm : p.1.1 ∈ meridianCapMinus
      · exact hGermInj p tubeMinus (hClose_eq_minus _ (meridianCapMinus_subset_open hm)) (hTubeMinus_inj p hm)
      · refine hGermInj p base (hClose_eq_base _ hp hm) ⟨Set.univ, Filter.univ_mem, ?_⟩
        intro a _ b _ hab
        have ha : modelMeridianExt (a.1.1, a.2.1) ∈ Metric.ball (0 : Euc4) (29 / 5) :=
          modelMeridianClosureSphere_mem_ball_twenty_nine_fifths ⟨a, rfl⟩
        have hb : modelMeridianExt (b.1.1, b.2.1) ∈ Metric.ball (0 : Euc4) (29 / 5) :=
          modelMeridianClosureSphere_mem_ball_twenty_nine_fifths ⟨b, rfl⟩
        dsimp only [base] at hab
        rw [extendChartFromBallSix_eq ha, extendChartFromBallSix_eq hb] at hab
        exact modelMeridianExt_injective_on_product
          (hφ_inj (hBall (Metric.ball_subset_ball (by norm_num) ha))
            (hBall (Metric.ball_subset_ball (by norm_num) hb)) hab)
  have hG'_B_avoid : Disjoint (Set.range G'_B.framing) (OG.obstacleWExt ∪ G.bodyCarrier) :=
    G'_B.disjoint_K.union_right hG'_B_body
  have hClose_avoid : Disjoint
      ((fun q : SphereS2 × ClosedD2 => close (q.1.1, q.2.1)) ''
        {p : SphereS2 × ClosedD2 | p.1.1 2 < (1 - ρ ^ 2) / (1 + ρ ^ 2)})
      (OG.obstacleWExt ∪ G.bodyCarrier) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_lt, rfl⟩ hObs
    by_cases hp : p.1.1 ∈ meridianCapPlus
    · have hval : close (p.1.1, p.2.1) = tubePlus (p.1.1, p.2.1) := if_pos hp
      rw [hval] at hObs
      have hmem := hTubePlus_img ⟨p, hp, rfl⟩
      rcases hmem with hN | hG
      · exact Set.disjoint_left.mp hNPlus_avoid hN hObs
      · exact Set.disjoint_left.mp hG'_B_avoid hG hObs
    · by_cases hm : p.1.1 ∈ meridianCapMinus
      · have hval : close (p.1.1, p.2.1) = tubeMinus (p.1.1, p.2.1) := by
          dsimp only [close]; rw [if_neg hp, if_pos hm]
        rw [hval] at hObs
        have hmem := hTubeMinus_img ⟨p, hm, rfl⟩
        rcases hmem with hN | hG
        · exact Set.disjoint_left.mp hNMinus_avoid hN hObs
        · exact Set.disjoint_left.mp hG'_B_avoid hG hObs
      · have hball29 : modelMeridianExt (p.1.1, p.2.1) ∈ Metric.ball (0 : Euc4) (29 / 5) :=
          modelMeridianClosureSphere_mem_ball_twenty_nine_fifths ⟨p, rfl⟩
        have hval : close (p.1.1, p.2.1) = φ (modelMeridianClosureSphere.framing p) := by
          dsimp only [close, base]
          rw [if_neg hp, if_neg hm, extendChartFromBallSix_eq hball29]
          rfl
        rw [hval] at hObs
        have hmatch := hChartMatch ⟨⟨modelMeridianClosureSphere.framing p, ⟨p, hp_lt, rfl⟩, rfl⟩, hObs⟩
        rcases hmatch with ⟨z, ⟨hz_union, hz_ball⟩, hz_eq⟩
        have hp_ball6 : modelMeridianClosureSphere.framing p ∈ Metric.ball (0 : Euc4) 6 :=
          Metric.ball_subset_ball (by norm_num) hball29
        have hzeq : z = modelMeridianClosureSphere.framing p :=
          hφ_inj (hBall hz_ball) (hBall hp_ball6) hz_eq
        rw [hzeq] at hz_union
        rcases hz_union with (hCol | hA) | hB
        · exact Set.disjoint_left.mp modelMeridianClosureSphere_disjoint_twistedClosedCollarDomain
            ⟨p, rfl⟩ hCol
        · exact Set.disjoint_left.mp modelMeridianClosureSphere_disjoint_thinModelSheetA'Open
            ⟨p, rfl⟩ hA
        · rcases (modelMeridianClosureSphere_thinModelSheetB_subset_caps p.1 p.2 hB).1 with hcp | hcm
          · exact hp hcp
          · exact hm hcm
  -- Invoke `stage1MeridianClosure_of_smooth_closing_disc` and `Stage1MeridianClosure.exists_sphere`!
  obtain ⟨C, hC_center, hC_rad, hC_range⟩ :=
    stage1MeridianClosure_of_smooth_closing_disc (body := G.bodyCarrier) (K_ext := OG.obstacleWExt)
      G.stage center ρ η hρ hη hSmall hClear patch close hPatch_sm hClose_sm hCollar
      hPatch_meridian hPatch_reg hClose_reg hPatch_inj hClose_inj hPatch_avoid hClose_avoid
  obtain ⟨S_W, hTrans, hS_range⟩ := C.exists_sphere G hFin
  refine ⟨C, S_W, hC_center, hC_rad, hTrans, ?_⟩
  rw [hS_range, hC_range]
  rintro y (⟨p, hp, rfl⟩ | ⟨p, _, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
  · by_cases hp : p.1.1 ∈ meridianCapPlus
    · have hval : close (p.1.1, p.2.1) = tubePlus (p.1.1, p.2.1) := if_pos hp
      rw [hval]
      rcases hTubePlus_img ⟨p, hp, rfl⟩ with hN | hG
      · exact Or.inl (Or.inl (Or.inr hN))
      · exact Or.inr hG
    · by_cases hm : p.1.1 ∈ meridianCapMinus
      · have hval : close (p.1.1, p.2.1) = tubeMinus (p.1.1, p.2.1) := by
          dsimp only [close]; rw [if_neg hp, if_pos hm]
        rw [hval]
        rcases hTubeMinus_img ⟨p, hm, rfl⟩ with hN | hG
        · exact Or.inl (Or.inr hN)
        · exact Or.inr hG
      · have hball29 : modelMeridianExt (p.1.1, p.2.1) ∈ Metric.ball (0 : Euc4) (29 / 5) :=
          modelMeridianClosureSphere_mem_ball_twenty_nine_fifths ⟨p, rfl⟩
        have hval : close (p.1.1, p.2.1) = φ (modelMeridianClosureSphere.framing p) := by
          dsimp only [close, base]
          rw [if_neg hp, if_neg hm, extendChartFromBallSix_eq hball29]
          rfl
        rw [hval]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨modelMeridianClosureSphere.framing p, ⟨p, rfl⟩, rfl⟩)))

end Prop16_2Bridge

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.smoothTwistedHeight
#print axioms Poincare4DModern.Core.smoothTwistedHeight_contDiff
#print axioms Poincare4DModern.Core.smoothTwistedHeight_eq_three_halves
#print axioms Poincare4DModern.Core.smoothTwistedHeight_eq_neg_one
#print axioms Poincare4DModern.Core.smoothTwistedHeight_ge_neg_one
#print axioms Poincare4DModern.Core.smoothTwistedHeight_le_three_halves
#print axioms Poincare4DModern.Core.smoothTwistedHeight_approx_twistedHeightThin_sharp
#print axioms Poincare4DModern.Core.smoothTwistedHeight_approx_twistedHeightThin
#print axioms Poincare4DModern.Core.modelMeridianExt_contDiff
#print axioms Poincare4DModern.Core.modelMeridianExt_injective_on_product
#print axioms Poincare4DModern.Core.modelMeridianExt_bij_fderiv
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_bij_fderiv
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_injective
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_core_injective
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_disjoint_twistedClosedCollarDomain
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_disjoint_twistedCollarDomain
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_disjoint_thinModelSheetA'Open
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_disjoint_planeA'
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_thinModelSheetB_subset_caps
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_inter_W_int_core_unique
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_inter_planeB_two_points
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_mem_ball_twenty_nine_fifths
#print axioms Poincare4DModern.Core.modelMeridianClosureSphere_mem_ball_six
#print axioms Poincare4DModern.Core.extendChartFromBallSix_contMDiff
#print axioms Poincare4DModern.Core.exists_prop16_2_meridianSphere_avoiding_obstacleWExt_of_chart_and_B_dual
