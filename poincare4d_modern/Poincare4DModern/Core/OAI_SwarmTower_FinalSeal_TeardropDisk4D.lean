import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropChart4D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frontier #5 Final Seal — Module 5: Controlled Smooth Profile, Rounded Teardrop Star-Shaped Disk & Orthogonal Framing (`OAI_SwarmTower_FinalSeal_TeardropDisk4D`)

Builds self-contained, zero-`sorry` Euclidean 4D resolution & teardrop disk geometry directly atop
`OAI_SwarmTower_FinalSeal_TeardropChart4D`:

1. **Section 1 — Controlled Even Convex Profile `fsSmoothAbs t`** (`0 < t`):
   - `fsOddTransition t s := smoothTransition (s / t) - smoothTransition (-s / t)` (`|g| ≤ 1`, odd).
   - `fsSmoothAbs t s := (t - ∫ u in 0..t, smoothTransition (u / t)) + ∫ u in 0..s, fsOddTransition t u`.
   - Proves `ContDiff ℝ ∞`, `HasDerivAt`, `|deriv| ≤ 1`, evenness, `fsSmoothAbs t s = |s|` for
     `|s| ≥ t`, `0 < fsSmoothAbs t 0 < t`, strict `|s| < fsSmoothAbs t s` for `|s| < t`, and
     `fsSmoothAbs t s ≤ max t |s| ≤ |s| + t`.
   - Drop-in `fsResCyl t`, `fsThickRes t`, `fsCapParam t` with exact cone agreement outside `[-t, t]`,
     exact cap agreement `fsThickRes t ((radialDirection z, 0), 1 - ‖z‖) = fsCapParam t z`,
     `ThickeningAt (fsThickRes t) (fsResCyl t)`, and `EmbeddingOn (fsResCyl t) univ`.
2. **Section 2 — Uniform Star-Shapedness of the Rounded Neck & Star-Shapedness of `fsKinkTeardropInt`**:
   - Proves `(fsBridgeX α β - 3/4) * Y'(s) - fsBridgeY α β * X'(s) ≥ 5/32 > 0` across `|s| ≤ t`
     for all `0 < t ≤ 1/64` using `fsSmoothAbs t`.
   - Proves `fsKinkTeardropInt` is strictly star-shaped around `(0, 3/4)`: for any `w : ℂ` with
     `1/2 < 3/4 + w.re ≤ 1` and `(1 - x)(2 x - 1)² ≥ x y²` (covering BOTH the outer teardrop curve
     AND the rounded bridge!), `fsToTeardropPlane (c • w) ∈ fsKinkTeardropInt` for every `c ∈ [0, 1)`.
   - Proves `fsToTeardropPlane (c • γ v)` is 100% disjoint from `range (kinkCoreRaw σ)`,
     `fsKinkSymChart σ '' (fsCapParam t '' closedUnitDisk)`, and
     `fsKinkSymChart σ '' (fsResCyl t '' closedStrip r)`.
3. **Section 3 — Explicit `C^∞` Star-Shaped Planar Disk Builder (`fsStarDisk_exists`)**:
   - For any smooth closed curve `γ : unitCircle → ℂ` with `r₀ < ‖γ v‖`, positive winding velocity
     `0 < fsCurveWindingDeriv γ s`, and unique positive-real crossing `v₀`, constructs `d : ℂ → ℂ`
     with `DiffeoOn d closedUnitDisk`, `d v = γ v` on `S¹`, `d '' ball 0 1 ⊆ {c • γ v | 0 ≤ c < 1}`,
     and exact controllable radial speed `d (r • v) = (1 + M * (r - 1)) • γ v` near `r = 1`.
4. **Section 4 — Orthogonal-Plane Normal Framing & Elementary `GL⁺(2, ℝ)` Nullhomotopy**:
   - Proves `fs_nullhomotopic_pos_col1_det`: any continuous loop `M : unitCircle → ℂ →L[ℝ] ℂ` with
     `(M u 1).re > 0` and `det (M u) > 0` is nullhomotopic in `isomorphismLocus ℂ ℂ`.
   - Proves exact `fsKinkNormalPlane` surface-tangent derivative formula along BOTH the outer
     teardrop curve and the rounded neck (`Re z₁ > 0` everywhere!), plus `fsThickRes` normal
     derivatives at `u = 1` on the neck (`Im z₂` sign matches `σ`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module MeasureTheory
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Controlled Even Smooth `|s|` Profile `fsSmoothAbs` -/

section ControlledProfile

/-- Odd `C^∞` transition function equal to `smoothTransition (s / t)` for `s ≥ 0`
and `-smoothTransition (-s / t)` for `s ≤ 0`. -/
def fsOddTransition (t s : ℝ) : ℝ :=
  Real.smoothTransition (s / t) - Real.smoothTransition (-s / t)

lemma contDiff_fsOddTransition (t : ℝ) : ContDiff ℝ ∞ (fsOddTransition t) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const t)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const t))

lemma fsOddTransition_neg (t s : ℝ) : fsOddTransition t (-s) = -fsOddTransition t s := by
  unfold fsOddTransition; simp [neg_neg]

lemma fsOddTransition_zero (t : ℝ) : fsOddTransition t 0 = 0 := by
  unfold fsOddTransition; simp

private lemma fs_cont_st : Continuous Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous

lemma fsOddTransition_of_nonneg {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    fsOddTransition t s = Real.smoothTransition (s / t) := by
  unfold fsOddTransition
  have hz : Real.smoothTransition (-s / t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
  rw [hz, sub_zero]

lemma fsOddTransition_of_nonpos {t s : ℝ} (ht : 0 < t) (hs : s ≤ 0) :
    fsOddTransition t s = -Real.smoothTransition (-s / t) := by
  unfold fsOddTransition
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs ht.le), zero_sub]

lemma fsOddTransition_eq_one {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    fsOddTransition t s = 1 := by
  rw [fsOddTransition_of_nonneg ht (by linarith),
    Real.smoothTransition.one_of_one_le ((one_le_div ht).mpr hs)]

lemma fsOddTransition_eq_neg_one {t s : ℝ} (ht : 0 < t) (hs : s ≤ -t) :
    fsOddTransition t s = -1 := by
  rw [fsOddTransition_of_nonpos ht (by linarith),
    Real.smoothTransition.one_of_one_le ((one_le_div ht).mpr (by linarith))]

lemma fsOddTransition_abs_le_one {t s : ℝ} (ht : 0 < t) : |fsOddTransition t s| ≤ 1 := by
  rcases le_or_gt 0 s with hs | hs
  · rw [fsOddTransition_of_nonneg ht hs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [fsOddTransition_of_nonpos ht hs.le, abs_neg,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

lemma fsOddTransition_bounds {t s : ℝ} (ht : 0 < t) :
    -1 ≤ fsOddTransition t s ∧ fsOddTransition t s ≤ 1 :=
  abs_le.mp (fsOddTransition_abs_le_one ht)

/-- Even `C^∞` convex profile approximating `|s|`, agreeing identically with `|s|` for `|s| ≥ t`,
and satisfying `|deriv (fsSmoothAbs t) s| ≤ 1` everywhere! -/
def fsSmoothAbs (t s : ℝ) : ℝ :=
  (t - ∫ u in (0 : ℝ)..t, Real.smoothTransition (u / t)) +
    ∫ u in (0 : ℝ)..s, fsOddTransition t u

lemma hasDerivAt_fsSmoothAbs (t s : ℝ) :
    HasDerivAt (fsSmoothAbs t) (fsOddTransition t s) s := by
  unfold fsSmoothAbs
  have hc : Continuous (fsOddTransition t) := (contDiff_fsOddTransition t).continuous
  have hi : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, fsOddTransition t u) (fsOddTransition t s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
  simpa using hi.const_add (t - ∫ u in (0 : ℝ)..t, Real.smoothTransition (u / t))

lemma deriv_fsSmoothAbs (t s : ℝ) : deriv (fsSmoothAbs t) s = fsOddTransition t s :=
  (hasDerivAt_fsSmoothAbs t s).deriv

lemma contDiff_fsSmoothAbs (t : ℝ) : ContDiff ℝ ∞ (fsSmoothAbs t) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    change ContDiff ℝ 0 (fsSmoothAbs t)
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_fsSmoothAbs t s).continuousAt
  | succ m =>
    change ContDiff ℝ ((m : ℕ∞) + 1) (fsSmoothAbs t)
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_fsSmoothAbs t s).differentiableAt, ?_, ?_⟩
    · simp
    · have hEq : deriv (fsSmoothAbs t) = fsOddTransition t := funext (deriv_fsSmoothAbs t)
      rw [hEq]
      exact (contDiff_fsOddTransition t).of_le (WithTop.coe_le_coe.mpr le_top)

lemma smoothAt_fsSmoothAbs (t s : ℝ) : SmoothAt (fsSmoothAbs t) s :=
  SmoothAt.of_contDiff (contDiff_fsSmoothAbs t)

lemma fsSmoothAbs_neg (t s : ℝ) : fsSmoothAbs t (-s) = fsSmoothAbs t s := by
  unfold fsSmoothAbs
  congr 1
  have h1 : ∫ u in (0 : ℝ)..(-s), fsOddTransition t u =
      -∫ u in (0 : ℝ)..s, fsOddTransition t (-u) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (fsOddTransition t)
    simp only [neg_zero] at hcomp
    have hsym := intervalIntegral.integral_symm (f := fsOddTransition t)
      (μ := volume) (0 : ℝ) (-s)
    linarith
  rw [h1]
  simp only [fsOddTransition_neg, intervalIntegral.integral_neg, neg_neg]

lemma fsSmoothAbs_eq_of_ge {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    fsSmoothAbs t s = s := by
  unfold fsSmoothAbs
  have hc : Continuous (fsOddTransition t) := (contDiff_fsOddTransition t).continuous
  have hsplit : (∫ u in (0 : ℝ)..s, fsOddTransition t u) =
      (∫ u in (0 : ℝ)..t, fsOddTransition t u) + (∫ u in t..s, fsOddTransition t u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t s)).symm
  rw [hsplit]
  have h1 : (∫ u in (0 : ℝ)..t, fsOddTransition t u) =
      ∫ u in (0 : ℝ)..t, Real.smoothTransition (u / t) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.le] at hu
    exact fsOddTransition_of_nonneg ht hu.1
  have h2 : (∫ u in t..s, fsOddTransition t u) = s - t := by
    have hcon : (∫ u in t..s, fsOddTransition t u) = ∫ _ in t..s, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs] at hu
      exact fsOddTransition_eq_one ht hu.1
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [h1, h2]; ring

lemma fsSmoothAbs_agreesOutside {t s : ℝ} (ht : 0 < t) (hs : t ≤ |s|) :
    fsSmoothAbs t s = |s| := by
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0] at hs ⊢; exact fsSmoothAbs_eq_of_ge ht hs
  · rw [abs_of_neg h0] at hs ⊢; rw [← fsSmoothAbs_neg]; exact fsSmoothAbs_eq_of_ge ht hs

lemma fsSmoothAbs_sub_eq_integral {t s : ℝ} (ht : 0 < t) (hs0 : 0 ≤ s) (_hst : s ≤ t) :
    fsSmoothAbs t s - s = ∫ u in s..t, (1 - Real.smoothTransition (u / t)) := by
  have hc : Continuous (fun u : ℝ => Real.smoothTransition (u / t)) :=
    fs_cont_st.comp (continuous_id.div_const t)
  have hsub : fsSmoothAbs t s = t - ∫ u in s..t, Real.smoothTransition (u / t) := by
    unfold fsSmoothAbs
    have h1 : (∫ u in (0 : ℝ)..s, fsOddTransition t u) =
        ∫ u in (0 : ℝ)..s, Real.smoothTransition (u / t) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs0] at hu
      exact fsOddTransition_of_nonneg ht hu.1
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
    linarith
  rw [hsub, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable s t),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma fsSmoothAbs_gt_abs {t s : ℝ} (ht : 0 < t) (hs : |s| < t) :
    |s| < fsSmoothAbs t s := by
  suffices ∀ x : ℝ, 0 ≤ x → x < t → x < fsSmoothAbs t x by
    rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs ⊢; exact this s h0 hs
    · rw [abs_of_neg h0] at hs ⊢; rw [← fsSmoothAbs_neg]; exact this (-s) (by linarith) hs
  intro x hx0 hxt
  have heq := fsSmoothAbs_sub_eq_integral ht hx0 hxt.le
  set m := (x + t) / 2
  have hxm : x < m := by dsimp only [m]; linarith
  have hmt : m < t := by dsimp only [m]; linarith
  have hst_lt : Real.smoothTransition (m / t) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one ((div_lt_one ht).mpr hmt)
  have hc : Continuous (fun u : ℝ => 1 - Real.smoothTransition (u / t)) :=
    continuous_const.sub (fs_cont_st.comp (continuous_id.div_const t))
  have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable x m) (hc.intervalIntegrable m t)).symm
  have hI1 : (m - x) * (1 - Real.smoothTransition (m / t)) ≤
      ∫ u in x..m, (1 - Real.smoothTransition (u / t)) := by
    have hconst : (m - x) * (1 - Real.smoothTransition (m / t)) =
        ∫ _ in x..m, (1 - Real.smoothTransition (m / t)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hxm.le intervalIntegrable_const
      (hc.intervalIntegrable x m) fun u hu => ?_
    have : Real.smoothTransition (u / t) ≤ Real.smoothTransition (m / t) :=
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right hu.2 ht.le)
    linarith
  have hI2 : 0 ≤ ∫ u in m..t, (1 - Real.smoothTransition (u / t)) :=
    intervalIntegral.integral_nonneg hmt.le fun u _ => by
      linarith [Real.smoothTransition.le_one (u / t)]
  have hpos : 0 < (m - x) * (1 - Real.smoothTransition (m / t)) :=
    mul_pos (by linarith) (by linarith)
  linarith

lemma fsSmoothAbs_ge_abs {t s : ℝ} (ht : 0 < t) : |s| ≤ fsSmoothAbs t s := by
  rcases lt_or_ge |s| t with h | h
  · exact (fsSmoothAbs_gt_abs ht h).le
  · rw [fsSmoothAbs_agreesOutside ht h]

lemma fsSmoothAbs_pos {t s : ℝ} (ht : 0 < t) : 0 < fsSmoothAbs t s := by
  rcases lt_or_ge |s| t with h | h
  · exact (abs_nonneg s).trans_lt (fsSmoothAbs_gt_abs ht h)
  · rw [fsSmoothAbs_agreesOutside ht h]; linarith

lemma fsSmoothAbs_zero_lt {t : ℝ} (ht : 0 < t) : fsSmoothAbs t 0 < t := by
  unfold fsSmoothAbs
  rw [intervalIntegral.integral_same, add_zero]
  have hc : Continuous (fun u : ℝ => Real.smoothTransition (u / t)) :=
    fs_cont_st.comp (continuous_id.div_const t)
  set m := t / 2
  have hm0 : 0 < m := half_pos ht
  have hmt : m < t := half_lt_self ht
  have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 m) (hc.intervalIntegrable m t)).symm
  have hI1 : 0 ≤ ∫ u in (0 : ℝ)..m, Real.smoothTransition (u / t) :=
    intervalIntegral.integral_nonneg hm0.le fun u _ => Real.smoothTransition.nonneg _
  have hI2 : (t - m) * Real.smoothTransition (m / t) ≤
      ∫ u in m..t, Real.smoothTransition (u / t) := by
    have hconst : (t - m) * Real.smoothTransition (m / t) =
        ∫ _ in m..t, Real.smoothTransition (m / t) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hmt.le intervalIntegrable_const
      (hc.intervalIntegrable m t) fun u hu =>
        Real.smoothTransition.monotone (div_le_div_of_nonneg_right hu.1 ht.le)
  have hpos_m : 0 < Real.smoothTransition (m / t) :=
    Real.smoothTransition.pos_of_pos (div_pos hm0 ht)
  linarith [mul_pos (by linarith : 0 < t - m) hpos_m]

lemma fsSmoothAbs_le_of_abs_le {t s : ℝ} (ht : 0 < t) (hs : |s| ≤ t) :
    fsSmoothAbs t s ≤ t := by
  suffices ∀ x : ℝ, 0 ≤ x → x ≤ t → fsSmoothAbs t x ≤ t by
    rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs; exact this s h0 hs
    · rw [abs_of_neg h0] at hs; rw [← fsSmoothAbs_neg]; exact this (-s) (by linarith) hs
  intro x hx0 hxt
  have heq := fsSmoothAbs_sub_eq_integral ht hx0 hxt
  have hle : ∫ u in x..t, (1 - Real.smoothTransition (u / t)) ≤ t - x := by
    have hconst : t - x = ∫ _ in x..t, (1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hconst]
    have hc : Continuous (fun u : ℝ => 1 - Real.smoothTransition (u / t)) :=
      continuous_const.sub (fs_cont_st.comp (continuous_id.div_const t))
    refine intervalIntegral.integral_mono_on hxt (hc.intervalIntegrable x t)
      intervalIntegrable_const fun u _ => by linarith [Real.smoothTransition.nonneg (u / t)]
  linarith

lemma fsSmoothAbs_upperBound {t s : ℝ} (ht : 0 < t) : fsSmoothAbs t s ≤ |s| + t := by
  rcases le_or_gt |s| t with h | h
  · linarith [fsSmoothAbs_le_of_abs_le ht h, abs_nonneg s]
  · rw [fsSmoothAbs_agreesOutside ht h.le]; linarith

/-- Controlled resolution cylinder using `fsSmoothAbs t`. -/
def fsResCyl (t : ℝ) (x : openCylinder) : complexTwoSpace :=
  (fsSmoothAbs t x.2 • x.1.val, x.2 • x.1.val)

/-- Controlled thickened resolution using `fsSmoothAbs t`. -/
def fsThickRes (t : ℝ) (y : openCylinder × ℂ) : complexTwoSpace :=
  ((fsSmoothAbs t y.1.2 * (1 - y.2.re)) • y.1.1.val,
    toComplex y.1.2 y.2.im * y.1.1.val)

/-- Controlled `.first` thimble cap using `fsSmoothAbs t 0`. -/
def fsCapParam (t : ℝ) (z : ℂ) : complexTwoSpace :=
  (fsSmoothAbs t 0 • z, 0)

/-- Inverse resolution coordinates for `fsThickRes t`. -/
def fsResCoords (t : ℝ) (z : complexTwoSpace) : openCylinder × ℂ :=
  ((radialDirection z.1, (rotatingCoordinate z).re),
    toComplex (1 - ‖z.1‖ * (fsSmoothAbs t (rotatingCoordinate z).re)⁻¹) (rotatingCoordinate z).im)

lemma fsResCyl_of_cone {t : ℝ} (ht : 0 < t) {x : openCylinder} (hx : t ≤ |x.2|) :
    fsResCyl t x = resolutionCylinder 0 x := by
  unfold fsResCyl resolutionCylinder
  have h0 : smoothedAbs 0 x.2 = |x.2| := by simp [smoothedAbs]
  rw [h0, fsSmoothAbs_agreesOutside ht hx]

lemma norm_fsResCyl_le {t : ℝ} (ht : 0 < t) (x : openCylinder) :
    ‖fsResCyl t x‖ ≤ |x.2| + t := by
  change max ‖fsSmoothAbs t x.2 • x.1.val‖ ‖x.2 • x.1.val‖ ≤ |x.2| + t
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (fsSmoothAbs_pos ht).le, Real.norm_eq_abs,
    x.1.unit, mul_one, mul_one]
  exact max_le (fsSmoothAbs_upperBound ht) (by linarith)

lemma norm_fsCapParam_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖fsCapParam t z‖ ≤ t := by
  change max ‖fsSmoothAbs t 0 • z‖ ‖(0 : ℂ)‖ ≤ t
  rw [norm_smul, Real.norm_of_nonneg (fsSmoothAbs_pos ht).le, norm_zero]
  refine max_le ?_ ht.le
  have h1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
  have h2 : fsSmoothAbs t 0 ≤ t := (fsSmoothAbs_zero_lt ht).le
  nlinarith [fsSmoothAbs_pos (s := 0) ht]

@[simp] lemma fsThickRes_zero (t : ℝ) (y : openCylinder) :
    fsThickRes t (y, 0) = fsResCyl t y := by
  simp [fsThickRes, fsResCyl]

lemma fsThickRes_eq_fsCapParam (t : ℝ) (z : ℂ) :
    fsThickRes t ((radialDirection z, 0), (1 - (‖z‖ : ℂ))) = fsCapParam t z := by
  simp only [fsThickRes, fsCapParam]
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_sub_cancel, mul_smul,
    scale_radialDirection]
  simp

lemma fsResCoords_left {t : ℝ} (ht : 0 < t) {y : openCylinder × ℂ} (hy : y.2.re < 1) :
    fsResCoords t (fsThickRes t y) = y := by
  rcases y with ⟨⟨x, d⟩, z⟩
  let m := fsSmoothAbs t d * (1 - z.re)
  have hm : 0 < m := mul_pos (fsSmoothAbs_pos ht) (sub_pos.mpr hy)
  have he : radialDirection (fsThickRes t ((x, d), z)).1 = x :=
    radialDirection_fromPolar (q := (x, m)) hm
  have hr : ‖(fsThickRes t ((x, d), z)).1‖ = m :=
    norm_fromPolar (q := (x, m)) hm.le
  have hj : rotatingCoordinate (fsThickRes t ((x, d), z)) = toComplex d z.im := by
    simp only [rotatingCoordinate, fsThickRes] at he ⊢
    rw [he]; exact mul_inv_cancel_right₀ (unitSphere.ne x) _
  unfold fsResCoords
  rw [he, hr, hj, toComplex_re, toComplex_im,
    show m = fsSmoothAbs t d * (1 - z.re) from rfl, mul_comm (fsSmoothAbs t d) (1 - z.re),
    mul_inv_cancel_right₀ (fsSmoothAbs_pos ht).ne', sub_sub_cancel, toComplex_pair]

lemma smoothAt_fsResCoords {t : ℝ} (ht : 0 < t) {z : complexTwoSpace} (hz : z.1 ≠ 0) :
    SmoothAt (fsResCoords t) z := by
  have hg : SmoothAt rotatingCoordinate z := by
    have e := unitSphere.ne (radialDirection z.1)
    unfold rotatingCoordinate; fun_prop (disch := assumption)
  have hr : ∀ s, SmoothAt (fsSmoothAbs t) s := smoothAt_fsSmoothAbs t
  suffices ∀ f : complexTwoSpace → ℂ, SmoothAt f z →
      SmoothAt (fun u => ((radialDirection u.1, (f u).re),
        toComplex (1 - ‖u.1‖ * (fsSmoothAbs t (f u).re)⁻¹) (f u).im)) z from this _ hg
  intro f hf
  have hne : fsSmoothAbs t (f z).re ≠ 0 := (fsSmoothAbs_pos ht).ne'
  fun_prop (disch := assumption)

lemma fsThickRes_thickening {t : ℝ} (ht : 0 < t) (x : openCylinder) :
    ThickeningAt (fsThickRes t) (fsResCyl t) x := by
  have hsm : ∀ s, SmoothAt (fsSmoothAbs t) s := smoothAt_fsSmoothAbs t
  have hv : LeftInverseGerm (fsThickRes t) (fsResCoords t) (x, 0) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold fsThickRes; fun_prop
    · rw [fsThickRes_zero]
      exact smoothAt_fsResCoords ht (smul_ne_zero (fsSmoothAbs_pos ht).ne' (unitSphere.ne _))
    · exact ((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (by simp : (0 : ℂ).re < 1))).mono fun _ hy => fsResCoords_left ht hy
  exact ⟨hv.immersionAt.localDiffeoAt_of_dim_eq
    (by simp [localDim_split, size_unitCircle, localDim_eq_finrank, Complex.finrank_real_complex]),
    Eventually.of_forall fun _ => fsThickRes_zero t _⟩

lemma fsResCyl_embeddingOn {t : ℝ} (ht : 0 < t) : EmbeddingOn (fsResCyl t) univ := by
  have hsm : ∀ s, SmoothAt (fsSmoothAbs t) s := smoothAt_fsSmoothAbs t
  refine ⟨fun x _ => ?_, fun x _ y _ hEq => ?_⟩
  · have hleft : LeftInverseGerm (fsResCyl t) (Prod.fst ∘ fsResCoords t) x :=
      ⟨by unfold fsResCyl; fun_prop,
       (smoothAt_fsResCoords ht (smul_ne_zero (fsSmoothAbs_pos ht).ne' (unitSphere.ne _))).thenComp
         (SmoothAt.fst _),
       Eventually.of_forall fun u => by
         have h := fsResCoords_left ht (y := (u, 0)) (by simp)
         simp only [fsThickRes_zero] at h
         exact congrArg Prod.fst h⟩
    exact hleft.immersionAt
  · have hx := fsResCoords_left ht (y := (x, 0)) (by simp)
    have hy := fsResCoords_left ht (y := (y, 0)) (by simp)
    simp only [fsThickRes_zero] at hx hy
    exact congrArg Prod.fst (hx.symm.trans ((congrArg (fsResCoords t) hEq).trans hy))

lemma fsCapParam_embeddingOn {t : ℝ} (ht : 0 < t) : EmbeddingOn (fsCapParam t) univ := by
  have hpos : 0 < fsSmoothAbs t 0 := fsSmoothAbs_pos ht
  let inv : complexTwoSpace → ℂ := fun p => (fsSmoothAbs t 0)⁻¹ • p.1
  have hlinv : ∀ z : ℂ, inv (fsCapParam t z) = z := fun z => by
    dsimp only [inv, fsCapParam]
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  refine ⟨fun z _ => ?_, fun x _ y _ h => by simpa [hlinv] using congrArg inv h⟩
  exact LeftInverseGerm.immersionAt (g := inv)
    ⟨by unfold fsCapParam; fun_prop, by dsimp only [inv]; fun_prop, Eventually.of_forall hlinv⟩

lemma fsResCyl_eq_fsCapParam_iff {t : ℝ} (ht : 0 < t) (x : openCylinder) (z : ℂ) :
    fsResCyl t x = fsCapParam t z ↔ x.2 = 0 ∧ z = x.1.val := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [fsResCyl, fsCapParam] at h1 h2
    have hx2 : x.2 = 0 := (smul_eq_zero.mp h2).resolve_right (unitSphere.ne x.1)
    rw [hx2] at h1
    exact ⟨hx2, (smul_right_injective ℂ (fsSmoothAbs_pos ht).ne' h1).symm⟩
  · rintro ⟨hx2, rfl⟩
    simp [fsResCyl, fsCapParam, hx2]

end ControlledProfile

/-! ## Section 2 — Uniform Neck Star-Shapedness & `fsKinkTeardropInt` Star-Shapedness -/

section TeardropStarGeometry

/-- Affine isometric embedding of centered planar coordinates `w = (x - 3/4) + i y`
into `fsKinkTeardropPlane = {Re z₁ = 0 ∧ Im z₂ = 0} ⊂ ℂ × ℂ`. -/
def fsToTeardropPlane (w : ℂ) : complexTwoSpace :=
  (toComplex 0 w.im, toComplex (3 / 4 + w.re) 0)

/-- Inverse projection from `ℂ × ℂ` to centered planar teardrop coordinates `(Re z₂ - 3/4) + i Im z₁`. -/
def fsFromTeardropPlane (p : complexTwoSpace) : ℂ :=
  toComplex (p.2.re - 3 / 4) p.1.im

lemma fsFromTeardropPlane_left (w : ℂ) :
    fsFromTeardropPlane (fsToTeardropPlane w) = w := by
  apply Complex.ext <;> simp [fsFromTeardropPlane, fsToTeardropPlane]

lemma fsToTeardropPlane_right {p : complexTwoSpace} (hp : p ∈ fsKinkTeardropPlane) :
    fsToTeardropPlane (fsFromTeardropPlane p) = p := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [fsToTeardropPlane, fsFromTeardropPlane, hp.1, hp.2]

lemma contDiff_fsToTeardropPlane : ContDiff ℝ ∞ fsToTeardropPlane :=
  (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk Complex.imCLM.contDiff)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.add Complex.reCLM.contDiff).prodMk contDiff_const))

lemma contDiff_fsFromTeardropPlane : ContDiff ℝ ∞ fsFromTeardropPlane :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (((Complex.reCLM.contDiff.comp contDiff_snd).sub contDiff_const).prodMk
      (Complex.imCLM.contDiff.comp contDiff_fst))

lemma fsToTeardropPlane_mem_plane (w : ℂ) : fsToTeardropPlane w ∈ fsKinkTeardropPlane :=
  ⟨by simp [fsToTeardropPlane], by simp [fsToTeardropPlane]⟩

/-- Planar teardrop polynomial `P(x, y) = (1 - x)(2x - 1)² - x y²`. -/
def fsTeardropPoly (x y : ℝ) : ℝ :=
  (1 - x) * (2 * x - 1) ^ 2 - x * y ^ 2

lemma fsToTeardropPlane_mem_int_iff (w : ℂ) :
    fsToTeardropPlane w ∈ fsKinkTeardropInt ↔
      1 / 2 < 3 / 4 + w.re ∧ 3 / 4 + w.re < 1 ∧ 0 < fsTeardropPoly (3 / 4 + w.re) w.im := by
  unfold fsKinkTeardropInt fsToTeardropPlane fsTeardropPoly
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    simp only [toComplex_re, toComplex_im] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    have hpos : 0 < 3 / 4 + w.re := by linarith
    rw [lt_div_iff₀ hpos] at h3
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by simp, by simp⟩, by simpa using h1, by simpa using h2, ?_⟩
    simp only [toComplex_re, toComplex_im]
    have hpos : 0 < 3 / 4 + w.re := by linarith
    rw [lt_div_iff₀ hpos]
    linarith

lemma fsTeardropPoly_on_curve (b : ℝ) :
    fsTeardropPoly (fsTeardropX b) (fsTeardropY b) = 0 := by
  unfold fsTeardropPoly fsTeardropX fsTeardropY
  have hd : b ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]; ring

lemma fsTeardrop_cot_strictMono_pos :
    StrictMonoOn (fun b : ℝ => (fsTeardropX b - 3 / 4) / fsTeardropY b) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · refine ContinuousOn.div ?_ ?_ fun b hb => ?_
    · exact (continuous_iff_continuousAt.mpr fun b =>
        (hasDerivAt_fsTeardropX b).continuousAt.sub continuousAt_const).continuousOn
    · exact (continuous_iff_continuousAt.mpr fun b =>
        (hasDerivAt_fsTeardropY b).continuousAt).continuousOn
    · unfold fsTeardropY
      have hd : 0 < b ^ 2 + 1 := by positivity
      exact div_ne_zero (mul_ne_zero hb.1.ne' (by nlinarith [hb.1, hb.2])) hd.ne'
  · intro b hb
    rw [interior_Ioo] at hb
    have hy_ne : fsTeardropY b ≠ 0 := by
      unfold fsTeardropY
      exact div_ne_zero (mul_ne_zero hb.1.ne' (by nlinarith [hb.1, hb.2])) (by positivity)
    have hd : HasDerivAt (fun s => (fsTeardropX s - 3 / 4) / fsTeardropY s)
        (((-2 * b / (b ^ 2 + 1) ^ 2) * fsTeardropY b -
          (fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2)) /
          (fsTeardropY b) ^ 2) b :=
      ((hasDerivAt_fsTeardropX b).sub_const _).div (hasDerivAt_fsTeardropY b) hy_ne
    rw [hd.deriv]
    refine div_pos ?_ (sq_pos_of_ne_zero hy_ne)
    linarith [fsTeardrop_starShaped_neg b]

lemma fsTeardrop_cot_strictMono_neg :
    StrictMonoOn (fun b : ℝ => (fsTeardropX b - 3 / 4) / fsTeardropY b) (Ioo (-1) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 0) ?_ ?_
  · refine ContinuousOn.div ?_ ?_ fun b hb => ?_
    · exact (continuous_iff_continuousAt.mpr fun b =>
        (hasDerivAt_fsTeardropX b).continuousAt.sub continuousAt_const).continuousOn
    · exact (continuous_iff_continuousAt.mpr fun b =>
        (hasDerivAt_fsTeardropY b).continuousAt).continuousOn
    · unfold fsTeardropY
      exact div_ne_zero (mul_ne_zero hb.2.ne (by nlinarith [hb.1, hb.2])) (by positivity)
  · intro b hb
    rw [interior_Ioo] at hb
    have hy_ne : fsTeardropY b ≠ 0 := by
      unfold fsTeardropY
      exact div_ne_zero (mul_ne_zero hb.2.ne (by nlinarith [hb.1, hb.2])) (by positivity)
    have hd : HasDerivAt (fun s => (fsTeardropX s - 3 / 4) / fsTeardropY s)
        (((-2 * b / (b ^ 2 + 1) ^ 2) * fsTeardropY b -
          (fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2)) /
          (fsTeardropY b) ^ 2) b :=
      ((hasDerivAt_fsTeardropX b).sub_const _).div (hasDerivAt_fsTeardropY b) hy_ne
    rw [hd.deriv]
    refine div_pos ?_ (sq_pos_of_ne_zero hy_ne)
    linarith [fsTeardrop_starShaped_neg b]

private lemma fsTeardropPoly_zero_param {x y : ℝ} (hx1 : 1 / 2 < x) (hx2 : x < 1)
    (hP : fsTeardropPoly x y = 0) :
    ∃ b ∈ Ioo (-1 : ℝ) 1, fsTeardropX b = x ∧ fsTeardropY b = y := by
  have hxpos : 0 < x := by linarith
  set r := Real.sqrt ((1 - x) / x)
  have hr_sq : r ^ 2 = (1 - x) / x := Real.sq_sqrt (div_nonneg (by linarith) hxpos.le)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) hxpos)
  have hr_lt1 : r < 1 := by
    have : r ^ 2 < 1 := by rw [hr_sq, div_lt_one hxpos]; linarith
    nlinarith
  have hx_eq : ∀ b : ℝ, b ^ 2 = r ^ 2 → fsTeardropX b = x := fun b hb => by
    unfold fsTeardropX; rw [hb, hr_sq]; field_simp [hxpos.ne']; ring
  have hy_sq : y ^ 2 = (fsTeardropY r) ^ 2 := by
    unfold fsTeardropPoly at hP
    unfold fsTeardropY
    have hd : r ^ 2 + 1 ≠ 0 := by positivity
    have h1 : y ^ 2 = (1 - x) * (2 * x - 1) ^ 2 / x := by
      rw [eq_div_iff hxpos.ne']; linarith
    rw [h1, div_pow, mul_pow, hr_sq]
    field_simp [hxpos.ne']; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
  · exact ⟨r, ⟨by linarith, hr_lt1⟩, hx_eq r rfl, hy.symm⟩
  · refine ⟨-r, ⟨by linarith, by linarith⟩, hx_eq (-r) (by ring), ?_⟩
    unfold fsTeardropY at hy ⊢
    rw [hy]; ring

/-- **Strict Star-Shapedness of `fsKinkTeardropInt` around `(0, 3/4)`**:
For EVERY `w : ℂ` in the closed teardrop (`1/2 < 3/4 + w.re ≤ 1` and `fsTeardropPoly (3/4 + w.re) w.im ≥ 0`)
and EVERY `c ∈ [0, 1)`, `fsToTeardropPlane (c • w) ∈ fsKinkTeardropInt`! -/
theorem fsKinkTeardropInt_starShaped {w : ℂ}
    (hx1 : 1 / 2 < 3 / 4 + w.re) (hx2 : 3 / 4 + w.re ≤ 1)
    (hP : 0 ≤ fsTeardropPoly (3 / 4 + w.re) w.im)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    fsToTeardropPlane (c • w) ∈ fsKinkTeardropInt := by
  rw [fsToTeardropPlane_mem_int_iff]
  have hre : (c • w).re = c * w.re := by simp [Complex.real_smul]
  have him : (c • w).im = c * w.im := by simp [Complex.real_smul]
  rw [hre, him]
  have hcx1 : 1 / 2 < 3 / 4 + c * w.re := by nlinarith
  have hcx2 : 3 / 4 + c * w.re < 1 := by nlinarith
  refine ⟨hcx1, hcx2, ?_⟩
  by_cases hy0 : w.im = 0
  · rw [hy0, mul_zero]; unfold fsTeardropPoly
    have h1 : 0 < 1 - (3 / 4 + c * w.re) := by linarith
    have h2 : 0 < (2 * (3 / 4 + c * w.re) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  by_cases hu0 : w.re = 0
  · rw [hu0] at hP ⊢; unfold fsTeardropPoly at hP ⊢
    have hcsq : c ^ 2 < 1 := by nlinarith
    have hysq : 0 < w.im ^ 2 := sq_pos_of_ne_zero hy0
    nlinarith
  by_contra hle; push Not at hle
  let φ : ℝ → ℝ := fun t => fsTeardropPoly (3 / 4 + t * w.re) (t * w.im)
  have hφ_cont : Continuous φ := by unfold φ fsTeardropPoly; fun_prop
  have hφ0 : 0 < φ 0 := by simp [φ, fsTeardropPoly]; norm_num
  have hc_pos : 0 < c := by
    by_contra h; push Not at h
    have : c = 0 := le_antisymm h hc0
    subst this; linarith
  -- Root `c₁ ∈ (0, c]` with `φ c₁ = 0`:
  obtain ⟨c₁, hc₁_mem, hc₁_zero⟩ := intermediate_value_Icc' hc0 hφ_cont.continuousOn ⟨hle, hφ0.le⟩
  have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁_mem.1 (fun h => by rw [← h] at hc₁_zero; linarith)
  have hc₁_lt1 : c₁ < 1 := hc₁_mem.2.trans_lt hc1
  -- Second root `c₂ ≥ 1` with `φ c₂ = 0` and `1/2 < 3/4 + c₂ * w.re < 1`:
  have hroot2 : ∃ c₂ : ℝ, 1 ≤ c₂ ∧ 1 / 2 < 3 / 4 + c₂ * w.re ∧ 3 / 4 + c₂ * w.re < 1 ∧ φ c₂ = 0 := by
    rcases hP.eq_or_lt with hP0 | hPpos
    · have hx2_lt : 3 / 4 + w.re < 1 := by
        rcases hx2.eq_or_lt with heq | hlt
        · unfold fsTeardropPoly at hP0; rw [heq] at hP0
          have : w.im ^ 2 = 0 := by nlinarith
          exact (hy0 (sq_eq_zero_iff.mp this)).elim
        · exact hlt
      exact ⟨1, le_rfl, by simpa using hx1, by simpa using hx2_lt, by simpa [φ] using hP0.symm⟩
    · rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · set cmax := -1 / (4 * w.re)
        have hcm_gt1 : 1 < cmax := by
          dsimp only [cmax]; rw [one_lt_div_of_neg (by linarith)]; linarith
        have hcm_x : 3 / 4 + cmax * w.re = 1 / 2 := by
          dsimp only [cmax]; field_simp [hneg.ne]; ring
        have hφm : φ cmax < 0 := by
          dsimp only [φ]; rw [hcm_x]; unfold fsTeardropPoly
          have : 0 < (cmax * w.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith) hy0)
          nlinarith
        obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ :=
          intermediate_value_Icc' hcm_gt1.le hφ_cont.continuousOn ⟨hφm.le, by simpa [φ] using hPpos.le⟩
        have hc₂_lt : c₂ < cmax := lt_of_le_of_ne hc₂_mem.2 (fun h => by rw [h] at hc₂_zero; linarith)
        refine ⟨c₂, hc₂_mem.1, ?_, ?_, hc₂_zero⟩
        · have : cmax * w.re < c₂ * w.re := mul_lt_mul_of_neg_right hc₂_lt hneg
          linarith
        · nlinarith [hc₂_mem.1]
      · set cmax := 1 / (4 * w.re)
        have hcm_ge1 : 1 ≤ cmax := by
          dsimp only [cmax]; rw [one_le_div (by linarith)]; linarith
        have hcm_x : 3 / 4 + cmax * w.re = 1 := by
          dsimp only [cmax]; field_simp [hpos.ne']; ring
        have hφm : φ cmax < 0 := by
          dsimp only [φ]; rw [hcm_x]; unfold fsTeardropPoly
          have : 0 < (cmax * w.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith) hy0)
          nlinarith
        obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ :=
          intermediate_value_Icc' hcm_ge1 hφ_cont.continuousOn ⟨hφm.le, by simpa [φ] using hPpos.le⟩
        have hc₂_lt : c₂ < cmax := lt_of_le_of_ne hc₂_mem.2 (fun h => by rw [h] at hc₂_zero; linarith)
        refine ⟨c₂, hc₂_mem.1, ?_, ?_, hc₂_zero⟩
        · nlinarith [hc₂_mem.1]
        · have : c₂ * w.re < cmax * w.re := mul_lt_mul_of_pos_right hc₂_lt hpos
          linarith
  obtain ⟨c₂, hc₂_ge1, hx2a, hx2b, hc₂_zero⟩ := hroot2
  obtain ⟨b₁, hb₁, hxb₁, hyb₁⟩ := fsTeardropPoly_zero_param
    (by nlinarith : 1 / 2 < 3 / 4 + c₁ * w.re) (by nlinarith : 3 / 4 + c₁ * w.re < 1) hc₁_zero
  obtain ⟨b₂, hb₂, hxb₂, hyb₂⟩ := fsTeardropPoly_zero_param hx2a hx2b hc₂_zero
  have hcot_eq : (fsTeardropX b₁ - 3 / 4) / fsTeardropY b₁ =
      (fsTeardropX b₂ - 3 / 4) / fsTeardropY b₂ := by
    rw [hxb₁, hyb₁, hxb₂, hyb₂]
    field_simp [hc₁_pos.ne', (by linarith : (0 : ℝ) < c₂).ne', hy0]; ring
  have hb_eq : b₁ = b₂ := by
    have hfac_lt : ∀ b : ℝ, -1 < b → b < 1 → b ^ 2 - 1 < 0 := fun b h1 h2 => by
      rw [show b ^ 2 - 1 = (b - 1) * (b + 1) by ring]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hpos_of_Yneg : ∀ b : ℝ, -1 < b → b < 1 → fsTeardropY b < 0 → 0 < b := fun b h1 h2 hneg => by
      unfold fsTeardropY at hneg
      have hd : 0 < b ^ 2 + 1 := by positivity
      have hnum : b * (b ^ 2 - 1) < 0 := (div_neg_iff.mp hneg).resolve_left (fun h => by linarith) |>.1
      exact pos_of_mul_neg_left hnum (hfac_lt b h1 h2).le
    have hneg_of_Ypos : ∀ b : ℝ, -1 < b → b < 1 → 0 < fsTeardropY b → b < 0 := fun b h1 h2 hpos => by
      unfold fsTeardropY at hpos
      have hd : 0 < b ^ 2 + 1 := by positivity
      have hnum : 0 < b * (b ^ 2 - 1) := (div_pos_iff.mp hpos).resolve_right (fun h => by linarith) |>.1
      exact neg_of_mul_pos_left hnum (hfac_lt b h1 h2).le
    have hc₂_pos : 0 < c₂ := by linarith
    rcases lt_or_gt_of_ne hy0 with hyn | hyp
    · exact fsTeardrop_cot_strictMono_pos.injOn
        ⟨hpos_of_Yneg b₁ hb₁.1 hb₁.2 (hyb₁ ▸ mul_neg_of_pos_of_neg hc₁_pos hyn), hb₁.2⟩
        ⟨hpos_of_Yneg b₂ hb₂.1 hb₂.2 (hyb₂ ▸ mul_neg_of_pos_of_neg hc₂_pos hyn), hb₂.2⟩ hcot_eq
    · exact fsTeardrop_cot_strictMono_neg.injOn
        ⟨hb₁.1, hneg_of_Ypos b₁ hb₁.1 hb₁.2 (hyb₁ ▸ mul_pos hc₁_pos hyp)⟩
        ⟨hb₂.1, hneg_of_Ypos b₂ hb₂.1 hb₂.2 (hyb₂ ▸ mul_pos hc₂_pos hyp)⟩ hcot_eq
  rw [hb_eq] at hyb₁
  have : c₁ * w.im = c₂ * w.im := hyb₁.symm.trans hyb₂
  have : c₁ = c₂ := mul_right_cancel₀ hy0 this
  linarith

private lemma hasDerivAt_fsBridgeX_comp {α β : ℝ → ℝ} {α' β' s : ℝ}
    (hα : HasDerivAt α α' s) (hβ : HasDerivAt β β' s) :
    HasDerivAt (fun u => fsBridgeX (α u) (β u))
      (α' * (1 - (α s) ^ 2) / (1 + (α s) ^ 2) ^ 2 +
        β' * (1 - (β s) ^ 2) / (1 + (β s) ^ 2) ^ 2) s := by
  have hf : ∀ (u : ℝ), HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
      ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := fun u => by
    have hd : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
    exact ((hasDerivAt_id u).div ((hasDerivAt_pow 2 u).const_add 1) hd).congr_deriv (by simp; ring)
  unfold fsBridgeX
  have h1 := (hf (α s)).comp s hα
  have h2 := (hf (β s)).comp s hβ
  exact ((h1.const_add (1 / 2 : ℝ)).add h2).congr_deriv (by ring)

private lemma hasDerivAt_fsBridgeY_comp {α β : ℝ → ℝ} {α' β' s : ℝ}
    (hα : HasDerivAt α α' s) (hβ : HasDerivAt β β' s)
    (hα1 : 1 + α s ≠ 0) (hβ1 : 1 + β s ≠ 0) :
    HasDerivAt (fun u => fsBridgeY (α u) (β u))
      (β' * (2 * (1 - 2 * β s - 2 * (β s) ^ 2 - 2 * (β s) ^ 3 + (β s) ^ 4) /
          ((1 + β s) ^ 2 * (1 + (β s) ^ 2) ^ 2)) -
       α' * (2 * (1 - 2 * α s - 2 * (α s) ^ 2 - 2 * (α s) ^ 3 + (α s) ^ 4) /
          ((1 + α s) ^ 2 * (1 + (α s) ^ 2) ^ 2))) s := by
  have hf : ∀ (u : ℝ), 1 + u ≠ 0 →
      HasDerivAt (fun x : ℝ => 2 * x * (1 - x) / ((1 + x) * (1 + x ^ 2)))
        (2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) /
          ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)) u := fun u hu => by
    have hd2 : 1 + u ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 - 4 * u) u :=
      (((hasDerivAt_id u).const_mul 2).mul ((hasDerivAt_id u).const_sub 1)).congr_deriv (by simp; ring)
    have hden : HasDerivAt (fun x : ℝ => (1 + x) * (1 + x ^ 2)) (1 + 2 * u + 3 * u ^ 2) u :=
      (((hasDerivAt_id u).const_add 1).mul ((hasDerivAt_pow 2 u).const_add 1)).congr_deriv (by simp; ring)
    exact (hnum.div hden (mul_ne_zero hu hd2)).congr_deriv (by field_simp [hu, hd2]; ring)
  unfold fsBridgeY
  have h1 := (hf (β s) hβ1).comp s hβ
  have h2 := (hf (α s) hα1).comp s hα
  exact (h1.sub h2).congr_deriv (by ring)

set_option maxHeartbeats 400000 in
/-- **Uniform Strict Star-Shapedness of the Controlled Rounded Neck (`fsNeck_starShaped_pos`)**:
For `0 < t ≤ 1/64` and `|s| ≤ t`, setting `α(s) = (fsSmoothAbs t s + s)/2` and
`β(s) = (fsSmoothAbs t s - s)/2`, the planar winding determinant around `(3/4, 0)` satisfies
`(X(s) - 3/4) * Y'(s) - Y(s) * X'(s) ≥ 5/32 > 0`! -/
theorem fsNeck_starShaped_pos {t s : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 64) (hs : |s| ≤ t) :
    let α : ℝ → ℝ := fun u => (fsSmoothAbs t u + u) / 2
    let β : ℝ → ℝ := fun u => (fsSmoothAbs t u - u) / 2
    let X : ℝ → ℝ := fun u => fsBridgeX (α u) (β u)
    let Y : ℝ → ℝ := fun u => fsBridgeY (α u) (β u)
    (5 / 32 : ℝ) ≤ (X s - 3 / 4) * deriv Y s - Y s * deriv X s := by
  intro α β X Y
  have hα_d : HasDerivAt α ((fsOddTransition t s + 1) / 2) s :=
    ((hasDerivAt_fsSmoothAbs t s).add (hasDerivAt_id s)).div_const 2
  have hβ_d : HasDerivAt β ((fsOddTransition t s - 1) / 2) s :=
    ((hasDerivAt_fsSmoothAbs t s).sub (hasDerivAt_id s)).div_const 2
  have hρ_ge : |s| ≤ fsSmoothAbs t s := fsSmoothAbs_ge_abs ht0
  have hρ_le : fsSmoothAbs t s ≤ t := fsSmoothAbs_le_of_abs_le ht0 hs
  rcases abs_le.mp hρ_ge with ⟨hs1, hs2⟩
  set a := α s
  set b := β s
  have ha0 : 0 ≤ a := by dsimp only [a, α]; linarith
  have hb0 : 0 ≤ b := by dsimp only [b, β]; linarith
  have hab_sum : a + b ≤ 1 / 64 := by dsimp only [a, b, α, β]; linarith
  have ha_le : a ≤ 1 / 64 := by linarith
  have hb_le : b ≤ 1 / 64 := by linarith
  have hX_d := hasDerivAt_fsBridgeX_comp hα_d hβ_d
  have hY_d := hasDerivAt_fsBridgeY_comp hα_d hβ_d (by linarith) (by linarith)
  rw [hX_d.deriv, hY_d.deriv]
  clear hX_d hY_d hα_d hβ_d hρ_ge hρ_le hs1 hs2
  set a' := (fsOddTransition t s + 1) / 2
  set b' := (fsOddTransition t s - 1) / 2
  have hfb := fsOddTransition_bounds (s := s) ht0
  have ha'0 : 0 ≤ a' := by dsimp only [a']; linarith
  have ha'1 : a' ≤ 1 := by dsimp only [a']; linarith
  have hb'0 : b' ≤ 0 := by dsimp only [b']; linarith
  have hb'1 : -1 ≤ b' := by dsimp only [b']; linarith
  have hdiff : a' - b' = 1 := by dsimp only [a', b']; ring
  have hdX_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 64 →
      (0 : ℝ) ≤ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ∧ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ≤ 1 := by
    intro u hu0 hu1
    have hd : 0 < (1 + u ^ 2) ^ 2 := by positivity
    exact ⟨div_nonneg (by nlinarith) hd.le, (div_le_one hd).mpr (by nlinarith)⟩
  have hdY_ge1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 64 →
      (1 : ℝ) ≤ 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) /
        ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) := by
    intro u hu0 hu1
    have hd : 0 < (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 := by positivity
    rw [one_le_div hd]
    have hu2 : u ^ 2 ≤ u / 64 := by nlinarith
    have hu3 : u ^ 3 ≤ u / 64 := by nlinarith
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hpow : (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 ≤ 1 + 3 * u := by
      have h1 : (1 + u) ^ 2 ≤ 1 + 33 / 16 * u := by nlinarith
      have hu4_le : u ^ 4 ≤ u / 64 := by nlinarith
      have h2 : (1 + u ^ 2) ^ 2 ≤ 1 + 1 / 16 * u := by nlinarith
      nlinarith
    nlinarith
  have hY'_le : b' * (2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) /
      ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2)) -
      a' * (2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) /
      ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2)) ≤ -1 := by
    have h1 := hdY_ge1 a ha0 ha_le
    have h2 := hdY_ge1 b hb0 hb_le
    nlinarith
  have hX'_abs : |a' * (1 - a ^ 2) / (1 + a ^ 2) ^ 2 + b' * (1 - b ^ 2) / (1 + b ^ 2) ^ 2| ≤ 1 := by
    have h1 := hdX_bound a ha0 ha_le
    have h2 := hdX_bound b hb0 hb_le
    have ha_t : a' * (1 - a ^ 2) / (1 + a ^ 2) ^ 2 = a' * ((1 - a ^ 2) / (1 + a ^ 2) ^ 2) := by ring
    have hb_t : b' * (1 - b ^ 2) / (1 + b ^ 2) ^ 2 = b' * ((1 - b ^ 2) / (1 + b ^ 2) ^ 2) := by ring
    rw [ha_t, hb_t, abs_le]
    constructor <;> nlinarith
  have hX_le : X s - 3 / 4 ≤ -7 / 32 := by
    change fsBridgeX a b - 3 / 4 ≤ -7 / 32
    unfold fsBridgeX
    have h1 : a / (1 + a ^ 2) ≤ a := div_le_self ha0 (by linarith [sq_nonneg a])
    have h2 : b / (1 + b ^ 2) ≤ b := div_le_self hb0 (by linarith [sq_nonneg b])
    linarith
  have hY_abs : |Y s| ≤ 1 / 32 := by
    change |fsBridgeY a b| ≤ 1 / 32
    unfold fsBridgeY
    have hterm : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 64 →
        0 ≤ 2 * u * (1 - u) / ((1 + u) * (1 + u ^ 2)) ∧
        2 * u * (1 - u) / ((1 + u) * (1 + u ^ 2)) ≤ 2 * u := fun u hu0 hu1 => by
      have hd : 0 < (1 + u) * (1 + u ^ 2) := mul_pos (by linarith) (by linarith [sq_nonneg u])
      have hnum_nn : 0 ≤ 2 * u * (1 - u) := mul_nonneg (by linarith) (by linarith)
      have hden_ge : 1 ≤ (1 + u) * (1 + u ^ 2) := by
        have h1 : 1 ≤ 1 + u := by linarith
        have h2 : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (1 + u) * (1 + u ^ 2) := mul_le_mul h1 h2 zero_le_one (by linarith)
      have hnum_le : 2 * u * (1 - u) ≤ 2 * u := by
        calc 2 * u * (1 - u) ≤ 2 * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 2 * u := mul_one _
      exact ⟨div_nonneg hnum_nn hd.le, (div_le_self hnum_nn hden_ge).trans hnum_le⟩
    have h1 := hterm a ha0 ha_le
    have h2 := hterm b hb0 hb_le
    rw [abs_le]; constructor <;> linarith
  have hYX : |Y s * (a' * (1 - a ^ 2) / (1 + a ^ 2) ^ 2 + b' * (1 - b ^ 2) / (1 + b ^ 2) ^ 2)| ≤ 1 / 32 := by
    rw [abs_mul]
    calc |Y s| * |a' * (1 - a ^ 2) / (1 + a ^ 2) ^ 2 + b' * (1 - b ^ 2) / (1 + b ^ 2) ^ 2|
        ≤ (1 / 32) * 1 := mul_le_mul hY_abs hX'_abs (abs_nonneg _) (by norm_num)
      _ = 1 / 32 := mul_one _
  have hXY_ge : 7 / 32 ≤ (X s - 3 / 4) *
      (b' * (2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2)) -
       a' * (2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2))) := by
    have hneg1 : 7 / 32 ≤ -(X s - 3 / 4) := by linarith
    have hneg2 : 1 ≤ -(b' * (2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2)) -
       a' * (2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2))) := by linarith
    have hm := mul_le_mul hneg1 hneg2 zero_le_one (by linarith [hX_le])
    rw [neg_mul_neg] at hm
    linarith
  linarith [(abs_le.mp hYX).2]

/-- Three-way simultaneous disjointness for any interior ray point `fsToTeardropPlane (c • γ v)`
(`0 ≤ c < 1`) where `γ` is the rounded teardrop loop using `fsSmoothAbs t`. -/
theorem fsRoundedTeardrop_ray_disjoint_all (σ : Bool) {r₀ t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ 1 / 64) (htr : 4 * t < r₀)
    (hInj : InjOn (fsKinkSymChart σ) (ball (0 : complexTwoSpace) r₀))
    {γ : unitCircle → ℂ}
    (hγ_ne : ∀ v, γ v ≠ 0)
    (hγ_dir_inj : Injective (fun v => radialDirection (γ v)))
    (hγ_neck : ∀ s : ℝ, |s| ≤ t →
      fsToTeardropPlane (γ (circleParam s)) = fsKinkSymChart σ (fsResCyl t (1, s)))
    (hγ_in_cl : ∀ v, 1 / 2 < 3 / 4 + (γ v).re ∧ 3 / 4 + (γ v).re ≤ 1 ∧
      0 ≤ fsTeardropPoly (3 / 4 + (γ v).re) (γ v).im)
    (hγ_im0_ge : ∀ v, (γ v).im = 0 →
      fsBridgeX (fsSmoothAbs t 0 / 2) (fsSmoothAbs t 0 / 2) ≤ 3 / 4 + (γ v).re)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (v : unitCircle) :
    let p := fsToTeardropPlane (c • γ v)
    p ∈ fsKinkTeardropInt ∧
    p ∉ range (OAIBridge.kinkCoreRaw σ) ∧
    p ∉ fsKinkSymChart σ '' (fsCapParam t '' closedUnitDisk) ∧
    p ∉ fsKinkSymChart σ '' (fsResCyl t '' closedStrip (2 * t)) := by
  intro p
  have hcl := hγ_in_cl v
  have hp_int : p ∈ fsKinkTeardropInt :=
    fsKinkTeardropInt_starShaped hcl.1 hcl.2.1 hcl.2.2 hc0 hc1
  have hSym : ∀ x y : ℂ, (x, y) ∈ ball (0 : complexTwoSpace) r₀ →
      (starRingEnd ℂ x, starRingEnd ℂ y) ∈ ball (0 : complexTwoSpace) r₀ := fun x y hxy => by
    rw [mem_ball_zero_iff] at hxy ⊢
    change max ‖starRingEnd ℂ x‖ ‖starRingEnd ℂ y‖ < r₀
    simpa [Complex.norm_conj] using hxy
  have hρ0_pos : 0 < fsSmoothAbs t 0 := fsSmoothAbs_pos ht0
  have hρ0_lt : fsSmoothAbs t 0 < t := fsSmoothAbs_zero_lt ht0
  have hbx0_lt : fsBridgeX (fsSmoothAbs t 0 / 2) (fsSmoothAbs t 0 / 2) < 3 / 4 := by
    unfold fsBridgeX
    have h1 : (fsSmoothAbs t 0 / 2) / (1 + (fsSmoothAbs t 0 / 2) ^ 2) ≤ fsSmoothAbs t 0 / 2 :=
      div_le_self (by linarith) (by linarith [sq_nonneg (fsSmoothAbs t 0 / 2)])
    linarith
  refine ⟨hp_int, fun hmem => disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) hp_int hmem, ?_, ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hEq⟩
    have hball : fsCapParam t z ∈ ball (0 : complexTwoSpace) r₀ := by
      rw [mem_ball_zero_iff]; exact (norm_fsCapParam_le ht0 hz).trans_lt (by linarith)
    have hreal := (fsKinkSymChart_mem_plane_iff hInj hSym hball).mp (hEq ▸ hp_int.1)
    have hzim : z.im = 0 := by
      have h1 : (fsSmoothAbs t 0 • z).im = 0 := hreal.1
      simp [Complex.real_smul] at h1
      exact h1.resolve_left hρ0_pos.ne'
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hz_abs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (mem_closedUnitDisk_iff.mp hz)
    set m := fsSmoothAbs t 0 * z.re / 2
    have hcap_eq : fsCapParam t z = (((m + m : ℝ) : ℂ), ((m - m : ℝ) : ℂ)) := by
      unfold fsCapParam; rw [hz_eq]
      apply Prod.ext
      · simp [Complex.real_smul, m]
      · simp [m]
    have hm_le : |m| ≤ 1 / 4 := by
      dsimp only [m]
      rw [abs_div, abs_mul, abs_of_pos hρ0_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hval := hcap_eq ▸ fsKinkSymChart_bridge_formula σ hm_le hm_le
    have hp_im0 : p.1.im = 0 := by rw [← hEq, hval, toComplex_im]; unfold fsBridgeY; ring
    have hp_re_gt : fsBridgeX (fsSmoothAbs t 0 / 2) (fsSmoothAbs t 0 / 2) < p.2.re := by
      change fsBridgeX _ _ < 3 / 4 + (c • γ v).re
      rw [show (c • γ v).re = c * (γ v).re by simp [Complex.real_smul]]
      rcases hc0.eq_or_lt with rfl | hc_pos
      · linarith
      · have hγim0 : (γ v).im = 0 := by
          change (c • γ v).im = 0 at hp_im0
          simp [Complex.real_smul] at hp_im0
          exact hp_im0.resolve_left hc_pos.ne'
        have hge := hγ_im0_ge v hγim0
        nlinarith
    rw [← hEq, hval, toComplex_re] at hp_re_gt
    rcases (abs_le.mp hz_abs).2.eq_or_lt with hz1 | hzlt
    · have : m = fsSmoothAbs t 0 / 2 := by dsimp only [m]; rw [hz1, mul_one]
      rw [this] at hp_re_gt; linarith
    · linarith [fsCapParam_real_x_lt_bridge hρ0_pos (by linarith) (abs_le.mp hz_abs).1 hzlt]
  · rintro ⟨_, ⟨⟨u, s⟩, hs, rfl⟩, hEq⟩
    change |s| ≤ 2 * t at hs
    have hball : fsResCyl t (u, s) ∈ ball (0 : complexTwoSpace) r₀ := by
      rw [mem_ball_zero_iff]; linarith [norm_fsResCyl_le ht0 (u, s)]
    have hreal := (fsKinkSymChart_mem_plane_iff hInj hSym hball).mp (hEq ▸ hp_int.1)
    have hρ_pos : 0 < fsSmoothAbs t s := fsSmoothAbs_pos ht0
    have huim : u.val.im = 0 := by
      have h1 : (fsSmoothAbs t s • u.val).im = 0 := hreal.1
      simp [Complex.real_smul] at h1
      exact h1.resolve_left hρ_pos.ne'
    have hure_sq : u.val.re ^ 2 = 1 := by
      have h := Complex.normSq_apply u.val
      rw [Complex.normSq_eq_norm_sq, u.unit, huim] at h; nlinarith
    rcases sq_eq_one_iff.mp hure_sq with hu1 | hum1
    · have hu_eq : u = 1 := Subtype.ext (Complex.ext hu1 huim)
      subst hu_eq
      by_cases hst : |s| ≤ t
      · rw [← hγ_neck s hst] at hEq
        have hw_eq : c • γ v = γ (circleParam s) := by
          have := congrArg fsFromTeardropPlane hEq.symm
          simpa [p, fsFromTeardropPlane_left] using this
        have hc_pos : 0 < c := by
          by_contra h; push Not at h
          have : c = 0 := le_antisymm h hc0
          subst this; simp at hw_eq; exact hγ_ne _ hw_eq.symm
        have hdir : radialDirection (γ v) = radialDirection (γ (circleParam s)) := by
          rw [← hw_eq]
          have hsc : c • γ v = (c * ‖γ v‖) • (radialDirection (γ v)).val := by
            rw [mul_smul, scale_radialDirection]
          rw [hsc]
          exact (radialDirection_fromPolar (q := (radialDirection (γ v), c * ‖γ v‖))
            (mul_pos hc_pos (norm_pos_iff.mpr (hγ_ne v)))).symm
        have hv_eq : v = circleParam s := hγ_dir_inj hdir
        rw [hv_eq] at hw_eq
        have hnorm := congrArg norm hw_eq
        rw [norm_smul, Real.norm_of_nonneg hc0] at hnorm
        have hne0 : ‖γ (circleParam s)‖ ≠ 0 := norm_ne_zero_iff.mpr (hγ_ne _)
        have : c = 1 := mul_right_cancel₀ hne0 (by linarith)
        linarith
      · push Not at hst
        rw [fsResCyl_of_cone ht0 hst.le] at hEq
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [fsKinkSymChart_cone_pos σ 1 hs0] at hEq
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) (hEq ▸ hp_int) (mem_range_self _)
        · rw [fsKinkSymChart_cone_neg σ 1 hs0.le] at hEq
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) (hEq ▸ hp_int) (mem_range_self _)
    · have hu_eq : u.val = -1 := Complex.ext hum1 (by simpa using huim)
      have hρ_le : fsSmoothAbs t s ≤ 3 * t := by linarith [fsSmoothAbs_upperBound ht0 (s := s)]
      set α := -(fsSmoothAbs t s + s) / 2
      set β := -(fsSmoothAbs t s - s) / 2
      have hα_abs : |α| ≤ 1 / 4 := by
        dsimp only [α]; rcases abs_le.mp hs with ⟨h1, h2⟩; rw [abs_le]; constructor <;> linarith
      have hβ_abs : |β| ≤ 1 / 4 := by
        dsimp only [β]; rcases abs_le.mp hs with ⟨h1, h2⟩; rw [abs_le]; constructor <;> linarith
      have hrc : fsResCyl t (u, s) = (((α + β : ℝ) : ℂ), ((α - β : ℝ) : ℂ)) := by
        unfold fsResCyl; rw [hu_eq]
        apply Prod.ext <;> (simp [Complex.real_smul, α, β]; try ring)
      have hval := hrc ▸ fsKinkSymChart_bridge_formula σ hα_abs hβ_abs
      have hsum : α + β < 0 := by dsimp only [α, β]; linarith
      have h1αβ : 0 < 1 + α * β := by
        rcases abs_le.mp hα_abs with ⟨a1, a2⟩
        rcases abs_le.mp hβ_abs with ⟨b1, b2⟩
        nlinarith
      have hd1 : 0 < 1 + α ^ 2 := by positivity
      have hd2 : 0 < 1 + β ^ 2 := by positivity
      have hid : α / (1 + α ^ 2) + β / (1 + β ^ 2) =
          (α + β) * (1 + α * β) / ((1 + α ^ 2) * (1 + β ^ 2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      have hlt : fsBridgeX α β < 1 / 2 := by
        unfold fsBridgeX; rw [add_assoc, hid]
        linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsum h1αβ) (mul_pos hd1 hd2)]
      have hgt : 1 / 2 < p.2.re := hp_int.2.1
      rw [← hEq, hval, toComplex_re] at hgt
      linarith

end TeardropStarGeometry

/-! ## Section 3 — Explicit `C^∞` Star-Shaped Planar Disk Builder (`fsStarDisk_exists`) -/

section StarShapedDiskBuilder

/-- Planar angular velocity `γ.re * γ.im' - γ.im * γ.re'` along a `C^∞` curve `γ : unitCircle → ℂ`. -/
def fsCurveWindingDeriv (γ : unitCircle → ℂ) (s : ℝ) : ℝ :=
  (γ (circleParam s)).re * deriv (fun u => (γ (circleParam u)).im) s -
    (γ (circleParam s)).im * deriv (fun u => (γ (circleParam u)).re) s

private lemma fs_radialDirection_val {w : ℂ} (hw : w ≠ 0) :
    (radialDirection w).val = ‖w‖⁻¹ • w := by
  have h := scale_radialDirection w
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  calc (radialDirection w).val = (‖w‖⁻¹ * ‖w‖) • (radialDirection w).val := by
        rw [inv_mul_cancel₀ hn, one_smul]
    _ = ‖w‖⁻¹ • w := by rw [mul_smul, h]

private lemma fs_localDiffeoAt_of_hasDerivAt {f : ℝ → ℝ} {f' s : ℝ}
    (hsm : SmoothAt f s) (hd : HasDerivAt f f' s) (hne : f' ≠ 0) :
    LocalDiffeoAt f s := by
  let L : ℝ →L[ℝ] ℝ := f' • ContinuousLinearMap.id ℝ ℝ
  let Linv : ℝ →L[ℝ] ℝ := f'⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearMap := L.toLinearMap
      invFun := Linv
      left_inv := fun x => by simp [L, Linv, ← mul_assoc, inv_mul_cancel₀ hne]
      right_inv := fun x => by simp [L, Linv, ← mul_assoc, mul_inv_cancel₀ hne]
      continuous_toFun := L.continuous
      continuous_invFun := Linv.continuous }
  have hfd : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) s := by
    convert hd.hasFDerivAt using 1
    ext; simp [e, L, mul_comm]
  exact LocalDiffeoAt.of_local_inverse ⟨smoothAt_iff.mp hsm, e, hfd⟩

lemma hasDerivAt_argumentLift_radialDirection {γ : unitCircle → ℂ} {a s : ℝ}
    (hsm : ∀ u, SmoothAt γ u) (hne : γ (circleParam s) ≠ 0)
    (havoid : radialDirection (γ (circleParam s)) ≠ circleParam a) :
    HasDerivAt (fun u => argumentLift a (radialDirection (γ (circleParam u))))
      (fsCurveWindingDeriv γ s / (2 * Real.pi * ‖γ (circleParam s)‖ ^ 2)) s := by
  set z := γ (circleParam s)
  set r' := deriv (fun u => (γ (circleParam u)).re) s
  set i' := deriv (fun u => (γ (circleParam u)).im) s
  have hγ_cd : ContDiffAt ℝ ∞ (fun u : ℝ => γ (circleParam u)) s :=
    ((smoothAt_circleParam s).thenComp (hsm (circleParam s))).contDiffAt
  have hr_d : HasDerivAt (fun u => (γ (circleParam u)).re) r' s :=
    (Complex.reCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp) |>.hasDerivAt
  have hi_d : HasDerivAt (fun u => (γ (circleParam u)).im) i' s :=
    (Complex.imCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp) |>.hasDerivAt
  set θ₀ := argumentLift a (radialDirection z)
  have hθ_eq : circleParam θ₀ = radialDirection z := circleParam_argumentLift a _
  have hθ_cont : ContinuousAt (fun u => argumentLift a (radialDirection (γ (circleParam u)))) s :=
    (((smoothAt_circleParam s).thenComp (hsm _)).thenComp
      ((SmoothAt.radialDirection_smoothAt hne).thenComp
        (localDiffeoAt_argumentLift havoid).smoothAt)).continuousAt
  have hθ_sm : SmoothAt (fun u => argumentLift a (radialDirection (γ (circleParam u)))) s :=
    ((smoothAt_circleParam s).thenComp (hsm _)).thenComp
      ((SmoothAt.radialDirection_smoothAt hne).thenComp
        (localDiffeoAt_argumentLift havoid).smoothAt)
  have hθ_diff : DifferentiableAt ℝ (fun u => argumentLift a (radialDirection (γ (circleParam u)))) s :=
    hθ_sm.contDiffAt.differentiableAt (by simp)
  set θ' := deriv (fun u => argumentLift a (radialDirection (γ (circleParam u)))) s
  have hθ_d : HasDerivAt (fun u => argumentLift a (radialDirection (γ (circleParam u)))) θ' s :=
    hθ_diff.hasDerivAt
  -- Differentiate `(circleParam (θ u)).val = radialDirection (γ (circleParam u)).val`:
  have hcos_d : HasDerivAt (fun u => Real.cos (2 * Real.pi * argumentLift a (radialDirection (γ (circleParam u)))))
      (-Real.sin (2 * Real.pi * θ₀) * (2 * Real.pi * θ')) s :=
    (Real.hasDerivAt_cos _).comp s (hθ_d.const_mul (2 * Real.pi))
  have hsin_d : HasDerivAt (fun u => Real.sin (2 * Real.pi * argumentLift a (radialDirection (γ (circleParam u)))))
      (Real.cos (2 * Real.pi * θ₀) * (2 * Real.pi * θ')) s :=
    (Real.hasDerivAt_sin _).comp s (hθ_d.const_mul (2 * Real.pi))
  have hcp_re : ∀ t : ℝ, (circleParam t).val.re = Real.cos (2 * Real.pi * t) := fun t => by
    rw [circleParam_val]
    have h := Complex.exp_ofReal_mul_I_re (2 * Real.pi * t)
    simpa [Complex.ofReal_mul] using h
  have hcp_im : ∀ t : ℝ, (circleParam t).val.im = Real.sin (2 * Real.pi * t) := fun t => by
    rw [circleParam_val]
    have h := Complex.exp_ofReal_mul_I_im (2 * Real.pi * t)
    simpa [Complex.ofReal_mul] using h
  have hns_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hne
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm_d : HasDerivAt (fun u => ‖γ (circleParam u)‖) ((z.re * r' + z.im * i') / ‖z‖) s := by
    have hsq : HasDerivAt (fun u => (γ (circleParam u)).re ^ 2 + (γ (circleParam u)).im ^ 2)
        (2 * z.re * r' + 2 * z.im * i') s :=
      ((hr_d.pow 2).add (hi_d.pow 2)).congr_deriv (by ring)
    refine ((hsq.sqrt hns_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1; ring
    · rw [show Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ by rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]]
      field_simp [hnorm_ne]
  have hev_ne : ∀ᶠ u in 𝓝 s, γ (circleParam u) ≠ 0 :=
    hγ_cd.continuousAt.eventually_ne hne
  have hre_eq : (fun u => Real.cos (2 * Real.pi * argumentLift a (radialDirection (γ (circleParam u))))) =ᶠ[𝓝 s]
      fun u => (γ (circleParam u)).re / ‖γ (circleParam u)‖ := by
    filter_upwards [hev_ne] with u hu
    rw [← hcp_re, circleParam_argumentLift, fs_radialDirection_val hu, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
  have him_eq : (fun u => Real.sin (2 * Real.pi * argumentLift a (radialDirection (γ (circleParam u))))) =ᶠ[𝓝 s]
      fun u => (γ (circleParam u)).im / ‖γ (circleParam u)‖ := by
    filter_upwards [hev_ne] with u hu
    rw [← hcp_im, circleParam_argumentLift, fs_radialDirection_val hu, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, div_eq_inv_mul]
  have hre_deriv := (hcos_d.congr_of_eventuallyEq hre_eq.symm).unique (hr_d.div hnorm_d hnorm_ne)
  have him_deriv := (hsin_d.congr_of_eventuallyEq him_eq.symm).unique (hi_d.div hnorm_d hnorm_ne)
  have hcos0 : Real.cos (2 * Real.pi * θ₀) = z.re / ‖z‖ := by
    rw [← hcp_re, hθ_eq, fs_radialDirection_val hne, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
  have hsin0 : Real.sin (2 * Real.pi * θ₀) = z.im / ‖z‖ := by
    rw [← hcp_im, hθ_eq, fs_radialDirection_val hne, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, div_eq_inv_mul]
  have hθ'_val : θ' = fsCurveWindingDeriv γ s / (2 * Real.pi * ‖z‖ ^ 2) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcomb : (Real.cos (2 * Real.pi * θ₀)) ^ 2 + (Real.sin (2 * Real.pi * θ₀)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hmul : 2 * Real.pi * θ' =
        Real.cos (2 * Real.pi * θ₀) * (Real.cos (2 * Real.pi * θ₀) * (2 * Real.pi * θ')) -
        Real.sin (2 * Real.pi * θ₀) * (-Real.sin (2 * Real.pi * θ₀) * (2 * Real.pi * θ')) := by
      linear_combination -(2 * Real.pi * θ') * hcomb
    rw [him_deriv, hre_deriv, hcos0, hsin0] at hmul
    unfold fsCurveWindingDeriv
    change θ' = (z.re * i' - z.im * r') / (2 * Real.pi * ‖z‖ ^ 2)
    rw [eq_div_iff (mul_ne_zero h2pi (pow_ne_zero 2 hnorm_ne))]
    have : 2 * Real.pi * θ' * ‖z‖ ^ 2 = z.re * i' - z.im * r' := by
      rw [hmul]
      change (z.re / ‖z‖ * ((i' * ‖z‖ - z.im * ((z.re * r' + z.im * i') / ‖z‖)) / ‖z‖ ^ 2) -
        z.im / ‖z‖ * ((r' * ‖z‖ - z.re * ((z.re * r' + z.im * i') / ‖z‖)) / ‖z‖ ^ 2)) * ‖z‖ ^ 2 = _
      field_simp [hnorm_ne]; rw [hnorm_sq]; ring
    linarith
  rwa [hθ'_val] at hθ_d

/-- Strict `C^∞` circle diffeomorphism `θ v = radialDirection (γ v)` for any star-shaped curve `γ`. -/
theorem fsStarCurve_radialDirection_diffeo
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    (hγ_ne : ∀ v, γ v ≠ 0)
    (hγ_star : ∀ s : ℝ, 0 < fsCurveWindingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀) :
    IsDiffeomorphism (fun v : unitCircle => radialDirection (γ v)) := by
  let θ : unitCircle → unitCircle := fun v => radialDirection (γ v)
  have hld : ∀ v, LocalDiffeoAt θ v := fun v => by
    obtain ⟨s, rfl⟩ := circleParam_surj v
    obtain ⟨a, ha⟩ : ∃ a : ℝ, θ (circleParam s) ≠ circleParam a := by
      by_cases h1 : θ (circleParam s) = 1
      · refine ⟨1 / 2, ?_⟩
        rw [h1]; intro heq
        have hv := congrArg Subtype.val heq
        rw [circleParam_val] at hv
        have : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_pi_mul_I] at hv
        change (1 : ℂ) = -1 at hv; norm_num at hv
      · exact ⟨0, by simpa [circleParam_zero] using h1⟩
    have hd := hasDerivAt_argumentLift_radialDirection hγ_sm (hγ_ne _) ha
    have hpos : 0 < fsCurveWindingDeriv γ s / (2 * Real.pi * ‖γ (circleParam s)‖ ^ 2) :=
      div_pos (hγ_star s) (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (hγ_ne _))))
    have hcomp_sm : SmoothAt (argumentLift a ∘ θ ∘ circleParam) s :=
      ((smoothAt_circleParam s).thenComp (hγ_sm _)).thenComp
        ((SmoothAt.radialDirection_smoothAt (hγ_ne _)).thenComp
          (localDiffeoAt_argumentLift ha).smoothAt)
    have hcomp_ld : LocalDiffeoAt (argumentLift a ∘ θ ∘ circleParam) s :=
      fs_localDiffeoAt_of_hasDerivAt hcomp_sm hd hpos.ne'
    have hcp_ld := localDiffeoAt_circleParam s
    have harg_ld := localDiffeoAt_argumentLift ha
    obtain ⟨g1, hg1⟩ := hcp_ld.inverseGerms
    obtain ⟨g2, hg2⟩ := harg_ld.inverseGerms
    have hstep : LocalDiffeoAt (θ ∘ circleParam) s :=
      (hcomp_ld.join (by rw [comp_apply, comp_apply]; exact hg2.flip.localDiffeoAt)).congrNear
        (((hcp_ld.smoothAt.thenComp ((hγ_sm _).thenComp (SmoothAt.radialDirection_smoothAt (hγ_ne _)))).continuousAt.eventually
          hg2.leftInverseNear).mono fun _ he => he.symm)
    have hjoin : LocalDiffeoAt ((θ ∘ circleParam) ∘ g1) (circleParam s) :=
      hg1.flip.localDiffeoAt.join (by rw [hg1.leftInverse_apply]; exact hstep)
    exact hjoin.congrNear (hg1.rightInverseNear.mono fun _ e => congrArg θ e.symm)
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := circleParam_Ico (0 : ℝ) v₀
  let L : ℝ → ℝ := fun u => argumentLift 0 (θ (circleParam (s₀ + u)))
  have hL_ne : ∀ u ∈ Ioo (0 : ℝ) 1, θ (circleParam (s₀ + u)) ≠ circleParam 0 := fun u hu h => by
    rw [circleParam_zero] at h
    have hv := huniq _ h
    rw [← hs₀_eq] at hv
    have hdiff : circleParam (s₀ + u) = circleParam s₀ := hv
    have hu0 : u = 0 := by
      have hsub := circleParam_inj_Ico s₀ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨le_rfl, by linarith⟩ hdiff
      linarith
    linarith [hu.1]
  have hL_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt L (fsCurveWindingDeriv γ (s₀ + u) / (2 * Real.pi * ‖γ (circleParam (s₀ + u))‖ ^ 2)) u :=
    fun u hu => by
      have hd := hasDerivAt_argumentLift_radialDirection hγ_sm (hγ_ne _) (hL_ne u hu)
      have hshift : HasDerivAt (fun x : ℝ => s₀ + x) 1 u := (hasDerivAt_id u).const_add s₀
      have hc := hd.comp u hshift
      rw [mul_one] at hc; exact hc
  have hL_mono : StrictMonoOn L (Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun u hu => (hL_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Ioo] at hu
        rw [(hL_deriv u hu).deriv]
        exact div_pos (hγ_star _) (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (hγ_ne _)))))
  have hinj : Injective θ := fun v₁ v₂ hEq => by
    by_cases h1 : v₁ = v₀
    · subst h1; dsimp only [θ] at hEq; rw [hv₀] at hEq; exact (huniq v₂ hEq.symm).symm
    by_cases h2 : v₂ = v₀
    · subst h2; dsimp only [θ] at hEq; rw [hv₀] at hEq; exact huniq v₁ hEq
    obtain ⟨t₁, ht₁, rfl⟩ := circleParam_Ico s₀ v₁
    obtain ⟨t₂, ht₂, rfl⟩ := circleParam_Ico s₀ v₂
    have hu1 : t₁ - s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (by linarith [ht₁.1]) (fun h => h1 (by rw [show t₁ = s₀ by linarith, hs₀_eq])),
       by linarith [ht₁.2]⟩
    have hu2 : t₂ - s₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (by linarith [ht₂.1]) (fun h => h2 (by rw [show t₂ = s₀ by linarith, hs₀_eq])),
       by linarith [ht₂.2]⟩
    have hLeq : L (t₁ - s₀) = L (t₂ - s₀) := by
      dsimp only [L]; rw [add_sub_cancel, add_sub_cancel, hEq]
    have := hL_mono.injOn hu1 hu2 hLeq
    congr 1; linarith
  have hsurj : Surjective θ := by
    have hopen : IsOpen (range θ) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨v, rfl⟩
      obtain ⟨g, hg⟩ := (hld v).inverseGerms
      exact hg.rightInverseNear.mono fun y hy => ⟨g y, hy⟩
    have hclosed : IsClosed (range θ) :=
      (isCompact_range (continuous_iff_continuousAt.mpr fun v => (hld v).smoothAt.continuousAt)).isClosed
    have hne : (range θ).Nonempty := ⟨θ v₀, mem_range_self _⟩
    have hpre : PreconnectedSpace unitCircle := ⟨by
      have : (univ : Set unitCircle) = range circleParam :=
        (eq_univ_iff_forall.mpr circleParam_surj).symm
      rw [this]; exact isPreconnected_range continuous_circleParam⟩
    have huniv : range θ = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    intro y; exact (huniv ▸ trivial : y ∈ range θ)
  exact ⟨hld, hinj, hsurj⟩

/-- Triangular `ℝ × ℝ` local diffeomorphism `(s, r) ↦ (s, f s r)` whenever `∂_r f ≠ 0`. -/
lemma fs_localDiffeoAt_shear_snd {f : ℝ → ℝ → ℝ} {s₀ r₀ : ℝ}
    (hcd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2))
    (hder : deriv (f s₀) r₀ ≠ 0) :
    LocalDiffeoAt (fun q : ℝ × ℝ => (q.1, f q.1 q.2)) (s₀, r₀) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, f q.1 q.2)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hcd
  set L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s₀, r₀)
  set a : ℝ := L (1, 0)
  set b : ℝ := L (0, 1)
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (s₀, r₀) :=
    hcd.contDiffAt.differentiableAt (by simp)
  have hb_eq : b = deriv (f s₀) r₀ := by
    have hcomp : HasDerivAt (fun r : ℝ => f s₀ r) (L (0, 1)) r₀ := by
      have hi : HasDerivAt (fun r : ℝ => (s₀, r)) (0, 1) r₀ :=
        (hasDerivAt_const r₀ s₀).prodMk (hasDerivAt_id r₀)
      exact hdiff.hasFDerivAt.comp_hasDerivAt r₀ hi
    exact hcomp.deriv.symm
  have hb_ne : b ≠ 0 := hb_eq.symm ▸ hder
  have hL_val : ∀ q : ℝ × ℝ, L q = a * q.1 + b * q.2 := fun q => by
    have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul]; simp [a, b, smul_eq_mul, mul_comm]
  let DF : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  let DFinv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((b⁻¹ : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearMap := DF.toLinearMap
      invFun := DFinv
      left_inv := fun q => by
        ext
        · simp [DF, DFinv]
        · simp [DF, DFinv, hL_val]; field_simp [hb_ne]
      right_inv := fun q => by
        ext
        · simp [DF, DFinv]
        · simp [DF, DFinv, hL_val]; field_simp [hb_ne]; ring
      continuous_toFun := DF.continuous
      continuous_invFun := DFinv.continuous }
  have hfd : HasFDerivAt F (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s₀, r₀) :=
    (hasFDerivAt_fst).prodMk hdiff.hasFDerivAt
  exact LocalDiffeoAt.of_local_inverse ⟨smoothAt_iff.mp (SmoothAt.of_contDiff hF_cd), e, hfd⟩

/-- Triangular `ℝ × ℝ` local diffeomorphism `(s, r) ↦ (g s r, r)` whenever `∂_s g ≠ 0`. -/
lemma fs_localDiffeoAt_shear_fst {g : ℝ → ℝ → ℝ} {s₀ r₀ : ℝ}
    (hcd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2))
    (hder : deriv (fun s => g s r₀) s₀ ≠ 0) :
    LocalDiffeoAt (fun q : ℝ × ℝ => (g q.1 q.2, q.2)) (s₀, r₀) := by
  let sw : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hcd' : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.2 q.1) := hcd.comp sw.contDiff
  have h1 := fs_localDiffeoAt_shear_snd (f := fun r s => g s r) hcd' hder
  exact ((LocalDiffeoAt.lin sw (s₀, r₀)).join h1).join (LocalDiffeoAt.lin sw _)

/-- **Explicit `C^∞` Star-Shaped Planar Disk Builder with Controllable Boundary Speed (`fsStarDisk_exists`)**:
Given a smooth closed curve `γ : unitCircle → ℂ` with uniform lower radius bound `r₀ < ‖γ v‖`,
strictly positive winding velocity `0 < fsCurveWindingDeriv γ s`, unique positive-real crossing `v₀`,
and ANY desired positive radial boundary speed `M > 0`, produces `d : ℂ → ℂ` such that:
1. `DiffeoOn d closedUnitDisk`,
2. `∀ v : unitCircle, d v.val = γ v`,
3. `∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v`,
4. There is `δ ∈ (0, 1/4)` such that for all `z : ℂ` with `1 - δ < ‖z‖`,
   `d z = (1 + M * (‖z‖ - 1)) • γ (radialDirection z)`! -/
theorem fsStarDisk_exists
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hγ_rad : ∀ v, r₀ < ‖γ v‖)
    (hγ_star : ∀ s : ℝ, 0 < fsCurveWindingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀)
    {M : ℝ} (hM : 0 < M) :
    ∃ (d : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ δ < 1 / 4 ∧
      DiffeoOn d closedUnitDisk ∧
      (∀ v : unitCircle, d v.val = γ v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v) ∧
      (∀ z : ℂ, 1 - δ < ‖z‖ → d z = (1 + M * (‖z‖ - 1)) • γ (radialDirection z)) := by
  have hγ_ne : ∀ v, γ v ≠ 0 := fun v h => by have := hγ_rad v; rw [h, norm_zero] at this; linarith
  have hθ_dif := fsStarCurve_radialDirection_diffeo γ hγ_sm hγ_ne hγ_star v₀ hv₀ huniq
  let δ : ℝ := min (1 / 8) (1 / (8 * M))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hMδ : M * δ ≤ 1 / 8 := by
    have : δ ≤ 1 / (8 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- Step 1: Smooth radial reparametrization `ρ_rad` with `ρ_rad r = c_lo * r` on `r ≤ 1 - 2δ`
  -- and `ρ_rad r = 1 + M * (r - 1)` on `r ≥ 1 - δ`:
  let s_cut : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - 2 * δ)) / δ)
  let I_s : ℝ := ∫ u in (0 : ℝ)..1, s_cut u
  have hs_cont : Continuous s_cut :=
    fs_cont_st.comp ((continuous_id.sub continuous_const).div_const δ)
  have hIs_nonneg : 0 ≤ I_s :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => Real.smoothTransition.nonneg _
  have hIs_le : I_s ≤ 2 * δ := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hs_cont.intervalIntegrable 0 (1 - 2 * δ)) (hs_cont.intervalIntegrable (1 - 2 * δ) 1)).symm
    have h0 : ∫ u in (0 : ℝ)..(1 - 2 * δ), s_cut u = 0 := by
      have hcon : ∫ u in (0 : ℝ)..(1 - 2 * δ), s_cut u = ∫ _ in (0 : ℝ)..(1 - 2 * δ), (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hδ0.le)
      rw [hcon, intervalIntegral.integral_zero]
    have h1 : ∫ u in (1 - 2 * δ)..1, s_cut u ≤ 2 * δ := by
      refine (intervalIntegral.integral_mono_on (by linarith) (hs_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume)) fun u _ => Real.smoothTransition.le_one _).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    dsimp only [I_s]; linarith
  have h1mIs_pos : 0 < 1 - I_s := by linarith
  let c_lo : ℝ := (1 - M * I_s) / (1 - I_s)
  have hclo_pos : 0 < c_lo := div_pos (by nlinarith) h1mIs_pos
  let p_der : ℝ → ℝ := fun r => (1 - s_cut r) * c_lo + s_cut r * M
  have hp_cd : ContDiff ℝ ∞ p_der :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ))).mul contDiff_const).add
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const δ)).mul contDiff_const)
  have hp_pos : ∀ r, 0 < p_der r := fun r => by
    have h0 := Real.smoothTransition.nonneg ((r - (1 - 2 * δ)) / δ)
    have h1 := Real.smoothTransition.le_one ((r - (1 - 2 * δ)) / δ)
    dsimp only [p_der, s_cut]
    by_cases he : Real.smoothTransition ((r - (1 - 2 * δ)) / δ) = 0
    · rw [he]; linarith
    · have hp : 0 < Real.smoothTransition ((r - (1 - 2 * δ)) / δ) := lt_of_le_of_ne h0 (Ne.symm he)
      nlinarith
  let ρ_rad : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, p_der u
  have hρ_deriv : ∀ r, HasDerivAt ρ_rad (p_der r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hp_cd.continuous.intervalIntegrable 0 r)
      (hp_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 r))
      hp_cd.continuous.continuousAt
  have hρ_cd : ContDiff ℝ ∞ ρ_rad := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      change ContDiff ℝ 0 ρ_rad
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r => (hρ_deriv r).continuousAt)
    | succ m =>
      change ContDiff ℝ ((m : ℕ∞) + 1) ρ_rad
      rw [contDiff_succ_iff_deriv]
      exact ⟨fun r => (hρ_deriv r).differentiableAt, by simp,
        by rw [show deriv ρ_rad = p_der from funext fun r => (hρ_deriv r).deriv]; exact hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  have hρ_zero : ρ_rad 0 = 0 := intervalIntegral.integral_same
  have hρ_one : ρ_rad 1 = 1 := by
    dsimp only [ρ_rad, p_der]
    have h1 : (∫ u in (0 : ℝ)..1, ((1 - s_cut u) * c_lo + s_cut u * M)) =
        (1 - I_s) * c_lo + I_s * M := by
      have hi1 : IntervalIntegrable (fun u : ℝ => (1 - s_cut u) * c_lo) volume 0 1 :=
        ((continuous_const.sub hs_cont).mul continuous_const).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun u : ℝ => s_cut u * M) volume 0 1 :=
        (hs_cont.mul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) (hs_cont.intervalIntegrable (μ := volume) 0 1),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [h1]; dsimp only [c_lo]; field_simp [h1mIs_pos.ne']; ring
  have hρ_mono : StrictMono ρ_rad :=
    strictMono_of_deriv_pos fun r => by rw [(hρ_deriv r).deriv]; exact hp_pos r
  have hρ_lin_lo : ∀ r ≤ 1 - 2 * δ, ρ_rad r = c_lo * r := fun r hr => by
    have hcon : ∫ u in (0 : ℝ)..r, p_der u = ∫ _ in (0 : ℝ)..r, c_lo :=
      intervalIntegral.integral_congr fun u hu => by
        have hle : u ≤ 1 - 2 * δ := by
          rcases Set.mem_uIcc.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        have hs0 : s_cut u = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
        simp [p_der, hs0]
    dsimp only [ρ_rad]; rw [hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hρ_lin_hi : ∀ r ≥ 1 - δ, ρ_rad r = 1 + M * (r - 1) := fun r hr => by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hp_cd.continuous.intervalIntegrable 0 1) (hp_cd.continuous.intervalIntegrable 1 r)
    have hcon : ∫ u in (1 : ℝ)..r, p_der u = ∫ _ in (1 : ℝ)..r, M :=
      intervalIntegral.integral_congr fun u hu => by
        have hge : 1 - δ ≤ u := by
          rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hs1 : s_cut u = 1 :=
          Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
        simp [p_der, hs1]
    have h1r : ∫ u in (1 : ℝ)..r, p_der u = M * (r - 1) := by
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    change ρ_rad 1 + ∫ u in (1 : ℝ)..r, p_der u = ρ_rad r at hsp
    linarith [hρ_one, h1r]
  -- Helper: polar chart `(s, r) ↦ r • (circleParam s).val` is `LocalDiffeoAt` for `r > 0`:
  let polC : ℝ × ℝ → ℂ := fun q => q.2 • (circleParam q.1).val
  have hpolC_ld : ∀ {s r : ℝ}, 0 < r → LocalDiffeoAt polC (s, r) := fun {s r} hr =>
    ((localDiffeoAt_circleParam s).prodMap (LocalDiffeoAt.id r)).join
      (localDiffeoAt_fromPolar (q := (circleParam s, r)) hr)
  -- Step 2: Radial stretch `Φ_rad : ℂ → ℂ` on `[1/4, 1/2]`:
  let θ_inv : unitCircle → unitCircle := Function.invFun (fun v => radialDirection (γ v))
  have hθ_left : Function.LeftInverse θ_inv (fun v => radialDirection (γ v)) :=
    Function.leftInverse_invFun hθ_dif.bijective.1
  have hθ_right : Function.RightInverse θ_inv (fun v => radialDirection (γ v)) :=
    Function.rightInverse_invFun hθ_dif.bijective.2
  have hθ_inv_sm : ∀ w, SmoothAt θ_inv w := fun w => by
    obtain ⟨v, rfl⟩ := hθ_dif.bijective.2 w
    obtain ⟨g, hg⟩ := (hθ_dif.localDiffeoAt v).inverseGerms
    refine hg.flip.smoothAt.congrOfEqOnNhd ?_
    exact hg.rightInverseNear.mono fun y hy => by
      have hy' : radialDirection (γ (g y)) = y := hy
      calc θ_inv y = θ_inv (radialDirection (γ (g y))) := by rw [hy']
        _ = g y := hθ_left (g y)
  let radFn : unitCircle → ℝ := fun w => ‖γ (θ_inv w)‖
  have hrad_gt : ∀ w, r₀ < radFn w := fun w => hγ_rad (θ_inv w)
  have hrad_cd : ContDiff ℝ ∞ (fun u : ℝ => radFn (circleParam u)) :=
    contDiff_iff_contDiffAt.mpr fun s => by
      have hc : ContDiffAt ℝ ∞ (fun u : ℝ => γ (θ_inv (circleParam u))) s :=
        ((smoothAt_circleParam s).thenComp ((hθ_inv_sm _).thenComp (hγ_sm _))).contDiffAt
      have hns_pos : 0 < (γ (θ_inv (circleParam s))).re ^ 2 + (γ (θ_inv (circleParam s))).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr (hγ_ne (θ_inv (circleParam s)))
      have hsq : ContDiffAt ℝ ∞
          (fun u : ℝ => (γ (θ_inv (circleParam u))).re ^ 2 + (γ (θ_inv (circleParam u))).im ^ 2) s :=
        ((Complex.reCLM.contDiff.contDiffAt.comp s hc).pow 2).add
          ((Complex.imCLM.contDiff.contDiffAt.comp s hc).pow 2)
      refine (hsq.sqrt hns_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      dsimp only [radFn]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  let β_r : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 / 4 : ℝ)) / (1 / 4 : ℝ))
  have hβ_cd : ContDiff ℝ ∞ β_r :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hβ_mono : Monotone β_r := fun _ _ hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hab _) (by norm_num))
  have hβ_deriv_nn : ∀ r, 0 ≤ deriv β_r r := fun _ => hβ_mono.deriv_nonneg
  let r_lo : ℝ := min 1 c_lo * r₀
  have hrlo_pos : 0 < r_lo := mul_pos (lt_min one_pos hclo_pos) hr₀
  have hrlo_lt : ∀ (r : ℝ) (w : unitCircle), 1 / 4 ≤ r → r ≤ 1 / 2 →
      r_lo * r < ρ_rad r * radFn w := fun r w hr1 hr2 => by
    rw [hρ_lin_lo r (by linarith)]
    have h1 : r_lo ≤ c_lo * r₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) hr₀.le
    have h2 : c_lo * r₀ < c_lo * radFn w := mul_lt_mul_of_pos_left (hrad_gt w) hclo_pos
    calc r_lo * r ≤ (c_lo * r₀) * r := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ < (c_lo * radFn w) * r := mul_lt_mul_of_pos_right h2 (by linarith)
      _ = c_lo * r * radFn w := by ring
  let R : ℝ → unitCircle → ℝ := fun r w =>
    (1 - β_r r) * (r_lo * r) + β_r r * (ρ_rad r * radFn w)
  have hR_lo : ∀ r ≤ 1 / 4, ∀ w, R r w = r_lo * r := fun r hr w => by
    have : β_r r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [R, this]
  have hR_hi : ∀ r ≥ 1 / 2, ∀ w, R r w = ρ_rad r * radFn w := fun r hr w => by
    have : β_r r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [R, this]
  have hR_deriv : ∀ r w, HasDerivAt (fun x => R x w)
      (deriv β_r r * (ρ_rad r * radFn w - r_lo * r) +
        (1 - β_r r) * r_lo + β_r r * (p_der r * radFn w)) r := fun r w => by
    have hb : HasDerivAt β_r (deriv β_r r) r := (hβ_cd.differentiable (by simp) r).hasDerivAt
    exact (((hb.const_sub 1).mul ((hasDerivAt_id r).const_mul r_lo)).add
      (hb.mul ((hρ_deriv r).mul_const (radFn w)))).congr_deriv (by simp; ring)
  have hR_deriv_pos : ∀ r : ℝ, ∀ w, 0 < deriv (fun x => R x w) r := fun r w => by
    rw [(hR_deriv r w).deriv]
    have hb0 : 0 ≤ β_r r := Real.smoothTransition.nonneg _
    have hb1 : β_r r ≤ 1 := Real.smoothTransition.le_one _
    have hterm1 : 0 ≤ deriv β_r r * (ρ_rad r * radFn w - r_lo * r) := by
      by_cases hmid : 1 / 4 ≤ r ∧ r ≤ 1 / 2
      · exact mul_nonneg (hβ_deriv_nn r) (by linarith [hrlo_lt r w hmid.1 hmid.2])
      · have hzero : deriv β_r r = 0 := by
          rcases not_and_or.mp hmid with hlt | hgt
          · push Not at hlt
            have hev : β_r =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx =>
                Real.smoothTransition.zero_of_nonpos
                  (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.mp hx]) (by norm_num))
            rw [hev.deriv_eq, deriv_const]
          · push Not at hgt
            have hev : β_r =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx =>
                Real.smoothTransition.one_of_one_le
                  ((one_le_div (by norm_num : (0 : ℝ) < 1 / 4)).mpr (by linarith [Set.mem_Ioi.mp hx]))
            rw [hev.deriv_eq, deriv_const]
        rw [hzero, zero_mul]
    have hp_rad : 0 < p_der r * radFn w := mul_pos (hp_pos r) (hr₀.trans (hrad_gt w))
    by_cases hbe : β_r r = 0
    · rw [hbe]; linarith
    · have : 0 < β_r r := lt_of_le_of_ne hb0 (Ne.symm hbe)
      nlinarith
  have hR_mono : ∀ w, StrictMono (fun r => R r w) := fun w =>
    strictMono_of_deriv_pos fun r => hR_deriv_pos r w
  have hR_zero : ∀ w, R 0 w = 0 := fun w => by rw [hR_lo 0 (by norm_num) w, mul_zero]
  have hR_pos : ∀ {r : ℝ}, 0 < r → ∀ w, 0 < R r w := fun {r} hr w =>
    hR_zero w ▸ hR_mono w hr
  let Φ_rad : ℂ → ℂ := fun z =>
    if z = 0 then 0 else R ‖z‖ (radialDirection z) • (radialDirection z).val
  have hΦ_lo : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → Φ_rad z = r_lo • z := fun z hz => by
    by_cases h0 : z = 0
    · simp [Φ_rad, h0]
    · simp only [Φ_rad, h0, ↓reduceIte, hR_lo _ hz, mul_smul, scale_radialDirection]
  have hΦ_hi : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → Φ_rad z = ρ_rad ‖z‖ • γ (θ_inv (radialDirection z)) :=
    fun z hz => by
      have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      simp only [Φ_rad, h0, ↓reduceIte, hR_hi _ hz]
      have hsc : radFn (radialDirection z) • (radialDirection z).val =
          γ (θ_inv (radialDirection z)) := by
        have h := scale_radialDirection (γ (θ_inv (radialDirection z)))
        rw [show radialDirection (γ (θ_inv (radialDirection z))) = radialDirection z from
          hθ_right (radialDirection z)] at h
        exact h
      rw [mul_smul, hsc]
  have hΦ_diffeo : DiffeoOn Φ_rad closedUnitDisk := by
    refine ⟨fun z _ => ?_, fun z₁ _ z₂ _ hEq => ?_⟩
    · by_cases hsm_r : ‖z‖ < 1 / 4
      · have hev : Φ_rad =ᶠ[𝓝 z] fun x => r_lo • x :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (show 0 < 1 / 4 - ‖z‖ by linarith))
            fun x hx => hΦ_lo x (by
              have := norm_sub_norm_le x z; rw [mem_ball, dist_eq_norm] at hx; linarith)
        have hlin : LocalDiffeoAt (fun x : ℂ => r_lo • x) z :=
          (LeftInverseGerm.immersionAt (g := fun x : ℂ => r_lo⁻¹ • x)
            ⟨by fun_prop, by fun_prop,
             Eventually.of_forall fun x => by
               dsimp only [Function.comp_apply, id_eq]
               rw [smul_smul, inv_mul_cancel₀ hrlo_pos.ne', one_smul]⟩).localDiffeoAt_of_dim_eq
            (by simp [localDim_eq_finrank])
        exact hlin.congrNear hev
      · push Not at hsm_r
        have hz_pos : 0 < ‖z‖ := by linarith
        obtain ⟨s, hs⟩ := circleParam_surj (radialDirection z)
        have hpol_eq : polC (s, ‖z‖) = z := by
          change ‖z‖ • (circleParam s).val = z; rw [hs, scale_radialDirection]
        have hcdR : ContDiff ℝ ∞ (fun q : ℝ × ℝ => R q.2 (circleParam q.1)) := by
          unfold R
          exact ((contDiff_const.sub (hβ_cd.comp contDiff_snd)).mul
            (contDiff_const.mul contDiff_snd)).add
            ((hβ_cd.comp contDiff_snd).mul
              ((hρ_cd.comp contDiff_snd).mul (hrad_cd.comp contDiff_fst)))
        have hsh := fs_localDiffeoAt_shear_snd (f := fun u r => R r (circleParam u)) hcdR
          (hR_deriv_pos ‖z‖ (circleParam s)).ne'
        have hcomp_ld : LocalDiffeoAt (Φ_rad ∘ polC) (s, ‖z‖) := by
          refine (hsh.join (hpolC_ld (hR_pos hz_pos (circleParam s)))).congrNear ?_
          filter_upwards [(continuous_snd.continuousAt.eventually (Ioi_mem_nhds hz_pos))] with q hq
          have hq_ne : polC q ≠ 0 := smul_ne_zero hq.ne' (unitSphere.ne _)
          have hq_norm : ‖polC q‖ = q.2 := norm_fromPolar (q := (circleParam q.1, q.2)) hq.le
          have hq_dir : radialDirection (polC q) = circleParam q.1 :=
            radialDirection_fromPolar (q := (circleParam q.1, q.2)) hq
          change (if polC q = 0 then 0 else R ‖polC q‖ (radialDirection (polC q)) • (radialDirection (polC q)).val) =
            R q.2 (circleParam q.1) • (circleParam q.1).val
          simp only [hq_ne, ↓reduceIte, hq_norm, hq_dir]
        obtain ⟨g, hg⟩ := (hpolC_ld hz_pos (s := s)).inverseGerms
        have hstep_ld : LocalDiffeoAt ((Φ_rad ∘ polC) ∘ g) (polC (s, ‖z‖)) :=
          hg.flip.localDiffeoAt.join (by rw [hg.leftInverse_apply]; exact hcomp_ld)
        have hloc_pol : LocalDiffeoAt Φ_rad (polC (s, ‖z‖)) :=
          hstep_ld.congrNear (hg.rightInverseNear.mono fun _ e => congrArg Φ_rad e.symm)
        exact hpol_eq ▸ hloc_pol
    · by_cases h1 : z₁ = 0
      · subst h1; simp only [Φ_rad, ↓reduceIte] at hEq
        by_contra h2
        have h2' : z₂ ≠ 0 := Ne.symm h2
        simp only [h2', ↓reduceIte] at hEq
        exact (smul_ne_zero (hR_pos (norm_pos_iff.mpr h2') _).ne' (unitSphere.ne _)) hEq.symm
      · by_cases h2 : z₂ = 0
        · subst h2; simp only [Φ_rad, h1, ↓reduceIte] at hEq
          exact ((smul_ne_zero (hR_pos (norm_pos_iff.mpr h1) _).ne' (unitSphere.ne _)) hEq).elim
        · simp only [Φ_rad, h1, h2, ↓reduceIte] at hEq
          have hp := fromPolar_inj
            (q := (radialDirection z₁, R ‖z₁‖ (radialDirection z₁)))
            (c := (radialDirection z₂, R ‖z₂‖ (radialDirection z₂)))
            (hR_pos (norm_pos_iff.mpr h1) _) (hR_pos (norm_pos_iff.mpr h2) _) hEq
          have hdir : radialDirection z₁ = radialDirection z₂ := congrArg Prod.fst hp
          have hrad_eq : R ‖z₁‖ (radialDirection z₁) = R ‖z₂‖ (radialDirection z₁) := by
            have hsnd : R ‖z₁‖ (radialDirection z₁) = R ‖z₂‖ (radialDirection z₂) := congrArg Prod.snd hp
            rwa [← hdir] at hsnd
          have hn : ‖z₁‖ = ‖z₂‖ := (hR_mono _).injective hrad_eq
          rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hn, hdir]
  -- Step 3: Smooth branch-cut-free angular isotopy `Θ_ang : ℂ → ℂ` on `[1/8, 1/4]`:
  obtain ⟨s₀, _, hs₀_eq⟩ := circleParam_Ico (0 : ℝ) v₀
  let angVel : ℝ → ℝ := fun u => fsCurveWindingDeriv γ u / (2 * Real.pi * ‖γ (circleParam u)‖ ^ 2)
  have hangVel_pos : ∀ u, 0 < angVel u := fun u =>
    div_pos (hγ_star u) (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (hγ_ne _))))
  have hangVel_per : ∀ u, angVel (u + 1) = angVel u := fun u => by
    have hper_γ : ∀ x, γ (circleParam (x + 1)) = γ (circleParam x) := fun x => by
      rw [circleParam_add, circleParam_one, mul_one]
    have hdr : deriv (fun x => (γ (circleParam x)).re) (u + 1) =
        deriv (fun x => (γ (circleParam x)).re) u := by
      have h1 := ((show ContDiffAt ℝ ∞ (fun x => (γ (circleParam x)).re) (u + 1) from
        Complex.reCLM.contDiff.contDiffAt.comp _ ((smoothAt_circleParam _).thenComp (hγ_sm _)).contDiffAt).differentiableAt (by simp)).hasDerivAt.comp u
        ((hasDerivAt_id u).add_const 1)
      have h2 : (fun x => (γ (circleParam (x + 1))).re) = fun x => (γ (circleParam x)).re :=
        funext fun x => congrArg Complex.re (hper_γ x)
      change HasDerivAt (fun x => (γ (circleParam (x + 1))).re) _ u at h1
      rw [h2, mul_one] at h1; exact h1.deriv.symm
    have hdi : deriv (fun x => (γ (circleParam x)).im) (u + 1) =
        deriv (fun x => (γ (circleParam x)).im) u := by
      have h1 := ((show ContDiffAt ℝ ∞ (fun x => (γ (circleParam x)).im) (u + 1) from
        Complex.imCLM.contDiff.contDiffAt.comp _ ((smoothAt_circleParam _).thenComp (hγ_sm _)).contDiffAt).differentiableAt (by simp)).hasDerivAt.comp u
        ((hasDerivAt_id u).add_const 1)
      have h2 : (fun x => (γ (circleParam (x + 1))).im) = fun x => (γ (circleParam x)).im :=
        funext fun x => congrArg Complex.im (hper_γ x)
      change HasDerivAt (fun x => (γ (circleParam (x + 1))).im) _ u at h1
      rw [h2, mul_one] at h1; exact h1.deriv.symm
    dsimp only [angVel, fsCurveWindingDeriv]
    rw [hper_γ u, hdr, hdi]
  have hangVel_cd : ContDiff ℝ ∞ angVel := by
    have hderiv_inf : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun {f} hf => by
      rw [contDiff_infty]; intro n
      have h1 : ContDiff ℝ ((n : ℕ∞) + 1) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    have hγc : ContDiff ℝ ∞ (fun u => γ (circleParam u)) :=
      contDiff_iff_contDiffAt.mpr fun u => ((smoothAt_circleParam u).thenComp (hγ_sm _)).contDiffAt
    have hre := Complex.reCLM.contDiff.comp hγc
    have him := Complex.imCLM.contDiff.comp hγc
    have hnum : ContDiff ℝ ∞ (fsCurveWindingDeriv γ) :=
      (hre.mul (hderiv_inf him)).sub (him.mul (hderiv_inf hre))
    have hns : ContDiff ℝ ∞ (fun u => ‖γ (circleParam u)‖ ^ 2) := by
      have heq : (fun u => ‖γ (circleParam u)‖ ^ 2) =
          fun u => (γ (circleParam u)).re ^ 2 + (γ (circleParam u)).im ^ 2 :=
        funext fun u => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]; exact (hre.pow 2).add (him.pow 2)
    exact hnum.div (contDiff_const.mul hns) fun u =>
      mul_ne_zero (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hγ_ne _)))
  let L_full : ℝ → ℝ := fun s => ∫ u in s₀..s, angVel u
  have hL_deriv : ∀ s, HasDerivAt L_full (angVel s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hangVel_cd.continuous.intervalIntegrable s₀ s)
      (hangVel_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
      hangVel_cd.continuous.continuousAt
  have hL_cd : ContDiff ℝ ∞ L_full := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      change ContDiff ℝ 0 L_full
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => (hL_deriv s).continuousAt)
    | succ m =>
      change ContDiff ℝ ((m : ℕ∞) + 1) L_full
      rw [contDiff_succ_iff_deriv]
      exact ⟨fun s => (hL_deriv s).differentiableAt, by simp,
        by rw [show deriv L_full = angVel from funext fun s => (hL_deriv s).deriv]; exact hangVel_cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  have hL_s0 : L_full s₀ = 0 := intervalIntegral.integral_same
  have hL_mono : StrictMono L_full :=
    strictMono_of_deriv_pos fun s => by rw [(hL_deriv s).deriv]; exact hangVel_pos s
  -- Prove `circleParam (L_full s) = radialDirection (γ (circleParam s))` for all `s : ℝ` via local constancy:
  have hL_proj : ∀ s : ℝ, circleParam (L_full s) = radialDirection (γ (circleParam s)) := by
    let Q : ℝ → unitCircle := fun s => circleParam (L_full s) * (radialDirection (γ (circleParam s)))⁻¹
    have hQ_s0 : Q s₀ = 1 := by simp [Q, hL_s0, hs₀_eq, hv₀]
    have hQ_const : ∀ s : ℝ, Q s = 1 := by
      have hQ_loc : ∀ s : ℝ, ∀ᶠ u in 𝓝 s, Q u = Q s := fun s => by
        obtain ⟨a, ha⟩ : ∃ a : ℝ, radialDirection (γ (circleParam s)) ≠ circleParam a := by
          by_cases h1 : radialDirection (γ (circleParam s)) = 1
          · refine ⟨1 / 2, fun h => ?_⟩
            rw [h1] at h; have hv := congrArg Subtype.val h; rw [circleParam_val] at hv
            have : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by push_cast; ring
            rw [this, Complex.exp_pi_mul_I] at hv; change (1 : ℂ) = -1 at hv; norm_num at hv
          · exact ⟨0, by simpa [circleParam_zero] using h1⟩
        have hcont_r : ContinuousAt (fun u => radialDirection (γ (circleParam u))) s :=
          ((smoothAt_circleParam s).thenComp ((hγ_sm _).thenComp (SmoothAt.radialDirection_smoothAt (hγ_ne _)))).continuousAt
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont_r.eventually_ne ha)
        let diff_fn : ℝ → ℝ := fun u => L_full u - argumentLift a (radialDirection (γ (circleParam u)))
        have hd0 : ∀ u ∈ ball s ε, HasDerivAt diff_fn 0 u := fun u hu => by
          have h1 := hL_deriv u
          have h2 := hasDerivAt_argumentLift_radialDirection hγ_sm (hγ_ne _) (hball hu)
          exact (h1.sub h2).congr_deriv (sub_self _)
        have hcon : ∀ u ∈ ball s ε, diff_fn u = diff_fn s :=
          fun u hu => (convex_ball s ε).is_const_of_fderivWithin_eq_zero
            (fun y hy => (hd0 y hy).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              rw [(hd0 y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin
                (isOpen_ball.uniqueDiffWithinAt hy)]
              ext; simp)
            hu (mem_ball_self hε)
        filter_upwards [ball_mem_nhds s hε] with u hu
        have heq := hcon u hu
        dsimp only [Q]
        have hcu : circleParam (L_full u) = circleParam (diff_fn u) * radialDirection (γ (circleParam u)) := by
          rw [← circleParam_argumentLift a (radialDirection (γ (circleParam u))), ← circleParam_add]
          congr 1; dsimp only [diff_fn]; ring
        have hcs : circleParam (L_full s) = circleParam (diff_fn s) * radialDirection (γ (circleParam s)) := by
          rw [← circleParam_argumentLift a (radialDirection (γ (circleParam s))), ← circleParam_add]
          congr 1; dsimp only [diff_fn]; ring
        rw [hcu, hcs, heq, mul_inv_cancel_right, mul_inv_cancel_right]
      have hcl : IsClopen {s : ℝ | Q s = 1} := by
        refine ⟨?_, ?_⟩
        · rw [isClosed_iff_frequently]
          intro s hs
          obtain ⟨u, hu1, hu2⟩ := (hs.and_eventually (hQ_loc s)).exists
          exact hu2.symm.trans hu1
        · rw [isOpen_iff_mem_nhds]
          intro s hs
          exact (hQ_loc s).mono fun u hu => hu.trans hs
      have huniv := hcl.eq_univ ⟨s₀, hQ_s0⟩
      intro s; exact show s ∈ {s : ℝ | Q s = 1} by rw [huniv]; trivial
    intro s; exact eq_of_mul_inv_eq_one (hQ_const s)
  have hL_add_one : ∀ s : ℝ, L_full (s + 1) = L_full s + 1 := by
    have hstep_const : ∀ s : ℝ, L_full (s + 1) - L_full s = L_full (s₀ + 1) := fun s => by
      have hd : ∀ x, HasDerivAt (fun t => L_full (t + 1) - L_full t) 0 x := fun x => by
        have h1 := (hL_deriv (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
        rw [mul_one, hangVel_per x] at h1
        exact (h1.sub (hL_deriv x)).congr_deriv (sub_self _)
      have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => (hd x).deriv) s s₀
      simpa [hL_s0] using hc
    have hcp1 : circleParam (L_full (s₀ + 1)) = 1 := by
      rw [hL_proj, circleParam_add, circleParam_one, mul_one, hs₀_eq, hv₀]
    have hpos1 : 0 < L_full (s₀ + 1) := hL_s0 ▸ hL_mono (by linarith)
    have hle1 : L_full (s₀ + 1) ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by linarith : s₀ ≤ s₀ + 1)
        hL_cd.continuous.continuousOn ⟨by linarith [hL_s0], hgt.le⟩
      have hu_gt : s₀ < u := lt_of_le_of_ne hu_mem.1 (fun h => by rw [← h, hL_s0] at hu_eq; norm_num at hu_eq)
      have hu_lt : u < s₀ + 1 := lt_of_le_of_ne hu_mem.2 (fun h => by rw [h] at hu_eq; linarith)
      have h1 : radialDirection (γ (circleParam u)) = 1 := by
        rw [← hL_proj u, hu_eq, circleParam_one]
      have hveq : circleParam u = circleParam s₀ := hs₀_eq ▸ huniq _ h1
      have := circleParam_inj_Ico s₀ ⟨hu_gt.le, hu_lt⟩ ⟨le_rfl, by linarith⟩ hveq
      linarith
    have heq1 : L_full (s₀ + 1) = 1 := by
      by_contra hne
      have hlt : L_full (s₀ + 1) < 1 := lt_of_le_of_ne hle1 hne
      have := circleParam_inj_Ico (0 : ℝ) ⟨hpos1.le, by linarith⟩ ⟨le_rfl, by norm_num⟩
        (by rw [hcp1, circleParam_zero])
      linarith
    intro s; linarith [hstep_const s]
  let β_a : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 / 8 : ℝ)) / (1 / 8 : ℝ))
  have hβa_cd : ContDiff ℝ ∞ β_a :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let g_ang : ℝ → ℝ → ℝ := fun s r => (1 - β_a r) * (s - s₀) + β_a r * L_full s
  have hgang_per : ∀ s r, g_ang (s + 1) r = g_ang s r + 1 := fun s r => by
    dsimp only [g_ang]; rw [hL_add_one s]; ring
  have hgang_per_int : ∀ (n : ℤ) (s r : ℝ), g_ang (s + n) r = g_ang s r + n := fun n s r => by
    induction n using Int.induction_on generalizing s with
    | zero => simp
    | succ m ih =>
      have : s + ↑((m : ℤ) + 1) = (s + ↑(m : ℤ)) + 1 := by push_cast; ring
      rw [this, hgang_per, ih]; push_cast; ring
    | pred m ih =>
      have h1 := hgang_per (s + (-↑m - 1)) r
      have h2 : s + (-↑m - 1) + 1 = s + (-↑m) := by ring
      rw [h2] at h1
      have h3 := ih s; push_cast at h3 ⊢; linarith
  have hgang_circle_well : ∀ {s₁ s₂ r : ℝ}, circleParam s₁ = circleParam s₂ →
      circleParam (g_ang s₁ r) = circleParam (g_ang s₂ r) := fun {s₁ s₂ r} h => by
    obtain ⟨n, hn⟩ := circleParam_eq.mp h
    rw [hn, hgang_per_int, circleParam_add, circleParam_int, mul_one]
  have hgang_deriv : ∀ s r, HasDerivAt (fun u => g_ang u r) ((1 - β_a r) + β_a r * angVel s) s :=
    fun s r =>
      ((((hasDerivAt_id s).sub_const s₀).const_mul (1 - β_a r)).add
        ((hL_deriv s).const_mul (β_a r))).congr_deriv (by ring)
  have hgang_deriv_pos : ∀ s r, 0 < deriv (fun u => g_ang u r) s := fun s r => by
    rw [(hgang_deriv s r).deriv]
    have hb0 : 0 ≤ β_a r := Real.smoothTransition.nonneg _
    have hb1 : β_a r ≤ 1 := Real.smoothTransition.le_one _
    by_cases hbe : β_a r = 0
    · rw [hbe]; norm_num
    · have : 0 < β_a r := lt_of_le_of_ne hb0 (Ne.symm hbe)
      nlinarith [hangVel_pos s]
  have hgang_mono : ∀ r, StrictMono (fun s => g_ang s r) := fun r =>
    strictMono_of_deriv_pos fun s => hgang_deriv_pos s r
  let Θ_ang : ℂ → ℂ := fun z =>
    if z = 0 then 0 else ‖z‖ • (circleParam (g_ang (argumentLift 0 (radialDirection z)) ‖z‖)).val
  have hΘ_pol : ∀ (s r : ℝ), 0 < r → Θ_ang (polC (s, r)) = polC (g_ang s r, r) := fun s r hr => by
    have hne : polC (s, r) ≠ 0 := smul_ne_zero hr.ne' (unitSphere.ne _)
    have hnm : ‖polC (s, r)‖ = r := norm_fromPolar (q := (circleParam s, r)) hr.le
    have hdir : radialDirection (polC (s, r)) = circleParam s :=
      radialDirection_fromPolar (q := (circleParam s, r)) hr
    simp only [Θ_ang, hne, ↓reduceIte, hnm, hdir]
    congr 1; exact congrArg Subtype.val (hgang_circle_well (circleParam_argumentLift 0 _))
  have hΘ_norm : ∀ z : ℂ, ‖Θ_ang z‖ = ‖z‖ := fun z => by
    by_cases h0 : z = 0
    · simp [Θ_ang, h0]
    · simp only [Θ_ang, h0, ↓reduceIte, norm_smul, norm_norm, unitSphere.unit, mul_one]
  have hΘ_lo : ∀ z : ℂ, ‖z‖ ≤ 1 / 8 → Θ_ang z = (circleParam (-s₀)).val * z := fun z hz => by
    by_cases h0 : z = 0
    · simp [Θ_ang, h0]
    · have hba : β_a ‖z‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [Θ_ang, h0, ↓reduceIte, g_ang, hba, sub_zero, one_mul, zero_mul, add_zero]
      have hcp : circleParam (argumentLift 0 (radialDirection z) - s₀) =
          circleParam (-s₀) * radialDirection z := by
        rw [sub_eq_add_neg, add_comm, circleParam_add, circleParam_argumentLift]
      rw [hcp]
      change ‖z‖ • ((circleParam (-s₀)).val * (radialDirection z).val) = (circleParam (-s₀)).val * z
      rw [← mul_smul_comm, scale_radialDirection]
  have hΘ_hi : ∀ z : ℂ, 1 / 4 ≤ ‖z‖ →
      Θ_ang z = ‖z‖ • (radialDirection (γ (radialDirection z))).val := fun z hz => by
    have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hba : β_a ‖z‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [Θ_ang, h0, ↓reduceIte, g_ang, hba, sub_self, zero_mul, zero_add, one_mul,
      hL_proj, circleParam_argumentLift]
  have hΘ_diffeo : DiffeoOn Θ_ang closedUnitDisk := by
    refine ⟨fun z _ => ?_, fun z₁ _ z₂ _ hEq => ?_⟩
    · by_cases hsm_r : ‖z‖ < 1 / 8
      · have hev : Θ_ang =ᶠ[𝓝 z] fun x => (circleParam (-s₀)).val * x :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (show 0 < 1 / 8 - ‖z‖ by linarith))
            fun x hx => hΘ_lo x (by
              have := norm_sub_norm_le x z; rw [mem_ball, dist_eq_norm] at hx; linarith)
        have hrot_ne : (circleParam (-s₀)).val ≠ 0 := unitSphere.ne _
        have hlin : LocalDiffeoAt (fun x : ℂ => (circleParam (-s₀)).val * x) z :=
          (LeftInverseGerm.immersionAt (g := fun x : ℂ => ((circleParam (-s₀)).val)⁻¹ * x)
            ⟨by fun_prop, by fun_prop,
             Eventually.of_forall fun x => by
               dsimp only [Function.comp_apply, id_eq]
               rw [← mul_assoc, inv_mul_cancel₀ hrot_ne, one_mul]⟩).localDiffeoAt_of_dim_eq
            (by simp [localDim_eq_finrank])
        exact hlin.congrNear hev
      · push Not at hsm_r
        have hz_pos : 0 < ‖z‖ := by linarith
        obtain ⟨s, hs⟩ := circleParam_surj (radialDirection z)
        have hpol_eq : polC (s, ‖z‖) = z := by
          change ‖z‖ • (circleParam s).val = z; rw [hs, scale_radialDirection]
        have hcdG : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g_ang q.1 q.2) := by
          unfold g_ang
          exact ((contDiff_const.sub (hβa_cd.comp contDiff_snd)).mul
            (contDiff_fst.sub contDiff_const)).add
            ((hβa_cd.comp contDiff_snd).mul (hL_cd.comp contDiff_fst))
        have hsh := fs_localDiffeoAt_shear_fst hcdG (hgang_deriv_pos s ‖z‖).ne'
        have hcomp_ld : LocalDiffeoAt (Θ_ang ∘ polC) (s, ‖z‖) :=
          (hsh.join (hpolC_ld hz_pos)).congrNear
            ((continuous_snd.continuousAt.eventually (Ioi_mem_nhds hz_pos)).mono
              fun q hq => hΘ_pol q.1 q.2 hq)
        obtain ⟨g, hg⟩ := (hpolC_ld hz_pos (s := s)).inverseGerms
        have hstep_ld : LocalDiffeoAt ((Θ_ang ∘ polC) ∘ g) (polC (s, ‖z‖)) :=
          hg.flip.localDiffeoAt.join (by rw [hg.leftInverse_apply]; exact hcomp_ld)
        have hloc_pol : LocalDiffeoAt Θ_ang (polC (s, ‖z‖)) :=
          hstep_ld.congrNear (hg.rightInverseNear.mono fun _ e => congrArg Θ_ang e.symm)
        exact hpol_eq ▸ hloc_pol
    · have hn : ‖z₁‖ = ‖z₂‖ := by rw [← hΘ_norm z₁, ← hΘ_norm z₂, hEq]
      by_cases h1 : z₁ = 0
      · subst h1; simp only [norm_zero] at hn; exact (norm_eq_zero.mp hn.symm).symm
      · have h2 : z₂ ≠ 0 := norm_pos_iff.mp (by rw [← hn]; exact norm_pos_iff.mpr h1)
        simp only [Θ_ang, h1, h2, ↓reduceIte, hn] at hEq
        have hcp := Subtype.ext (smul_right_injective ℂ (norm_pos_iff.mpr h2).ne' hEq)
        set a₁ := argumentLift 0 (radialDirection z₁)
        set a₂ := argumentLift 0 (radialDirection z₂)
        have ha₁ : a₁ ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using argumentLift_mem 0 (radialDirection z₁)
        have ha₂ : a₂ ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using argumentLift_mem 0 (radialDirection z₂)
        have hg1 : g_ang a₁ ‖z₂‖ ∈ Ico (g_ang 0 ‖z₂‖) (g_ang 0 ‖z₂‖ + 1) :=
          ⟨(hgang_mono _).monotone ha₁.1, by rw [← hgang_per 0, zero_add]; exact hgang_mono _ ha₁.2⟩
        have hg2 : g_ang a₂ ‖z₂‖ ∈ Ico (g_ang 0 ‖z₂‖) (g_ang 0 ‖z₂‖ + 1) :=
          ⟨(hgang_mono _).monotone ha₂.1, by rw [← hgang_per 0, zero_add]; exact hgang_mono _ ha₂.2⟩
        have hga : g_ang a₁ ‖z₂‖ = g_ang a₂ ‖z₂‖ := circleParam_inj_Ico _ hg1 hg2 hcp
        have ha_eq : a₁ = a₂ := (hgang_mono _).injective hga
        have hdir : radialDirection z₁ = radialDirection z₂ := by
          dsimp only [a₁, a₂] at ha_eq
          rw [← circleParam_argumentLift 0 (radialDirection z₁),
              ← circleParam_argumentLift 0 (radialDirection z₂), ha_eq]
        rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hn, hdir]
  -- Step 4: Compose `d := Φ_rad ∘ Θ_ang`!
  let d : ℂ → ℂ := Φ_rad ∘ Θ_ang
  have hmaps : MapsTo Θ_ang closedUnitDisk closedUnitDisk := fun z hz => by
    rw [mem_closedUnitDisk_iff, hΘ_norm]; exact mem_closedUnitDisk_iff.mp hz
  have hd_hi : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → d z = ρ_rad ‖z‖ • γ (radialDirection z) := fun z hz => by
    change Φ_rad (Θ_ang z) = _
    rw [hΦ_hi (Θ_ang z) (by rw [hΘ_norm]; exact hz), hΘ_norm, hΘ_hi z (by linarith)]
    have hdir : radialDirection (‖z‖ • (radialDirection (γ (radialDirection z))).val) =
        radialDirection (γ (radialDirection z)) :=
      radialDirection_fromPolar (q := (radialDirection (γ (radialDirection z)), ‖z‖)) (by linarith)
    rw [hdir, hθ_left]
  refine ⟨d, δ, hδ0, hδ4, hΘ_diffeo.join hΦ_diffeo hmaps, ?_, ?_, ?_⟩
  · intro v
    have h := hd_hi v.val (by rw [v.unit]; norm_num)
    rw [v.unit, hρ_one, one_smul, radialDirection_at] at h
    exact h
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    by_cases h0 : z = 0
    · refine ⟨0, v₀, le_rfl, zero_lt_one, ?_⟩
      simp [d, h0, Θ_ang, Φ_rad]
    · have hΘ_ne : Θ_ang z ≠ 0 := by rw [← norm_pos_iff, hΘ_norm]; exact norm_pos_iff.mpr h0
      set w := radialDirection (Θ_ang z)
      have hsc : radFn w • w.val = γ (θ_inv w) := by
        have h := scale_radialDirection (γ (θ_inv w))
        rw [show radialDirection (γ (θ_inv w)) = w from hθ_right w] at h
        exact h
      have hrad_pos : 0 < radFn w := hr₀.trans (hrad_gt w)
      have hR_lt : R ‖z‖ w < radFn w := by
        have h : R ‖z‖ w < R 1 w := hR_mono w hz
        rwa [hR_hi 1 (by norm_num) w, hρ_one, one_mul] at h
      refine ⟨R ‖z‖ w / radFn w, θ_inv w, div_nonneg (hR_pos (norm_pos_iff.mpr h0) w).le hrad_pos.le,
        (div_lt_one hrad_pos).mpr hR_lt, ?_⟩
      change Φ_rad (Θ_ang z) = _
      simp only [Φ_rad, hΘ_ne, ↓reduceIte, hΘ_norm]
      rw [← hsc, smul_smul, div_mul_cancel₀ _ hrad_pos.ne']
  · intro z hz
    rw [hd_hi z (by linarith), hρ_lin_hi ‖z‖ hz.le]

end StarShapedDiskBuilder

/-! ## Section 4 — Elementary `GL⁺(2, ℝ)` Nullhomotopy & Rounded Teardrop Loop -/

section FramingAndLoop

/-- Real-linear 2×2 matrix CLM `z ↦ (a Re z + b Im z) + i (c Re z + d Im z)` on `ℂ`. -/
def fsMat2CLM (a b c d : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((a • Complex.reCLM + b • Complex.imCLM).prod (c • Complex.reCLM + d • Complex.imCLM))

lemma fsMat2CLM_apply (a b c d : ℝ) (z : ℂ) :
    fsMat2CLM a b c d z = toComplex (a * z.re + b * z.im) (c * z.re + d * z.im) := rfl

lemma fsMat2CLM_isInvertible {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (fsMat2CLM a b c d).IsInvertible := by
  let Δ := a * d - b * c
  let e : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fsMat2CLM a b c d
          invFun := fsMat2CLM (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)
          left_inv := fun z => by
            apply Complex.ext <;> simp only [fsMat2CLM_apply, toComplex_re, toComplex_im]
            · calc (d / Δ) * (a * z.re + b * z.im) + (-b / Δ) * (c * z.re + d * z.im)
                  = ((a * d - b * c) / Δ) * z.re := by ring
                _ = z.re := by rw [div_self hdet, one_mul]
            · calc (-c / Δ) * (a * z.re + b * z.im) + (a / Δ) * (c * z.re + d * z.im)
                  = ((a * d - b * c) / Δ) * z.im := by ring
                _ = z.im := by rw [div_self hdet, one_mul]
          right_inv := fun z => by
            apply Complex.ext <;> simp only [fsMat2CLM_apply, toComplex_re, toComplex_im]
            · calc a * (d / Δ * z.re + -b / Δ * z.im) + b * (-c / Δ * z.re + a / Δ * z.im)
                  = ((a * d - b * c) / Δ) * z.re := by ring
                _ = z.re := by rw [div_self hdet, one_mul]
            · calc c * (d / Δ * z.re + -b / Δ * z.im) + d * (-c / Δ * z.re + a / Δ * z.im)
                  = ((a * d - b * c) / Δ) * z.im := by ring
                _ = z.im := by rw [div_self hdet, one_mul]
          map_add' := (fsMat2CLM a b c d).map_add
          map_smul' := (fsMat2CLM a b c d).map_smul }
      continuous_toFun := (fsMat2CLM a b c d).continuous
      continuous_invFun := (fsMat2CLM (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)).continuous }
  exact ⟨e, ContinuousLinearMap.ext fun _ => rfl⟩

lemma fs_continuous_mat2CLM {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => fsMat2CLM (a x) (b x) (c x) (d x)) := by
  have h1 : Continuous (fun x => a x • Complex.reCLM + b x • Complex.imCLM) :=
    (ha.smul continuous_const).add (hb.smul continuous_const)
  have h2 : Continuous (fun x => c x • Complex.reCLM + d x • Complex.imCLM) :=
    (hc.smul continuous_const).add (hd.smul continuous_const)
  have hcomp : (fun x => (a x • Complex.reCLM + b x • Complex.imCLM).prod
      (c x • Complex.reCLM + d x • Complex.imCLM)) =
      fun x => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (a x • Complex.reCLM + b x • Complex.imCLM) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (c x • Complex.reCLM + d x • Complex.imCLM) := by
    funext x; ext z <;> simp
  exact continuous_const.clm_comp (hcomp ▸ (continuous_const.clm_comp h1).add (continuous_const.clm_comp h2))

/-- **Elementary Nullhomotopy Criterion in `GL⁺(2, ℝ)` (`fs_nullhomotopic_pos_col1_det`)**:
Any continuous loop `M : unitCircle → ℂ →L[ℝ] ℂ` with `(M u 1).re > 0` and
`det (M u) = (M u 1).re * (M u I).im - (M u 1).im * (M u I).re > 0` is nullhomotopic to `1`
in `isomorphismLocus ℂ ℂ`. -/
theorem fs_nullhomotopic_pos_col1_det
    {M : unitCircle → ℂ →L[ℝ] ℂ} (hM_cont : Continuous M)
    (h11 : ∀ u, 0 < (M u 1).re)
    (hdet : ∀ u, 0 < (M u 1).re * (M u Complex.I).im - (M u 1).im * (M u Complex.I).re) :
    NullhomotopicIn (isomorphismLocus ℂ ℂ) M := by
  let a : unitCircle → ℝ := fun u => (M u 1).re
  let b : unitCircle → ℝ := fun u => (M u Complex.I).re
  let c : unitCircle → ℝ := fun u => (M u 1).im
  let d : unitCircle → ℝ := fun u => (M u Complex.I).im
  have ha : Continuous a := Complex.continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp hM_cont)
  have hb : Continuous b := Complex.continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hM_cont)
  have hc : Continuous c := Complex.continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp hM_cont)
  have hd : Continuous d := Complex.continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hM_cont)
  have hM_eq : ∀ u, M u = fsMat2CLM (a u) (b u) (c u) (d u) := fun u => by
    apply ContinuousLinearMap.ext; intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [fsMat2CLM_apply, a, b, c, d, Complex.real_smul] <;> ring
  let M_mid : unitCircle → ℂ →L[ℝ] ℂ := fun u => fsMat2CLM (a u) 0 (c u) 1
  have hH1 : HomotopicOn M M_mid univ (isomorphismLocus ℂ ℂ) := by
    let H₁ : ℝ × unitCircle → ℂ →L[ℝ] ℂ := fun p =>
      fsMat2CLM (a p.2) ((1 - p.1) * b p.2) (c p.2) ((1 - p.1) * d p.2 + p.1)
    refine ⟨H₁, (fs_continuous_mat2CLM (ha.comp continuous_snd)
        ((continuous_const.sub continuous_fst).mul (hb.comp continuous_snd))
        (hc.comp continuous_snd)
        (((continuous_const.sub continuous_fst).mul (hd.comp continuous_snd)).add continuous_fst)).continuousOn,
      ?_, fun u _ => by dsimp only [H₁]; rw [hM_eq u]; simp,
      fun u _ => by dsimp only [H₁, M_mid]; simp, fun _ _ _ _ h => h.elim⟩
    rintro ⟨t, u⟩ ⟨ht, _⟩
    refine fsMat2CLM_isInvertible ?_
    have hval : a u * ((1 - t) * d u + t) - (1 - t) * b u * c u =
        (1 - t) * (a u * d u - b u * c u) + t * a u := by ring
    rw [hval]
    have hpos1 : 0 < a u := h11 u
    have hpos2 : 0 < a u * d u - b u * c u := by
      simpa only [a, b, c, d, mul_comm (b u) (c u)] using hdet u
    by_cases h0 : t = 0
    · subst h0; linarith
    · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      exact (show 0 < (1 - t) * (a u * d u - b u * c u) + t * a u by nlinarith [ht.2]).ne'
  have hH2 : HomotopicOn M_mid (fun _ => 1) univ (isomorphismLocus ℂ ℂ) := by
    let H₂ : ℝ × unitCircle → ℂ →L[ℝ] ℂ := fun p =>
      fsMat2CLM ((1 - p.1) * a p.2 + p.1) 0 ((1 - p.1) * c p.2) 1
    refine ⟨H₂, (fs_continuous_mat2CLM
        (((continuous_const.sub continuous_fst).mul (ha.comp continuous_snd)).add continuous_fst)
        continuous_const ((continuous_const.sub continuous_fst).mul (hc.comp continuous_snd))
        continuous_const).continuousOn,
      ?_, fun u _ => by dsimp only [H₂, M_mid]; simp,
      fun u _ => by dsimp only [H₂]; apply ContinuousLinearMap.ext; intro z; apply Complex.ext <;> simp [fsMat2CLM_apply], fun _ _ _ _ h => h.elim⟩
    rintro ⟨t, u⟩ ⟨ht, _⟩
    refine fsMat2CLM_isInvertible ?_
    have hpos1 : 0 < a u := h11 u
    by_cases h0 : t = 0
    · subst h0; linarith
    · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      exact (show 0 < ((1 - t) * a u + t) * 1 - 0 * ((1 - t) * c u) by nlinarith [ht.2]).ne'
  exact ⟨1, iso_one ℂ, hH1.trans hH2⟩

/-- Exact rounded-neck angular `u`-derivative of `fsKinkSymChart σ ∘ fsResCyl t` at `(1, s)`:
lies strictly in `fsKinkNormalPlane` with strictly positive `Re z₁`! -/
theorem fsKinkSymChart_resCyl_u_deriv (σ : Bool) {t s : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 64)
    (hs : |s| ≤ 2 * t) :
    let α := (fsSmoothAbs t s + s) / 2
    let β := (fsSmoothAbs t s - s) / 2
    let sg : ℝ := if σ then 1 else -1
    let a_pos := 4 * Real.pi * α / (1 + α) ^ 2
    let a_neg := 4 * Real.pi * β / (1 + β) ^ 2
    let b_pos := (1 - α) / (1 + α)
    let b_neg := (β - 1) / (β + 1)
    HasDerivAt (fun φ : ℝ => fsKinkSymChart σ (fsResCyl t (circleParam φ, s)))
      (toComplex (a_pos + a_neg) 0,
        toComplex 0 (sg * (a_pos * b_pos / (b_pos ^ 2 + 1) + a_neg * b_neg / (b_neg ^ 2 + 1)))) 0 ∧
    0 < a_pos + a_neg := by
  intro α β sg a_pos a_neg b_pos b_neg
  have hρ_ge : |s| ≤ fsSmoothAbs t s := fsSmoothAbs_ge_abs ht0
  have hρ_pos : 0 < fsSmoothAbs t s := fsSmoothAbs_pos ht0
  have hρ_le : fsSmoothAbs t s ≤ 3 * t := by linarith [fsSmoothAbs_upperBound ht0 (s := s)]
  rcases abs_le.mp hρ_ge with ⟨hs1, hs2⟩
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hα_lt : α < 1 / 4 := by dsimp only [α]; rcases abs_le.mp hs with ⟨_, h2⟩; linarith
  have hβ_lt : β < 1 / 4 := by dsimp only [β]; rcases abs_le.mp hs with ⟨h1, _⟩; linarith
  have hα_d : 0 < 1 + α := by linarith
  have hβ_d : 0 < 1 + β := by linarith
  have hsum_pos : 0 < a_pos + a_neg := by
    have h1 : 0 ≤ a_pos := div_nonneg (by positivity) (by positivity)
    have h2 : 0 ≤ a_neg := div_nonneg (by positivity) (by positivity)
    rcases hα0.eq_or_lt with hαe | hαp
    · have hβp : 0 < β := by dsimp only [α, β] at hαe ⊢; linarith
      have : 0 < a_neg := div_pos (by positivity) (by positivity)
      linarith
    · have : 0 < a_pos := div_pos (by positivity) (by positivity)
      linarith
  have hcp_d : HasDerivAt (fun φ : ℝ => (circleParam φ).val) (toComplex 0 (2 * Real.pi)) 0 := by
    have h1 : HasDerivAt (fun φ : ℝ => Real.cos (2 * Real.pi * φ)) 0 0 :=
      ((Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0
        ((hasDerivAt_id 0).const_mul (2 * Real.pi))).congr_deriv (by simp)
    have h2 : HasDerivAt (fun φ : ℝ => Real.sin (2 * Real.pi * φ)) (2 * Real.pi) 0 :=
      ((Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0
        ((hasDerivAt_id 0).const_mul (2 * Real.pi))).congr_deriv (by simp)
    refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk h2)).congr_of_eventuallyEq
      (Eventually.of_forall fun φ => ?_)
    dsimp only [Function.comp_apply]
    rw [circleParam_val]
    apply Complex.ext
    · simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_re (2 * Real.pi * φ)
    · simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_im (2 * Real.pi * φ)
  have htc2pi : toComplex 0 (2 * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hcp_conj_d : HasDerivAt (fun φ : ℝ => starRingEnd ℂ (circleParam φ).val)
      (toComplex 0 (-(2 * Real.pi))) 0 := by
    have := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hcp_d
    refine this.congr_deriv ?_
    apply Complex.ext <;> simp
  have htc2pi_neg : toComplex 0 (-(2 * Real.pi)) = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  have hmob_pos : HasDerivAt (fun φ : ℝ => 3 * fsMobiusPos (α • (circleParam φ).val))
      (a_pos : ℂ) 0 := by
    have hw : HasDerivAt (fun φ : ℝ => (α : ℂ) * (circleParam φ).val)
        ((α : ℂ) * toComplex 0 (2 * Real.pi)) 0 := hcp_d.const_mul (α : ℂ)
    have h1 : HasDerivAt (fun φ : ℝ => Complex.I * (1 - (α : ℂ) * (circleParam φ).val))
        (Complex.I * -((α : ℂ) * toComplex 0 (2 * Real.pi))) 0 :=
      (hw.const_sub 1).const_mul Complex.I
    have h2 : HasDerivAt (fun φ : ℝ => 1 + (α : ℂ) * (circleParam φ).val)
        ((α : ℂ) * toComplex 0 (2 * Real.pi)) 0 := hw.const_add 1
    have hne : (1 : ℂ) + (α : ℂ) * (circleParam 0).val ≠ 0 := by
      rw [circleParam_zero]; change (1 : ℂ) + (α : ℂ) * 1 ≠ 0
      intro h; have := congrArg Complex.re h; simp at this; linarith
    refine ((h1.div h2 hne).congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv ?_
    · dsimp only [Pi.div_apply]; rw [three_mul_fsMobiusPos, Complex.real_smul]
    · rw [circleParam_zero, htc2pi, show (1 : unitCircle).val = (1 : ℂ) from rfl]
      dsimp only [a_pos]; push_cast
      have hnum : Complex.I * -((α : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (1 + (α : ℂ) * 1) -
          Complex.I * (1 - (α : ℂ) * 1) * ((α : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          4 * (Real.pi : ℂ) * (α : ℂ) := by
        linear_combination -(4 : ℂ) * (Real.pi : ℂ) * (α : ℂ) * Complex.I_sq
      have hden : ((1 : ℂ) + (α : ℂ) * 1) ^ 2 = (1 + (α : ℂ)) ^ 2 := by ring
      rw [hnum, hden]
  have hmob_neg : HasDerivAt (fun φ : ℝ => 3 * fsMobiusNeg (β • (circleParam φ).val))
      (a_neg : ℂ) 0 := by
    have hw : HasDerivAt (fun φ : ℝ => (β : ℂ) * starRingEnd ℂ (circleParam φ).val)
        ((β : ℂ) * toComplex 0 (-(2 * Real.pi))) 0 := hcp_conj_d.const_mul (β : ℂ)
    have h1 : HasDerivAt (fun φ : ℝ => Complex.I * ((β : ℂ) * starRingEnd ℂ (circleParam φ).val - 1))
        (Complex.I * ((β : ℂ) * toComplex 0 (-(2 * Real.pi)))) 0 :=
      (hw.sub_const 1).const_mul Complex.I
    have h2 : HasDerivAt (fun φ : ℝ => (β : ℂ) * starRingEnd ℂ (circleParam φ).val + 1)
        ((β : ℂ) * toComplex 0 (-(2 * Real.pi))) 0 := hw.add_const 1
    have hne : (β : ℂ) * starRingEnd ℂ (circleParam 0).val + 1 ≠ 0 := by
      rw [circleParam_zero]
      intro h; have := congrArg Complex.re h; simp at this; linarith
    refine ((h1.div h2 hne).congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv ?_
    · dsimp only [Pi.div_apply]; rw [three_mul_fsMobiusNeg, Complex.real_smul, map_mul, Complex.conj_ofReal]
    · rw [circleParam_zero, htc2pi_neg, show (1 : unitCircle).val = (1 : ℂ) from rfl, map_one]
      dsimp only [a_neg]; push_cast
      have hnum : Complex.I * ((β : ℂ) * -(2 * (Real.pi : ℂ) * Complex.I)) * ((β : ℂ) * 1 + 1) -
          Complex.I * ((β : ℂ) * 1 - 1) * ((β : ℂ) * -(2 * (Real.pi : ℂ) * Complex.I)) =
          4 * (Real.pi : ℂ) * (β : ℂ) := by
        linear_combination -(4 : ℂ) * (Real.pi : ℂ) * (β : ℂ) * Complex.I_sq
      have hden : ((β : ℂ) * 1 + 1) ^ 2 = (1 + (β : ℂ)) ^ 2 := by ring
      rw [hnum, hden]
  -- Chain rule with `fderiv ℝ (kinkCoreRaw σ)` applied to real tangent vectors `(a_pos : ℂ), (a_neg : ℂ)`:
  have hbp_val : 3 * fsMobiusPos (α • (circleParam 0).val) = toComplex 0 b_pos := by
    rw [three_mul_fsMobiusPos, circleParam_zero]
    have h1a : (1 : ℂ) + α • (1 : unitCircle).val = ((1 + α : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have h1n : (1 : ℂ) - α • (1 : unitCircle).val = ((1 - α : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have htc : ∀ x : ℝ, toComplex 0 x = Complex.I * (x : ℂ) := fun x => by
      apply Complex.ext <;> simp
    rw [h1a, h1n]; dsimp only [b_pos]
    rw [htc, Complex.ofReal_div, mul_div_assoc]
  have hbn_val : 3 * fsMobiusNeg (β • (circleParam 0).val) = toComplex 0 b_neg := by
    rw [three_mul_fsMobiusNeg, circleParam_zero]
    have h1b : starRingEnd ℂ (β • (1 : unitCircle).val) + 1 = ((β + 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have h1n : starRingEnd ℂ (β • (1 : unitCircle).val) - 1 = ((β - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have htc : ∀ x : ℝ, toComplex 0 x = Complex.I * (x : ℂ) := fun x => by
      apply Complex.ext <;> simp
    rw [h1b, h1n]; dsimp only [b_neg]
    rw [htc, Complex.ofReal_div, mul_div_assoc]
  have hbp_sq : b_pos ^ 2 < 4 := by
    dsimp only [b_pos]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
  have hbn_sq : b_neg ^ 2 < 4 := by
    dsimp only [b_neg]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
  have hreal_chain : ∀ {u : ℝ → ℂ} {c b : ℝ}, b ^ 2 < 4 → u 0 = toComplex 0 b →
      HasDerivAt u (c : ℂ) 0 →
      HasDerivAt (fun φ => OAIBridge.kinkCoreRaw σ (u φ))
        (c • ((1 : ℂ), toComplex 0 (sg * b / (b ^ 2 + 1)))) 0 := by
    intro u c b hbsq hu0 hud
    have hcd : ContDiffAt ℝ ∞ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) :=
      contDiffAt_kinkCoreRaw_unit σ (by simpa using hbsq)
    have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
    have hc_comp := (hu0 ▸ hfd).comp_hasDerivAt 0 hud
    refine hc_comp.congr_deriv ?_
    have h1_dir : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1 =
        ((1 : ℂ), toComplex 0 (sg * b / (b ^ 2 + 1))) := by
      have ha_d := fs_kinkCoreRaw_a_deriv_on_teardrop σ hbsq
      have hlin : HasDerivAt (fun a : ℝ => toComplex a b) 1 0 := by
        have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 b))
        have h1 : Complex.equivRealProdCLM.symm (1, 0) = (1 : ℂ) := by apply Complex.ext <;> simp
        exact h.congr_deriv h1
      have hcomp := hfd.comp_hasDerivAt 0 hlin
      exact (show HasDerivAt (fun a : ℝ => OAIBridge.kinkCoreRaw σ (toComplex a b))
        (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1) 0 from hcomp).unique ha_d
    have hce : (c : ℂ) = c • (1 : ℂ) := by simp [Complex.real_smul]
    rw [hu0, hce, map_smul, h1_dir]
  have hd_pos := hreal_chain hbp_sq hbp_val hmob_pos
  have hd_neg := hreal_chain hbn_sq hbn_val hmob_neg
  refine ⟨?_, hsum_pos⟩
  have heq : (fun φ : ℝ => fsKinkSymChart σ (fsResCyl t (circleParam φ, s))) =
      fun φ =>
        ((OAIBridge.kinkCoreRaw σ (3 * fsMobiusPos (α • (circleParam φ).val))).1 +
         (OAIBridge.kinkCoreRaw σ (3 * fsMobiusNeg (β • (circleParam φ).val))).1,
         (OAIBridge.kinkCoreRaw σ (3 * fsMobiusPos (α • (circleParam φ).val))).2 +
         (OAIBridge.kinkCoreRaw σ (3 * fsMobiusNeg (β • (circleParam φ).val))).2 - (1 / 2 : ℂ)) := by
    funext φ; unfold fsKinkSymChart fsKinkBranchPos fsKinkBranchNeg fsResCyl
    have h1 : (fsSmoothAbs t s • (circleParam φ).val + s • (circleParam φ).val) / 2 =
        α • (circleParam φ).val := by
      dsimp only [α]; simp [Complex.real_smul]; ring
    have h2 : (fsSmoothAbs t s • (circleParam φ).val - s • (circleParam φ).val) / 2 =
        β • (circleParam φ).val := by
      dsimp only [β]; simp [Complex.real_smul]; ring
    rw [h1, h2]
  rw [heq]
  have hf1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd_pos
  have hf2 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd_neg
  have hs1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd_pos
  have hs2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd_neg
  refine ((hf1.add hf2).prodMk ((hs1.add hs2).sub_const (1 / 2 : ℂ))).congr_deriv ?_
  apply Prod.ext
  · apply Complex.ext <;> simp [Complex.real_smul]
  · apply Complex.ext
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]; ring

end FramingAndLoop

#print axioms contDiff_fsSmoothAbs
#print axioms fsSmoothAbs_agreesOutside
#print axioms fsSmoothAbs_gt_abs
#print axioms fsThickRes_thickening
#print axioms fsResCyl_embeddingOn
#print axioms fsKinkTeardropInt_starShaped
#print axioms fsNeck_starShaped_pos
#print axioms fsRoundedTeardrop_ray_disjoint_all
#print axioms fsStarCurve_radialDirection_diffeo
#print axioms fsStarDisk_exists
#print axioms fs_nullhomotopic_pos_col1_det
#print axioms fsKinkSymChart_resCyl_u_deriv

end Poincare4DModern.Core
