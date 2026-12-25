import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07A_CliffordAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04C_IteratedTubing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney Module 07B: Guiding-Arc Pipe Tubing Engine (`PreparedFramedPipeReplacement`)

Upgrades the local guiding-arc straightening and framing-alignment pipeline of
`BKKPR15_16GlobalProp16Unconditional4D.lean` to emit **literal** `SmoothPipeTubingData` and
**literal** `PreparedFramedPipeReplacement` witnesses (via Module `04C`'s
`swarmW04C_exists_preparedFramedPipeReplacement`) while preserving:
- `C^∞` immersion regularity (`bij_fderiv`) on every point of `StandardHandle`,
- exact framing & collar agreement outside `Metric.ball y_D ρ_cap` (discharging
  `capB_matches_model_collar` automatically when `ρ_cap ≤ 1 / 2`),
- full 4D normal-framing avoidance of ANY closed obstacle `F_obs` (including non-compact
  `stage3WhitneyObstacle P S.F'`) via radial normal thinning + `swarmW04CMultiTube_disjoint`!

## Contents
1. **Section 1 (Box-to-`Euc4` `C^∞` Diffeomorphism & `SmoothChart4D`)**:
   Explicit 1D (`swarmW07Blow1D`) and 2D radial (`swarmW07Blow2D`) `expNegInvGlue` blowups turning
   any open tube box `(-a, 1 + a) × (-b, b) × ball 0 (3/2)` into all of `Euc4` while acting as the
   identity on `[-a/2, 1 + a/2] × [-b/2, b/2] × closedBall 0 (5/4)` and preserving `PlaneA`.
   Produces a `SmoothChart4D M K` (`pipeChart`) with `e.target = Set.univ`, `scale = 1`, `radius = 3`.
2. **Section 2 (Wide Normal Squash, Radial Thinning, Orientation Absorption & All-`w` Gluing)**:
   - `swarmW07SqWide`: `C^∞` radial squash equal to `id` on `‖w‖ ^ 2 ≤ 3 / 2` (open neighborhood of
     `ClosedD2`) with `‖sq w‖ ^ 2 ≤ 13 / 8 < 2` everywhere.
   - `swarmW07_thin_disc_radial` & `swarmW07_thin_sphere`: radial normal thinning preserving `core`,
     `bij_fderiv`, and outer collar outside `6 * ρ_D`.
   - `swarmW07_disc_match_all_w` & `swarmW07_sphere_absorb_and_match_all_w`: promote bounded-`w`
     matching (and arbitrary `flip_b, ε_g`) to unbounded `∀ w : Euc 2` `SmoothPipeTubingData`
     matching while preserving `framing`, `core`, `bij_fderiv`, and `Set.range g.core` verbatim.
3. **Section 3 (Regularity Preservation for `swarmW04CMultiTube` / `PreparedFramedPipeReplacement`)**:
   Proves `fderiv ℝ swarmW04CSq w = id` on `‖w‖ ≤ 1` (including `‖w‖ = 1`!) and deduces full
   `bij_fderiv` preservation for `swarmW04C_exists_preparedFramedPipeReplacement`.
4. **Section 4 (Turnkey Guiding-Arc `PreparedFramedPipeReplacement` Theorem)**:
   `swarmW07_exists_preparedFramedPipeReplacement_along_arc` — powers BOTH meridian dual tubing
   (`meridian_dual_tube`) AND final contraction tubing (`final_tubing`) in Module `07C`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Explicit `C^∞` Box-to-`Euc4` Diffeomorphism & `SmoothChart4D` -/

section BoxToUnivChart

private lemma swarmW07_hasDerivAt_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have hev : expNegInvGlue =ᶠ[𝓝 x] fun t => Real.exp (-t⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    change 0 < t at ht
    unfold expNegInvGlue
    simp only [not_le.mpr ht, ↓reduceIte]
  have hinv : HasDerivAt (fun t : ℝ => -t⁻¹) (x⁻¹ ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (- -(x ^ 2)⁻¹) x := (hasDerivAt_inv hx.ne').neg
    rwa [neg_neg, ← inv_pow] at h1
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x :=
    hinv.exp
  exact hexp.congr_of_eventuallyEq hev

private lemma swarmW07_deriv_expNegInvGlue_nonneg (x : ℝ) : 0 ≤ deriv expNegInvGlue x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : expNegInvGlue =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      exact expNegInvGlue.zero_of_nonpos ht.le
    rw [hev.deriv_eq, deriv_const]
  · have hmin : IsLocalMin expNegInvGlue 0 := Filter.Eventually.of_forall fun t => by
      rw [expNegInvGlue.zero_of_nonpos le_rfl]
      exact expNegInvGlue.nonneg t
    rw [hmin.deriv_eq_zero]
  · rw [(swarmW07_hasDerivAt_expNegInvGlue_pos hgt).deriv]
    positivity

/-- 1D odd `C^∞` diffeomorphism `(-L, L) → ℝ` that equals `id` on `[-c, c]` (`0 < c < L`). -/
def swarmW07Blow1D (c L t : ℝ) : ℝ :=
  t + (expNegInvGlue (t - c) - expNegInvGlue (-t - c)) / (L ^ 2 - t ^ 2)

private lemma swarmW07Blow1D_neg (c L t : ℝ) :
    swarmW07Blow1D c L (-t) = -swarmW07Blow1D c L t := by
  unfold swarmW07Blow1D
  rw [neg_neg]
  ring

private lemma swarmW07Blow1D_eq_self {c L t : ℝ} (ht : |t| ≤ c) :
    swarmW07Blow1D c L t = t := by
  have ⟨h1, h2⟩ := abs_le.mp ht
  unfold swarmW07Blow1D
  rw [expNegInvGlue.zero_of_nonpos (by linarith), expNegInvGlue.zero_of_nonpos (by linarith)]
  simp

private lemma swarmW07Blow1D_contDiffOn {c L : ℝ} :
    ContDiffOn ℝ ∞ (swarmW07Blow1D c L) (Set.Ioo (-L) L) := by
  unfold swarmW07Blow1D
  have hnum : ContDiff ℝ ∞ (fun t : ℝ => expNegInvGlue (t - c) - expNegInvGlue (-t - c)) :=
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const))
  have hden : ContDiff ℝ ∞ (fun t : ℝ => L ^ 2 - t ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  have hne : ∀ t ∈ Set.Ioo (-L) L, L ^ 2 - t ^ 2 ≠ 0 := fun t ht => by
    have : t ^ 2 < L ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  exact contDiffOn_id.add (hnum.contDiffOn.div hden.contDiffOn hne)

private lemma swarmW07Blow1D_deriv_ge_one {c L : ℝ} (hc : 0 < c) (hcL : c < L)
    {t : ℝ} (ht : t ∈ Set.Ioo (-L) L) :
    1 ≤ deriv (swarmW07Blow1D c L) t := by
  have hden_pos : 0 < L ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hd_pos : ∀ s : ℝ, 0 ≤ s → s < L → 1 ≤ deriv (swarmW07Blow1D c L) s := fun s hs0 hsL => by
    have hneg_lt : -s - c < 0 := by linarith
    have hev : swarmW07Blow1D c L =ᶠ[𝓝 s]
        fun u => u + expNegInvGlue (u - c) / (L ^ 2 - u ^ 2) := by
      filter_upwards [(isOpen_Iio.preimage (continuous_id.neg.sub continuous_const)).mem_nhds hneg_lt] with u hu
      change -u - c < 0 at hu
      unfold swarmW07Blow1D
      rw [expNegInvGlue.zero_of_nonpos hu.le, sub_zero]
    rw [hev.deriv_eq]
    have hnum_hd : HasDerivAt (fun u : ℝ => expNegInvGlue (u - c)) (deriv expNegInvGlue (s - c)) s := by
      have hsub : HasDerivAt (fun u : ℝ => u - c) 1 s := (hasDerivAt_id s).sub_const c
      have h1 := ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero (s - c)).hasDerivAt.comp s hsub
      exact h1.congr_deriv (mul_one _)
    have hden_hd : HasDerivAt (fun u : ℝ => L ^ 2 - u ^ 2) (-(2 * s)) s := by
      have h1 : HasDerivAt (fun u : ℝ => L ^ 2 - u ^ 2) (0 - ((2 : ℕ) : ℝ) * s ^ (2 - 1)) s :=
        (hasDerivAt_const s (L ^ 2)).sub (hasDerivAt_pow 2 s)
      convert h1 using 1; ring
    have hden_s_pos : 0 < L ^ 2 - s ^ 2 := by nlinarith [hs0, hsL, hc, hcL]
    have hq_hd : HasDerivAt (fun u : ℝ => expNegInvGlue (u - c) / (L ^ 2 - u ^ 2))
        ((deriv expNegInvGlue (s - c) * (L ^ 2 - s ^ 2) - expNegInvGlue (s - c) * -(2 * s)) / (L ^ 2 - s ^ 2) ^ 2) s :=
      hnum_hd.div hden_hd hden_s_pos.ne'
    have htot : HasDerivAt (fun u : ℝ => u + expNegInvGlue (u - c) / (L ^ 2 - u ^ 2))
        (1 + (deriv expNegInvGlue (s - c) * (L ^ 2 - s ^ 2) - expNegInvGlue (s - c) * -(2 * s)) / (L ^ 2 - s ^ 2) ^ 2) s :=
      (hasDerivAt_id s).add hq_hd
    rw [htot.deriv]
    have h1 : 0 ≤ deriv expNegInvGlue (s - c) := swarmW07_deriv_expNegInvGlue_nonneg (s - c)
    have h2 : 0 ≤ expNegInvGlue (s - c) := expNegInvGlue.nonneg (s - c)
    have hnum_nn : 0 ≤ deriv expNegInvGlue (s - c) * (L ^ 2 - s ^ 2) - expNegInvGlue (s - c) * -(2 * s) := by
      nlinarith
    have hfrac_nn : 0 ≤ (deriv expNegInvGlue (s - c) * (L ^ 2 - s ^ 2) - expNegInvGlue (s - c) * -(2 * s)) /
        (L ^ 2 - s ^ 2) ^ 2 := div_nonneg hnum_nn (sq_nonneg _)
    linarith
  by_cases ht0 : 0 ≤ t
  · exact hd_pos t ht0 ht.2
  · push Not at ht0
    have hcomp : swarmW07Blow1D c L = fun u => -swarmW07Blow1D c L (-u) := by
      funext u; rw [swarmW07Blow1D_neg, neg_neg]
    have hdiff : DifferentiableAt ℝ (swarmW07Blow1D c L) (-t) :=
      (swarmW07Blow1D_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [ht.2], by linarith [ht.1]⟩)).differentiableAt (by simp)
    have hhd : HasDerivAt (fun u => -swarmW07Blow1D c L (-u)) (deriv (swarmW07Blow1D c L) (-t)) t := by
      have h1 : HasDerivAt (fun u => -swarmW07Blow1D c L (-u)) (-(deriv (swarmW07Blow1D c L) (-t) * (-1))) t :=
        (hdiff.hasDerivAt.comp t (hasDerivAt_id t).neg).neg
      convert h1 using 1; ring
    rw [hcomp, hhd.deriv]
    exact hd_pos (-t) (by linarith) (by linarith [ht.1])

private lemma swarmW07Blow1D_strictMonoOn {c L : ℝ} (hc : 0 < c) (hcL : c < L) :
    StrictMonoOn (swarmW07Blow1D c L) (Set.Ioo (-L) L) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-L) L) swarmW07Blow1D_contDiffOn.continuousOn fun t ht => ?_
  rw [interior_Ioo] at ht
  linarith [swarmW07Blow1D_deriv_ge_one hc hcL ht]

private lemma swarmW07Blow1D_surj {c L : ℝ} (hc : 0 < c) (hcL : c < L) :
    swarmW07Blow1D c L '' Set.Ioo (-L) L = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun y => ?_
  -- Find `b ∈ (c, L)` with `swarmW07Blow1D c L b > |y|`!
  set M₀ : ℝ := max (|y| + 1) (L + 1)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set m : ℝ := (c + L) / 2
  have hcm : c < m := by dsimp only [m]; linarith
  have hmL : m < L := by dsimp only [m]; linarith
  have hL_pos : 0 < L := by linarith
  have hglue_pos : 0 < expNegInvGlue (m - c) := expNegInvGlue.pos_of_pos (by linarith)
  set ε : ℝ := min ((L - m) / 2) (expNegInvGlue (m - c) / (4 * L * M₀))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  set b : ℝ := L - ε
  have hb_gt_m : m < b := by
    have : ε ≤ (L - m) / 2 := min_le_left _ _
    dsimp only [b]; linarith
  have hb_lt_L : b < L := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hglue_mono : expNegInvGlue (m - c) ≤ expNegInvGlue (b - c) := by
    have h1 : 0 < m - c := by linarith
    have h2 : 0 < b - c := by linarith
    have hle : m - c ≤ b - c := by linarith
    unfold expNegInvGlue
    simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    exact inv_anti₀ h1 hle
  have hden_small : L ^ 2 - b ^ 2 < 2 * L * ε := by
    have hfac : L ^ 2 - b ^ 2 = (L - b) * (L + b) := by ring
    have hlb : L - b = ε := by dsimp only [b]; ring
    rw [hfac, hlb]
    nlinarith
  have hden_pos : 0 < L ^ 2 - b ^ 2 := by nlinarith
  have hfb_gt : M₀ < swarmW07Blow1D c L b := by
    have hneg0 : expNegInvGlue (-b - c) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    unfold swarmW07Blow1D
    rw [hneg0, sub_zero]
    have hε_le : ε ≤ expNegInvGlue (m - c) / (4 * L * M₀) := min_le_right _ _
    have hmul : 4 * L * M₀ * ε ≤ expNegInvGlue (m - c) := by
      have hpos : 0 < 4 * L * M₀ := by positivity
      nlinarith [(le_div_iff₀ hpos).mp hε_le]
    have hdiv_gt : 2 * M₀ < expNegInvGlue (b - c) / (L ^ 2 - b ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    linarith
  have hy_lt : y < swarmW07Blow1D c L b := lt_of_le_of_lt ((le_abs_self y).trans (by
    have : |y| + 1 ≤ M₀ := le_max_left _ _; linarith)) hfb_gt
  have hy_gt : swarmW07Blow1D c L (-b) < y := by
    rw [swarmW07Blow1D_neg]
    have h1 : -M₀ < -|y| := by
      have : |y| + 1 ≤ M₀ := le_max_left _ _; linarith
    have h2 : -|y| ≤ y := neg_abs_le y
    linarith
  have hsub : Set.Icc (-b) b ⊆ Set.Ioo (-L) L := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont : ContinuousOn (swarmW07Blow1D c L) (Set.Icc (-b) b) :=
    swarmW07Blow1D_contDiffOn.continuousOn.mono hsub
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith : -b ≤ b) hcont ⟨hy_gt.le, hy_lt.le⟩
  exact ⟨t, hsub ht_mem, ht_eq⟩

/-- 2D radial `C^∞` blowup scalar `g(s) = 1 + expNegInvGlue (s - c²) / (R² - s)` on `s < R²`. -/
def swarmW07Blow2DScalar (c R s : ℝ) : ℝ :=
  1 + expNegInvGlue (s - c ^ 2) / (R ^ 2 - s)

/-- 2D radial `C^∞` diffeomorphism `ball 0 R → Euc 2` equal to `id` on `closedBall 0 c` (`0 < c < R`). -/
def swarmW07Blow2D (c R : ℝ) (v : Euc 2) : Euc 2 :=
  swarmW07Blow2DScalar c R (‖v‖ ^ 2) • v

private lemma swarmW07Blow2DScalar_ge_one {c R s : ℝ} (hs : s < R ^ 2) :
    1 ≤ swarmW07Blow2DScalar c R s := by
  unfold swarmW07Blow2DScalar
  have h1 : 0 ≤ expNegInvGlue (s - c ^ 2) := expNegInvGlue.nonneg (s - c ^ 2)
  have h2 : 0 < R ^ 2 - s := by linarith
  linarith [div_nonneg h1 h2.le]

private lemma swarmW07Blow2D_eq_self {c R : ℝ} {v : Euc 2} (hv : ‖v‖ ≤ c) :
    swarmW07Blow2D c R v = v := by
  unfold swarmW07Blow2D swarmW07Blow2DScalar
  have hsq : ‖v‖ ^ 2 ≤ c ^ 2 := by nlinarith [norm_nonneg v]
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_div, add_zero, one_smul]

private lemma swarmW07Blow2D_eq_zero_iff {c R : ℝ} {v : Euc 2} (hv : v ∈ Metric.ball (0 : Euc 2) R) :
    swarmW07Blow2D c R v = 0 ↔ v = 0 := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg v) (mem_ball_zero_iff.mp hv)
  have hsq : ‖v‖ ^ 2 < R ^ 2 := by nlinarith [mem_ball_zero_iff.mp hv, norm_nonneg v]
  have hge := swarmW07Blow2DScalar_ge_one (c := c) hsq
  unfold swarmW07Blow2D
  rw [smul_eq_zero]
  exact ⟨fun h => h.resolve_left (by linarith), Or.inr⟩

private lemma swarmW07Blow2D_contDiffOn {c R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (swarmW07Blow2D c R) (Metric.ball (0 : Euc 2) R) := by
  unfold swarmW07Blow2D swarmW07Blow2DScalar
  have hnsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
    have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => v 0 ^ 2 + v 1 ^ 2 := by
      funext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hnum : ContDiff ℝ ∞ (fun v : Euc 2 => expNegInvGlue (‖v‖ ^ 2 - c ^ 2)) :=
    expNegInvGlue.contDiff.comp (hnsq.sub contDiff_const)
  have hden : ContDiff ℝ ∞ (fun v : Euc 2 => R ^ 2 - ‖v‖ ^ 2) :=
    contDiff_const.sub hnsq
  have hne : ∀ v ∈ Metric.ball (0 : Euc 2) R, R ^ 2 - ‖v‖ ^ 2 ≠ 0 := fun v hv => by
    have hlt := mem_ball_zero_iff.mp hv
    have : ‖v‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg v]
    linarith
  exact (contDiffOn_const.add (hnum.contDiffOn.div hden.contDiffOn hne)).smul contDiffOn_id

private lemma swarmW07Blow2DScalar_hasDerivAt {c R s : ℝ} (hs : s < R ^ 2) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (swarmW07Blow2DScalar c R) d s := by
  have hden_pos : 0 < R ^ 2 - s := by linarith
  have hnum_hd : HasDerivAt (fun t : ℝ => expNegInvGlue (t - c ^ 2)) (deriv expNegInvGlue (s - c ^ 2)) s := by
    have hsub : HasDerivAt (fun t : ℝ => t - c ^ 2) 1 s := (hasDerivAt_id s).sub_const (c ^ 2)
    have h1 := ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero (s - c ^ 2)).hasDerivAt.comp s hsub
    exact h1.congr_deriv (mul_one _)
  have hden_hd : HasDerivAt (fun t : ℝ => R ^ 2 - t) (-1) s := by
    have h1 : HasDerivAt (fun t : ℝ => R ^ 2 - t) (0 - 1) s :=
      (hasDerivAt_const s (R ^ 2)).sub (hasDerivAt_id s)
    convert h1 using 1; ring
  have hq : HasDerivAt (swarmW07Blow2DScalar c R)
      (0 + (deriv expNegInvGlue (s - c ^ 2) * (R ^ 2 - s) - expNegInvGlue (s - c ^ 2) * (-1)) /
        (R ^ 2 - s) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).add (hnum_hd.div hden_hd hden_pos.ne')
  refine ⟨0 + (deriv expNegInvGlue (s - c ^ 2) * (R ^ 2 - s) - expNegInvGlue (s - c ^ 2) * (-1)) /
      (R ^ 2 - s) ^ 2, ?_, hq⟩
  have h1 := swarmW07_deriv_expNegInvGlue_nonneg (s - c ^ 2)
  have h2 : 0 ≤ expNegInvGlue (s - c ^ 2) := expNegInvGlue.nonneg (s - c ^ 2)
  have hnum_nn : 0 ≤ deriv expNegInvGlue (s - c ^ 2) * (R ^ 2 - s) - expNegInvGlue (s - c ^ 2) * (-1) := by
    nlinarith
  linarith [div_nonneg hnum_nn (sq_nonneg (R ^ 2 - s))]

private lemma swarmW07Blow2D_bijective_fderiv {c R : ℝ} (hR : 0 < R)
    {v : Euc 2} (hv : v ∈ Metric.ball (0 : Euc 2) R) :
    Function.Bijective (fderiv ℝ (swarmW07Blow2D c R) v) := by
  have hsq : ‖v‖ ^ 2 < R ^ 2 := by nlinarith [mem_ball_zero_iff.mp hv, norm_nonneg v]
  obtain ⟨d, hd_nn, hd_hd⟩ := swarmW07Blow2DScalar_hasDerivAt (c := c) hsq
  have hnsq_hfd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • (innerSL ℝ v)) v := by
    have h0 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
        ((2 * v 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v := by
      have h := (hasDerivAt_pow 2 (v 0)).comp_hasFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      rwa [show ((2 : ℕ) : ℝ) * v 0 ^ (2 - 1) = 2 * v 0 by norm_num] at h
    have h1 : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2)
        ((2 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v := by
      have h := (hasDerivAt_pow 2 (v 1)).comp_hasFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      rwa [show ((2 : ℕ) : ℝ) * v 1 ^ (2 - 1) = 2 * v 1 by norm_num] at h
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2 := by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hproj : ∀ (i : Fin 2) (u : Euc 2), EuclideanSpace.proj (𝕜 := ℝ) i u = u i := fun _ _ => rfl
    rw [hEq]
    convert h0.add h1 using 1
    ext u
    simp only [add_apply, smul_apply, hproj,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  have hg_hfd : HasFDerivAt (fun x : Euc 2 => swarmW07Blow2DScalar c R (‖x‖ ^ 2))
      (d • ((2 : ℝ) • innerSL ℝ v)) v := by
    have h : HasFDerivAt (swarmW07Blow2DScalar c R ∘ fun x : Euc 2 => ‖x‖ ^ 2)
        (d • ((2 : ℝ) • innerSL ℝ v)) v := hd_hd.comp_hasFDerivAt v hnsq_hfd
    exact h
  have hF_hfd : HasFDerivAt (swarmW07Blow2D c R)
      (swarmW07Blow2DScalar c R (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
        (d • ((2 : ℝ) • innerSL ℝ v)).smulRight v) v :=
    (hg_hfd.smul (hasFDerivAt_id v)).congr_fderiv (by ext w; simp [add_comm])
  have hinj : Function.Injective (fderiv ℝ (swarmW07Blow2D c R) v) := by
    rw [hF_hfd.fderiv, injective_iff_map_eq_zero]
    intro u hu
    have hinner := congrArg (fun w : Euc 2 => ⟪w, u⟫) hu
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
    have hge1 := swarmW07Blow2DScalar_ge_one (c := c) hsq
    have hsym : ⟪v, u⟫ * ⟪v, u⟫ = ⟪v, u⟫ ^ 2 := (sq _).symm
    have hnn : 0 ≤ d * (2 * ⟪v, u⟫) * ⟪v, u⟫ := by
      have : d * (2 * ⟪v, u⟫) * ⟪v, u⟫ = 2 * d * ⟪v, u⟫ ^ 2 := by ring
      rw [this]; positivity
    have hnorm0 : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swarmW07Blow2D_injOn_surj {c R : ℝ} (hc : 0 < c) (hcR : c < R) :
    Set.InjOn (swarmW07Blow2D c R) (Metric.ball (0 : Euc 2) R) ∧
    swarmW07Blow2D c R '' Metric.ball (0 : Euc 2) R = Set.univ := by
  let ρ : ℝ → ℝ := fun r => swarmW07Blow2DScalar c R (r ^ 2) * r
  have hρ_mono : StrictMonoOn ρ (Set.Ico 0 R) := by
    have hρ_cd : ContDiffOn ℝ ∞ ρ (Set.Ioo (-R) R) := by
      unfold ρ swarmW07Blow2DScalar
      refine (contDiffOn_const.add ((expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)).contDiffOn.div
        (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn fun t ht => ?_)).mul contDiffOn_id
      change R ^ 2 - t ^ 2 ≠ 0
      have : t ^ 2 < R ^ 2 := by nlinarith [ht.1, ht.2]
      linarith
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 R)
      (hρ_cd.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1, hc, hcR], ht.2⟩)) fun r hr => ?_
    rw [interior_Ico] at hr
    have hsq : r ^ 2 < R ^ 2 := by nlinarith [hr.1, hr.2]
    obtain ⟨d, hd_nn, hd_hd⟩ := swarmW07Blow2DScalar_hasDerivAt (c := c) hsq
    have hsq_hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
    have hcomp : ∀ {f g : ℝ → ℝ} {f' g' x : ℝ}, HasDerivAt f f' (g x) → HasDerivAt g g' x →
        HasDerivAt (fun t => f (g t)) (f' * g') x := fun hf hg => hf.comp _ hg
    have hg_hd : HasDerivAt (fun t : ℝ => swarmW07Blow2DScalar c R (t ^ 2)) (d * (2 * r)) r :=
      hcomp (f := swarmW07Blow2DScalar c R) (g := fun t : ℝ => t ^ 2) hd_hd hsq_hd
    have htot : HasDerivAt ρ (d * (2 * r) * r + swarmW07Blow2DScalar c R (r ^ 2) * 1) r :=
      hg_hd.mul (hasDerivAt_id r)
    rw [htot.deriv]
    have hge1 := swarmW07Blow2DScalar_ge_one (c := c) hsq
    nlinarith [hr.1, hd_nn]
  have hnorm_eq : ∀ v ∈ Metric.ball (0 : Euc 2) R, ‖swarmW07Blow2D c R v‖ = ρ ‖v‖ := fun v hv => by
    have hsq : ‖v‖ ^ 2 < R ^ 2 := by nlinarith [mem_ball_zero_iff.mp hv, norm_nonneg v]
    have hge1 := swarmW07Blow2DScalar_ge_one (c := c) hsq
    unfold swarmW07Blow2D ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  constructor
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hρeq : ρ ‖v₁‖ = ρ ‖v₂‖ := by rw [← hnorm_eq v₁ hv₁, ← hnorm_eq v₂ hv₂, hEq]
    have hn_eq : ‖v₁‖ = ‖v₂‖ :=
      hρ_mono.injOn ⟨norm_nonneg v₁, mem_ball_zero_iff.mp hv₁⟩
        ⟨norm_nonneg v₂, mem_ball_zero_iff.mp hv₂⟩ hρeq
    have hsq : ‖v₁‖ ^ 2 < R ^ 2 := by nlinarith [mem_ball_zero_iff.mp hv₁, norm_nonneg v₁]
    have hge1 := swarmW07Blow2DScalar_ge_one (c := c) hsq
    unfold swarmW07Blow2D at hEq
    rw [hn_eq] at hEq
    exact smul_right_injective (Euc 2) (by rw [← hn_eq]; linarith) hEq
  · refine Set.eq_univ_iff_forall.mpr fun w => ?_
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨0, Metric.mem_ball_self (by linarith), by simp [swarmW07Blow2D]⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      -- Find `b ∈ (c, R)` with `ρ b > ‖w‖`!
      set m : ℝ := (c + R) / 2
      have hcm : c < m := by dsimp only [m]; linarith
      have hmR : m < R := by dsimp only [m]; linarith
      have hm_pos : 0 < m := by linarith
      have hR_pos : 0 < R := by linarith
      have hglue_pos : 0 < expNegInvGlue (m ^ 2 - c ^ 2) := expNegInvGlue.pos_of_pos (by nlinarith)
      set ε : ℝ := min ((R - m) / 2) (m * expNegInvGlue (m ^ 2 - c ^ 2) / (4 * R * (‖w‖ + 1)))
      have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
      set b : ℝ := R - ε
      have hb_gt_m : m < b := by
        have : ε ≤ (R - m) / 2 := min_le_left _ _
        dsimp only [b]; linarith
      have hb_lt_R : b < R := by dsimp only [b]; linarith
      have hden_pos : 0 < R ^ 2 - b ^ 2 := by nlinarith
      have hden_small : R ^ 2 - b ^ 2 < 2 * R * ε := by
        have hfac : R ^ 2 - b ^ 2 = (R - b) * (R + b) := by ring
        have hrb : R - b = ε := by dsimp only [b]; ring
        rw [hfac, hrb]; nlinarith
      have hglue_mono : expNegInvGlue (m ^ 2 - c ^ 2) ≤ expNegInvGlue (b ^ 2 - c ^ 2) := by
        have h1 : 0 < m ^ 2 - c ^ 2 := by nlinarith
        have h2 : 0 < b ^ 2 - c ^ 2 := by nlinarith
        have hle : m ^ 2 - c ^ 2 ≤ b ^ 2 - c ^ 2 := by nlinarith
        unfold expNegInvGlue
        simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte]
        exact Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ h1 hle))
      have hρb_gt : ‖w‖ < ρ b := by
        unfold ρ swarmW07Blow2DScalar
        have hε_le : ε ≤ m * expNegInvGlue (m ^ 2 - c ^ 2) / (4 * R * (‖w‖ + 1)) := min_le_right _ _
        have hmul : 4 * R * (‖w‖ + 1) * ε ≤ m * expNegInvGlue (m ^ 2 - c ^ 2) := by
          nlinarith [(le_div_iff₀ (by positivity : 0 < 4 * R * (‖w‖ + 1))).mp hε_le]
        have hdiv : 2 * (‖w‖ + 1) < b * (expNegInvGlue (b ^ 2 - c ^ 2) / (R ^ 2 - b ^ 2)) := by
          rw [mul_div_assoc', lt_div_iff₀ hden_pos]
          nlinarith
        nlinarith
      have hρ0 : ρ 0 = 0 := by simp [ρ]
      have hρ_cont : ContinuousOn ρ (Set.Icc 0 b) := by
        unfold ρ swarmW07Blow2DScalar
        refine (continuousOn_const.add (((expNegInvGlue.contDiff (n := 1)).continuous.comp
          ((continuous_pow 2).sub continuous_const)).continuousOn.div
          (continuous_const.sub (continuous_pow 2)).continuousOn fun t ht => ?_)).mul continuousOn_id
        change R ^ 2 - t ^ 2 ≠ 0
        have : t ^ 2 < R ^ 2 := by nlinarith [ht.1, ht.2]
        linarith
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ b) hρ_cont
        ⟨by linarith [hρ0], hρb_gt.le⟩
      refine ⟨(r / ‖w‖) • w, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_mem.1 hw_pos.le),
          div_mul_cancel₀ _ hw_pos.ne']
        exact lt_of_le_of_lt hr_mem.2 hb_lt_R
      · have hnv : ‖(r / ‖w‖) • w‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_mem.1 hw_pos.le),
            div_mul_cancel₀ _ hw_pos.ne']
        unfold swarmW07Blow2D
        rw [hnv, smul_smul]
        have hsc : swarmW07Blow2DScalar c R (r ^ 2) * (r / ‖w‖) = 1 := by
          rw [← mul_div_assoc, show swarmW07Blow2DScalar c R (r ^ 2) * r = ρ r from rfl, hr_eq,
            div_self hw_pos.ne']
        rw [hsc, one_smul]

/-- Product `C^∞` diffeomorphism `(-a, 1 + a) × (-b, b) × ball 0 (3/2) → Euc4` that equals `id`
on `[-a/2, 1 + a/2] × [-b/2, b/2] × closedBall 0 (5/4)` and preserves `PlaneA`. -/
def swarmW07BoxToUniv (a b : ℝ) (y : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod y
  euc2ProdToEuc4
    (WithLp.toLp 2 ![1 / 2 + swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (p.1 0 - 1 / 2),
        swarmW07Blow1D (b / 2) b (p.1 1)],
      swarmW07Blow2D (5 / 4) (3 / 2) p.2)

/-- **Universal Tube-Box Chart Builder**: Given ANY injective `C^∞` immersion `Φ_pipe` on
`U_pipe = (-a, 1 + a) × (-b, b) × ball 0 (3/2)` avoiding `K`, constructs a `SmoothChart4D M K`
with `e.target = Set.univ`, `scale = 1`, `radius = 3`, `imgBall ⊆ Φ_pipe '' U_pipe`, agreeing
identically with `Φ_pipe` on `[-a/2, 1 + a/2] × [-b/2, b/2] × closedBall 0 (5/4)`, and preserving
`PlaneA` (so `Φ_pipe` preimages of `PlaneA` match `pipeChart` preimages of `PlaneA`!). -/
theorem swarmW07_pipeChart_of_openBox
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Φ_pipe : Euc4 → M)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe
      {y : Euc4 | -a < y 0 ∧ y 0 < 1 + a ∧ |y 1| < b ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2})
    (hΦ_inj : Set.InjOn Φ_pipe
      {y : Euc4 | -a < y 0 ∧ y 0 < 1 + a ∧ |y 1| < b ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2})
    (hΦ_bij : ∀ y, -a < y 0 → y 0 < 1 + a → |y 1| < b → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y))
    (hΦ_avoid : ∀ y, -a < y 0 → y 0 < 1 + a → |y 1| < b → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Φ_pipe y ∉ K) :
    ∃ (pipeChart : SmoothChart4D M K) (hInv : Euc4 → Euc4),
      pipeChart.center = 0 ∧ pipeChart.scale = 1 ∧ pipeChart.radius = 3 ∧
      pipeChart.e.target = Set.univ ∧
      pipeChart.imgBall ⊆ Φ_pipe '' {y : Euc4 | -a < y 0 ∧ y 0 < 1 + a ∧ |y 1| < b ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2} ∧
      (∀ z : Euc4, hInv z ∈ {y : Euc4 | -a < y 0 ∧ y 0 < 1 + a ∧ |y 1| < b ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2} ∧
        pipeChart.scaledEmbed z = Φ_pipe (hInv z) ∧ (hInv z ∈ PlaneA ↔ z ∈ PlaneA)) ∧
      (∀ y : Euc4, -(a / 2) ≤ y 0 → y 0 ≤ 1 + a / 2 → |y 1| ≤ b / 2 → ‖(euc4ToEuc2Prod y).2‖ ≤ 5 / 4 →
        pipeChart.scaledEmbed y = Φ_pipe y) := by
  let U_pipe : Set Euc4 := {y : Euc4 | -a < y 0 ∧ y 0 < 1 + a ∧ |y 1| < b ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hU_open : IsOpen U_pipe :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)))
  let Θ : Euc4 → Euc4 := swarmW07BoxToUniv a b
  have hΘ_cd : ContDiffOn ℝ ∞ Θ U_pipe := by
    have h0 : ContDiffOn ℝ ∞ (fun y : Euc4 => 1 / 2 + swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (y 0 - 1 / 2)) U_pipe :=
      contDiffOn_const.add (swarmW07Blow1D_contDiffOn.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const).contDiffOn
        fun y hy => ⟨by linarith [hy.1], by linarith [hy.2.1]⟩)
    have h1 : ContDiffOn ℝ ∞ (fun y : Euc4 => swarmW07Blow1D (b / 2) b (y 1)) U_pipe :=
      swarmW07Blow1D_contDiffOn.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
        fun y hy => abs_lt.mp hy.2.2.1
    have hfst : ContDiffOn ℝ ∞ (fun y : Euc4 => WithLp.toLp 2 ![
        1 / 2 + swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) ((euc4ToEuc2Prod y).1 0 - 1 / 2),
        swarmW07Blow1D (b / 2) b ((euc4ToEuc2Prod y).1 1)]) U_pipe := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact h0
      · exact h1
    have hsnd : ContDiffOn ℝ ∞ (fun y : Euc4 => swarmW07Blow2D (5 / 4) (3 / 2) (euc4ToEuc2Prod y).2) U_pipe :=
      (swarmW07Blow2D_contDiffOn (by norm_num)).comp (contDiff_snd.comp euc4ProdCLE.contDiff).contDiffOn
        fun y hy => mem_ball_zero_iff.mpr hy.2.2.2
    exact euc4ProdCLE.symm.contDiff.comp_contDiffOn (hfst.prodMk hsnd)
  have hB2 := swarmW07Blow2D_injOn_surj (c := 5 / 4) (R := 3 / 2) (by norm_num) (by norm_num)
  have hΘ_inj : Set.InjOn Θ U_pipe := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hp := congrArg euc4ToEuc2Prod hEq
    dsimp only [Θ, swarmW07BoxToUniv] at hp
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h0eq : swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (y₁ 0 - 1 / 2) =
        swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (y₂ 0 - 1 / 2) := by
      have := congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hp).1
      simpa [euc4ToEuc2Prod] using this
    have hy0 : y₁ 0 = y₂ 0 := by
      have := (swarmW07Blow1D_strictMonoOn (by linarith) (by linarith)).injOn
        ⟨by linarith [hy₁.1], by linarith [hy₁.2.1]⟩ ⟨by linarith [hy₂.1], by linarith [hy₂.2.1]⟩ h0eq
      linarith
    have h1eq : swarmW07Blow1D (b / 2) b (y₁ 1) = swarmW07Blow1D (b / 2) b (y₂ 1) := by
      have := congrArg (fun v : Euc 2 => v 1) (Prod.mk.inj hp).1
      simpa [euc4ToEuc2Prod] using this
    have hy1 : y₁ 1 = y₂ 1 :=
      (swarmW07Blow1D_strictMonoOn (by linarith) (by linarith)).injOn
        (abs_lt.mp hy₁.2.2.1) (abs_lt.mp hy₂.2.2.1) h1eq
    have hy23 : (euc4ToEuc2Prod y₁).2 = (euc4ToEuc2Prod y₂).2 :=
      hB2.1 (mem_ball_zero_iff.mpr hy₁.2.2.2) (mem_ball_zero_iff.mpr hy₂.2.2.2) (Prod.mk.inj hp).2
    ext i; fin_cases i
    · exact hy0
    · exact hy1
    · exact congrArg (fun v : Euc 2 => v 0) hy23
    · exact congrArg (fun v : Euc 2 => v 1) hy23
  have hΘ_surj : Θ '' U_pipe = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z => ?_
    obtain ⟨t₀, ht₀, hft₀⟩ := (Set.eq_univ_iff_forall.mp
      (swarmW07Blow1D_surj (c := 1 / 2 + a / 2) (L := 1 / 2 + a) (by linarith) (by linarith))) (z 0 - 1 / 2)
    obtain ⟨t₁, ht₁, hft₁⟩ := (Set.eq_univ_iff_forall.mp
      (swarmW07Blow1D_surj (c := b / 2) (L := b) (by linarith) (by linarith))) (z 1)
    obtain ⟨v₂, hv₂, hfv₂⟩ := (Set.eq_univ_iff_forall.mp hB2.2) (euc4ToEuc2Prod z).2
    let y : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![t₀ + 1 / 2, t₁], v₂)
    refine ⟨y, ⟨by change -a < t₀ + 1 / 2; linarith [ht₀.1],
      by change t₀ + 1 / 2 < 1 + a; linarith [ht₀.2],
      by change |t₁| < b; exact abs_lt.mpr ht₁,
      by rw [show (euc4ToEuc2Prod y).2 = v₂ by simp [y, euc4ToEuc2Prod_euc2ProdToEuc4]]; exact mem_ball_zero_iff.mp hv₂⟩, ?_⟩
    dsimp only [Θ, swarmW07BoxToUniv, y]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    congr 1; apply Prod.ext
    · ext i; fin_cases i
      · change 1 / 2 + swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (t₀ + 1 / 2 - 1 / 2) = z 0
        rw [add_sub_cancel_right, hft₀]; ring
      · exact hft₁
    · exact hfv₂
  have hΘ_bij : ∀ y ∈ U_pipe, Function.Bijective (fderiv ℝ (chartAt Euc4 (Θ y) ∘ Θ) y) := by
    intro y hy
    change Function.Bijective (fderiv ℝ Θ y)
    have hdiff := (hΘ_cd.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)
    have h0_diff : DifferentiableAt ℝ (swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a)) (y 0 - 1 / 2) :=
      (swarmW07Blow1D_contDiffOn.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith [hy.1], by linarith [hy.2.1]⟩)).differentiableAt (by simp)
    have h1_diff : DifferentiableAt ℝ (swarmW07Blow1D (b / 2) b) (y 1) :=
      (swarmW07Blow1D_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hy.2.2.1))).differentiableAt (by simp)
    have h2_diff : DifferentiableAt ℝ (swarmW07Blow2D (5 / 4) (3 / 2)) (euc4ToEuc2Prod y).2 :=
      ((swarmW07Blow2D_contDiffOn (by norm_num)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy.2.2.2))).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ Θ y) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      -- Coordinate 0:
      have h0_eq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) ∘ Θ) =
          fun x => 1 / 2 + swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (x 0 - 1 / 2) := by
        funext x; rfl
      have h0_hfd : HasFDerivAt (fun x : Euc4 => 1 / 2 + swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a) (x 0 - 1 / 2))
          (deriv (swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a)) (y 0 - 1 / 2) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y := by
        have hlin : HasFDerivAt (fun x : Euc4 => x 0 - 1 / 2) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.sub_const _
        exact (h0_diff.hasDerivAt.comp_hasFDerivAt y hlin).const_add (1 / 2 : ℝ)
      have h0_comp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp y hdiff.hasFDerivAt
      rw [h0_eq] at h0_comp
      have hv0_eq : deriv (swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a)) (y 0 - 1 / 2) * v 0 = 0 := by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h0_hfd.unique h0_comp)
        simpa [hv] using h1
      have hd0_pos : 0 < deriv (swarmW07Blow1D (1 / 2 + a / 2) (1 / 2 + a)) (y 0 - 1 / 2) := by
        linarith [swarmW07Blow1D_deriv_ge_one (c := 1 / 2 + a / 2) (L := 1 / 2 + a) (t := y 0 - 1 / 2)
          (by linarith) (by linarith) ⟨by linarith [hy.1], by linarith [hy.2.1]⟩]
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_eq).resolve_left hd0_pos.ne'
      -- Coordinate 1:
      have h1_eq : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) ∘ Θ) =
          fun x => swarmW07Blow1D (b / 2) b (x 1) := by funext x; rfl
      have h1_hfd : HasFDerivAt (fun x : Euc4 => swarmW07Blow1D (b / 2) b (x 1))
          (deriv (swarmW07Blow1D (b / 2) b) (y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) y := by
        have h := h1_diff.hasDerivAt.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
        exact h
      have h1_comp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp y hdiff.hasFDerivAt
      rw [h1_eq] at h1_comp
      have hv1_eq : deriv (swarmW07Blow1D (b / 2) b) (y 1) * v 1 = 0 := by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1_hfd.unique h1_comp)
        simpa [hv] using h1
      have hd1_pos : 0 < deriv (swarmW07Blow1D (b / 2) b) (y 1) := by
        linarith [swarmW07Blow1D_deriv_ge_one (c := b / 2) (L := b) (by linarith) (by linarith) (abs_lt.mp hy.2.2.1)]
      have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_eq).resolve_left hd1_pos.ne'
      -- Coordinates 2, 3:
      have h2_eq : (euc4SndCLM ∘ Θ) = swarmW07Blow2D (5 / 4) (3 / 2) ∘ euc4SndCLM := by
        funext x; simp [Θ, swarmW07BoxToUniv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2_hfd : HasFDerivAt (swarmW07Blow2D (5 / 4) (3 / 2) ∘ euc4SndCLM)
          ((fderiv ℝ (swarmW07Blow2D (5 / 4) (3 / 2)) (euc4ToEuc2Prod y).2).comp euc4SndCLM) y :=
        h2_diff.hasFDerivAt.comp y euc4SndCLM.hasFDerivAt
      have h2_comp := euc4SndCLM.hasFDerivAt.comp y hdiff.hasFDerivAt
      rw [h2_eq] at h2_comp
      have hv23_eq : fderiv ℝ (swarmW07Blow2D (5 / 4) (3 / 2)) (euc4ToEuc2Prod y).2 (euc4SndCLM v) = 0 := by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h2_hfd.unique h2_comp)
        simpa [hv] using h1
      have hv23 : euc4SndCLM v = 0 :=
        (swarmW07Blow2D_bijective_fderiv (by norm_num) (mem_ball_zero_iff.mpr hy.2.2.2)).1
          (hv23_eq.trans (map_zero _).symm)
      ext i; fin_cases i
      · exact hv0
      · exact hv1
      · exact congrArg (fun w : Euc 2 => w 0) hv23
      · exact congrArg (fun w : Euc 2 => w 1) hv23
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step A: Invert `Θ : U_pipe ≃ Euc4` via `openPartialHomeomorph_of_injOn_bijective_fderiv` on `Euc4`!
  obtain ⟨eΘ, heΘ_max, heΘ_src, heΘ_tgt, heΘ_symm, heΘ_left⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hU_open hΘ_cd.contMDiffOn hΘ_inj hΘ_bij
  have heΘ_src_univ : eΘ.source = Set.univ := heΘ_src.trans hΘ_surj
  have heΘ_cd : ContDiff ℝ ∞ eΘ := by
    rw [← contDiffOn_univ, ← contMDiffOn_iff_contDiffOn, ← heΘ_src_univ]
    exact contMDiffOn_of_mem_maximalAtlas heΘ_max
  have heΘ_mem : ∀ z : Euc4, eΘ z ∈ U_pipe := fun z =>
    heΘ_tgt ▸ eΘ.map_source (by rw [heΘ_src_univ]; trivial)
  have heΘ_rinv : ∀ z : Euc4, Θ (eΘ z) = z := fun z => by
    rw [← heΘ_symm (eΘ z) (heΘ_mem z)]
    exact eΘ.left_inv (by rw [heΘ_src_univ]; trivial)
  have heΘ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ eΘ z) := fun z => by
    have hcomp : Θ ∘ eΘ = id := funext heΘ_rinv
    have hfd := fderiv_comp z ((hΘ_cd.contDiffAt (hU_open.mem_nhds (heΘ_mem z))).differentiableAt (by simp))
      (heΘ_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ eΘ z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step B: Build maximal-atlas chart `e_pipe` from `Φ_pipe ∘ eΘ` on `Set.univ`!
  let Φ_univ : Euc4 → M := Φ_pipe ∘ eΘ
  have hΦu_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_univ Set.univ :=
    hΦ_sm.comp heΘ_cd.contMDiff.contMDiffOn (fun z _ => heΘ_mem z)
  have hΦu_inj : Set.InjOn Φ_univ Set.univ := fun z₁ _ z₂ _ hEq => by
    have h1 := hΦ_inj (heΘ_mem z₁) (heΘ_mem z₂) hEq
    rw [← heΘ_rinv z₁, ← heΘ_rinv z₂, h1]
  have hΦu_bij : ∀ z ∈ (Set.univ : Set Euc4),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_univ z) ∘ Φ_univ) z) := fun z _ => by
    have hy := heΘ_mem z
    let c := chartAt Euc4 (Φ_pipe (eΘ z))
    have hcd : ContDiffAt ℝ ∞ (c ∘ Φ_pipe) (eΘ z) := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (eΘ z)
        (hΦ_sm.contMDiffAt (hU_open.mem_nhds hy))
    change Function.Bijective (fderiv ℝ ((c ∘ Φ_pipe) ∘ eΘ) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (heΘ_cd.differentiable (by simp) z)]
    exact (hΦ_bij (eΘ z) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).comp (heΘ_bij z)
  obtain ⟨e_pipe, hep_max, hep_src, hep_tgt, hep_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ hΦu_sm hΦu_inj hΦu_bij
  have hep_src_eq : e_pipe.source = Φ_pipe '' U_pipe := by
    rw [hep_src]; ext m; constructor
    · rintro ⟨z, _, rfl⟩; exact ⟨eΘ z, heΘ_mem z, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨Θ y, trivial, by dsimp only [Φ_univ, Function.comp_apply]; rw [heΘ_left y hy]⟩
  let pipeChart : SmoothChart4D M K := {
    e := e_pipe
    e_mem_atlas := hep_max
    center := 0
    radius := 3
    scale := 1
    radius_pos := by norm_num
    scale_pos := by norm_num
    closedBall_subset_target := by rw [hep_tgt]; exact Set.subset_univ _
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro m hm hK
      have hm_src : m ∈ e_pipe.source := by
        obtain ⟨z, hz, rfl⟩ := hm
        exact e_pipe.map_target (by rw [hep_tgt]; trivial)
      rw [hep_src_eq] at hm_src
      obtain ⟨y, hy, rfl⟩ := hm_src
      exact hΦ_avoid y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hK }
  have hsc_eq : ∀ z : Euc4, pipeChart.scaledEmbed z = Φ_pipe (eΘ z) := fun z => by
    change e_pipe.symm ((0 : Euc4) + (1 : ℝ) • z) = Φ_pipe (eΘ z)
    rw [zero_add, one_smul, hep_symm z trivial]; rfl
  refine ⟨pipeChart, eΘ, rfl, rfl, rfl, hep_tgt, ?_, ?_, ?_⟩
  · rintro m ⟨z, _, rfl⟩
    have hm_src : e_pipe.symm z ∈ e_pipe.source := e_pipe.map_target (by rw [hep_tgt]; trivial)
    rwa [hep_src_eq] at hm_src
  · intro z
    refine ⟨heΘ_mem z, hsc_eq z, ?_⟩
    have h2 : (euc4ToEuc2Prod z).2 = swarmW07Blow2D (5 / 4) (3 / 2) (euc4ToEuc2Prod (eΘ z)).2 := by
      have := congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).2) (heΘ_rinv z)
      simpa [Θ, swarmW07BoxToUniv, euc4ToEuc2Prod_euc2ProdToEuc4] using this.symm
    have hiff := swarmW07Blow2D_eq_zero_iff (c := 5 / 4) (R := 3 / 2) (mem_ball_zero_iff.mpr (heΘ_mem z).2.2.2)
    have hPA_iff : ∀ q : Euc4, q ∈ PlaneA ↔ (euc4ToEuc2Prod q).2 = 0 := fun q => by
      constructor
      · intro hq; ext i; fin_cases i; exact hq.1; exact hq.2
      · intro hq; exact ⟨congrArg (fun v : Euc 2 => v 0) hq, congrArg (fun v : Euc 2 => v 1) hq⟩
    rw [hPA_iff, hPA_iff, h2, hiff]
  · intro y hy0_lo hy0_hi hy1 hy23
    have hyU : y ∈ U_pipe := ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hΘy : Θ y = y := by
      dsimp only [Θ, swarmW07BoxToUniv]
      have hy0' : (euc4ToEuc2Prod y).1 0 = y 0 := rfl
      have hy1' : (euc4ToEuc2Prod y).1 1 = y 1 := rfl
      rw [hy0', hy1', swarmW07Blow1D_eq_self (abs_le.mpr ⟨by linarith, by linarith⟩),
        swarmW07Blow1D_eq_self hy1, swarmW07Blow2D_eq_self hy23]
      have h1 : (WithLp.toLp 2 ![1 / 2 + (y 0 - 1 / 2), y 1] : Euc 2) = (euc4ToEuc2Prod y).1 := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
      rw [h1, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    have heΘy : eΘ y = y := by simpa [hΘy] using heΘ_left y hyU
    rw [hsc_eq y, heΘy]

end BoxToUnivChart

/-! ## Section 2: Wide Squash, Radial Thinning, Orientation Absorption & All-`w` Gluing -/

section SquashThinAndMatch

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW07_sphereLocalParam4D_coord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  have hnorm1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖(x : Euc 3)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hx2
  · have hpos : 0 < 1 + x.1 2 := by linarith
    have hden_eq : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 =
        2 / (1 + x.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith
  · have hx2_neg : x.1 2 < 0 := not_le.mp hx2
    have hpos : 0 < 1 - x.1 2 := by linarith
    have hden_eq : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 =
        2 / (1 - x.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith

private def swarmW07SphereCoordOf (s : SphereS2) (w : Euc 3) : Euc 2 :=
  if 0 ≤ s.1 2 then WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
  else WithLp.toLp 2 ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]

private lemma swarmW07SphereCoordOf_contDiffAt (s w₀ : SphereS2)
    (hw₀ : if 0 ≤ s.1 2 then -1 < w₀.1 2 else w₀.1 2 < 1) :
    ContDiffAt ℝ ∞ (swarmW07SphereCoordOf s) w₀.1 := by
  unfold swarmW07SphereCoordOf
  split_ifs with hs
  · simp only [hs, ↓reduceIte] at hw₀
    have hden : (1 : ℝ) + w₀.1 2 ≠ 0 := by linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
  · simp only [hs, ↓reduceIte] at hw₀
    have hden : (1 : ℝ) - w₀.1 2 ≠ 0 := by linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden).neg

private lemma swarmW07SphereCoordOf_param (s w : SphereS2)
    (hw : if 0 ≤ s.1 2 then -1 < w.1 2 else w.1 2 < 1) :
    sphereLocalParam4D s (swarmW07SphereCoordOf s w.1) = w.1 := by
  have hwsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq w.1
    rw [mem_sphere_zero_iff_norm.mp w.2, one_pow, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  unfold sphereLocalParam4D swarmW07SphereCoordOf
  split_ifs with hs
  · simp only [hs, ↓reduceIte] at hw
    have hd : 1 + w.1 2 ≠ 0 := by linarith
    have hst : stereoDenom (WithLp.toLp 2 ![w.1 0 / (1 + w.1 2), w.1 1 / (1 + w.1 2)]) = 2 / (1 + w.1 2) := by
      unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; linear_combination hwsq
    ext i; fin_cases i
    · change (2 * (w.1 0 / (1 + w.1 2))) / stereoDenom _ = w.1 0
      rw [hst]; field_simp [hd]
    · change (2 * (w.1 1 / (1 + w.1 2))) / stereoDenom _ = w.1 1
      rw [hst]; field_simp [hd]
    · change (1 - (w.1 0 / (1 + w.1 2)) ^ 2 - (w.1 1 / (1 + w.1 2)) ^ 2) / stereoDenom _ = w.1 2
      rw [hst]; field_simp [hd]; linear_combination -hwsq
  · simp only [hs, ↓reduceIte] at hw
    have hd : 1 - w.1 2 ≠ 0 := by linarith
    let b : Euc 2 := WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), w.1 1 / (1 - w.1 2)]
    have hb_eq : (WithLp.toLp 2 ![(WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), -(w.1 1 / (1 - w.1 2))] : Euc 2) 0,
        -(WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), -(w.1 1 / (1 - w.1 2))] : Euc 2) 1] : Euc 2) = b := by
      ext i; fin_cases i <;> simp [b]
    have hst : stereoDenom b = 2 / (1 - w.1 2) := by
      unfold stereoDenom b; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; linear_combination hwsq
    change sphereS2HemisphereMinus _ = w.1
    rw [hb_eq]
    ext i; fin_cases i
    · change (2 * (w.1 0 / (1 - w.1 2))) / stereoDenom b = w.1 0
      rw [hst]; field_simp [hd]
    · change (2 * (w.1 1 / (1 - w.1 2))) / stereoDenom b = w.1 1
      rw [hst]; field_simp [hd]
    · change ((w.1 0 / (1 - w.1 2)) ^ 2 + (w.1 1 / (1 - w.1 2)) ^ 2 - 1) / stereoDenom b = w.1 2
      rw [hst]; field_simp [hd]; linear_combination hwsq

private lemma swarmW07SphereCoordOf_left_inv (s : SphereS2) (a : Euc 2) :
    swarmW07SphereCoordOf s (sphereLocalParam4D s a) = a := by
  have hst : 0 < stereoDenom a := by unfold stereoDenom; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  unfold sphereLocalParam4D swarmW07SphereCoordOf
  split_ifs with hs
  · ext i; fin_cases i
    · simp [sphereS2HemispherePlus, stereoDenom]; field_simp [hst.ne']; ring
    · simp [sphereS2HemispherePlus, stereoDenom]; field_simp [hst.ne']; ring
  · ext i; fin_cases i
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; field_simp [hst.ne']; ring
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; field_simp [hst.ne']; ring

private lemma swarmW07_sphereLocalParam4D_contDiff (s : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D s) := by
  unfold sphereLocalParam4D
  by_cases hs : 0 ≤ s.1 2
  · simpa [hs] using contDiff_sphereS2HemispherePlus
  · simp only [hs, ↓reduceIte]; exact contDiff_sphereS2HemisphereMinusOriented

private lemma swarmW07_sphereLocalParam4D_mem_S2 (s : SphereS2) (a : Euc 2) :
    sphereLocalParam4D s a ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere a
  · exact sphereS2HemisphereMinusOriented_mem_sphere a

/-- Wide `C^∞` radial squash `Euc 2 → Euc 2`: equals `id` on `‖w‖ ^ 2 ≤ 3 / 2` (an OPEN
neighborhood of `ClosedD2`) and satisfies `‖swarmW07SqWide w‖ ^ 2 ≤ 13 / 8 < 2` everywhere! -/
def swarmW07SqWide (w : Euc 2) : Euc 2 :=
  (Real.sqrt (1 + Real.smoothTransition (8 * (‖w‖ ^ 2 - 3 / 2)) * ((2 / 3 : ℝ) * ‖w‖ ^ 2 - 1)))⁻¹ • w

private lemma swarmW07SqWide_den_ge_one (w : Euc 2) :
    1 ≤ 1 + Real.smoothTransition (8 * (‖w‖ ^ 2 - 3 / 2)) * ((2 / 3 : ℝ) * ‖w‖ ^ 2 - 1) := by
  by_cases h : ‖w‖ ^ 2 ≤ 3 / 2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · push Not at h
    have := Real.smoothTransition.nonneg (8 * (‖w‖ ^ 2 - 3 / 2))
    nlinarith

lemma swarmW07SqWide_eq_self {w : Euc 2} (hw : ‖w‖ ^ 2 ≤ 3 / 2) :
    swarmW07SqWide w = w := by
  unfold swarmW07SqWide
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero,
    Real.sqrt_one, inv_one, one_smul]

lemma swarmW07SqWide_norm_sq_le (w : Euc 2) :
    ‖swarmW07SqWide w‖ ^ 2 ≤ 13 / 8 := by
  unfold swarmW07SqWide
  have hden := swarmW07SqWide_den_ge_one w
  have hsq_pos : 0 < Real.sqrt (1 + Real.smoothTransition (8 * (‖w‖ ^ 2 - 3 / 2)) * ((2 / 3 : ℝ) * ‖w‖ ^ 2 - 1)) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, inv_pow,
    Real.sq_sqrt (by linarith), inv_mul_le_iff₀ (by linarith)]
  by_cases h : ‖w‖ ^ 2 ≤ 13 / 8
  · nlinarith
  · push Not at h
    have h1 : Real.smoothTransition (8 * (‖w‖ ^ 2 - 3 / 2)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [h1]; linarith

lemma swarmW07SqWide_contDiff : ContDiff ℝ ∞ swarmW07SqWide := by
  unfold swarmW07SqWide
  have hnsq : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
    have hEq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := by
      funext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hrad : ContDiff ℝ ∞ (fun w : Euc 2 =>
      1 + Real.smoothTransition (8 * (‖w‖ ^ 2 - 3 / 2)) * ((2 / 3 : ℝ) * ‖w‖ ^ 2 - 1)) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq.sub contDiff_const))).mul
      ((contDiff_const.mul hnsq).sub contDiff_const))
  have hpos : ∀ w : Euc 2, 1 + Real.smoothTransition (8 * (‖w‖ ^ 2 - 3 / 2)) * ((2 / 3 : ℝ) * ‖w‖ ^ 2 - 1) ≠ 0 :=
    fun w => by linarith [swarmW07SqWide_den_ge_one w]
  exact ((hrad.sqrt hpos).inv fun w =>
    (Real.sqrt_pos.mpr (by linarith [swarmW07SqWide_den_ge_one w])).ne').smul contDiff_id

/-- **Radial normal thinning of a framed disc** on `‖x - x₀‖ ≤ 5 * ρ_D` by `ε_thin ∈ (0, 1]`,
blending back to `id` on `6 * ρ_D ≤ ‖x - x₀‖` (preserving `core`, `bij_fderiv`, and outer collar!). -/
theorem swarmW07_thin_disc_radial
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x₀ : Euc 2) {ρ_D ε_thin : ℝ} (hρ_pos : 0 < ρ_D) (h6_open : Metric.ball x₀ (6 * ρ_D) ⊆ OpenD2)
    (hε_pos : 0 < ε_thin) (hε_le1 : ε_thin ≤ 1) :
    ∃ D_thin : CInfFramedDisc b,
      D_thin.core = D.core ∧
      discCoreMap4D D_thin = discCoreMap4D D ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_thin.extMap (handleToEuc4 p)) ∘ D_thin.extMap) (handleToEuc4 p))) ∧
      (∀ x w : Euc 2, ‖x - x₀‖ ≤ 5 * ρ_D →
        D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, ε_thin • w))) ∧
      (∀ x w : Euc 2, 5 * ρ_D ≤ ‖x - x₀‖ → ‖w‖ ≤ 1 →
        ∃ w' : ClosedD2, D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w'.1))) ∧
      (∀ x w : Euc 2, 6 * ρ_D ≤ ‖x - x₀‖ →
        D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
      Set.range D_thin.framing ⊆ Set.range D.framing := by
  let lam : Euc 2 → ℝ := fun x =>
    ε_thin + (1 - ε_thin) * Real.smoothTransition ((‖x - x₀‖ ^ 2 - (5 * ρ_D) ^ 2) / (11 * ρ_D ^ 2))
  have hlam_cd : ContDiff ℝ ∞ lam := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - x₀‖ ^ 2) := by
      have hEq : (fun x : Euc 2 => ‖x - x₀‖ ^ 2) = fun x => (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hnsq.sub contDiff_const).div_const _)))
  have hlam_bounds : ∀ x, ε_thin ≤ lam x ∧ lam x ≤ 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg ((‖x - x₀‖ ^ 2 - (5 * ρ_D) ^ 2) / (11 * ρ_D ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖x - x₀‖ ^ 2 - (5 * ρ_D) ^ 2) / (11 * ρ_D ^ 2))
    dsimp only [lam]; constructor <;> nlinarith
  have hlam_in : ∀ x, ‖x - x₀‖ ≤ 5 * ρ_D → lam x = ε_thin := fun x hx => by
    dsimp only [lam]
    have hle : (‖x - x₀‖ ^ 2 - (5 * ρ_D) ^ 2) / (11 * ρ_D ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₀)]) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hlam_out : ∀ x, 6 * ρ_D ≤ ‖x - x₀‖ → lam x = 1 := fun x hx => by
    dsimp only [lam]
    have hge : 1 ≤ (‖x - x₀‖ ^ 2 - (5 * ρ_D) ^ 2) / (11 * ρ_D ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg (x - x₀)]
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring
  let Θ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, lam (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (lam (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hlam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hlam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun z =>
        (lt_of_lt_of_le hε_pos (hlam_bounds _).1).ne').smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_linv : ∀ z, Θ_inv (Θ z) = z := fun z => by
    dsimp only [Θ, Θ_inv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ (lt_of_lt_of_le hε_pos (hlam_bounds _).1).ne', one_smul, Prod.mk.eta,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΘ_bij : ∀ z, Function.Bijective (fderiv ℝ Θ z) := fun z => by
    have hcomp : Θ_inv ∘ Θ = id := funext hΘ_linv
    have hfd := fderiv_comp z (hΘinv_cd.differentiable (by simp) _) (hΘ_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ Θ z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΘ_SH : ∀ p : StandardHandle, ∃ q : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 q := fun p => by
    have hle1 := (hlam_bounds p.1.1).2
    have hpos := lt_of_lt_of_le hε_pos (hlam_bounds p.1.1).1
    refine ⟨(p.1, ⟨lam p.1.1 • p.2.1, ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    · dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let extM : Euc4 → M := D.extMap ∘ Θ
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := D.contMDiff_extMap.comp hΘ_cd.contMDiff
  have hext_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, hq⟩ := hΘ_SH p
    let c := chartAt Euc4 (extM (handleToEuc4 p))
    have hcd : ContDiffAt ℝ ∞ (c ∘ D.extMap) (Θ (handleToEuc4 p)) := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (Θ (handleToEuc4 p)) D.contMDiff_extMap.contMDiffAt
    change Function.Bijective (fderiv ℝ ((c ∘ D.extMap) ∘ Θ) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) (hcd.differentiableAt (by simp)) (hΘ_cd.differentiable (by simp) _)]
    have hD_q : Function.Bijective (fderiv ℝ (c ∘ D.extMap) (Θ (handleToEuc4 p))) := by
      have hval : extM (handleToEuc4 p) = D.extMap (handleToEuc4 q) := by
        change D.extMap (Θ (handleToEuc4 p)) = _; rw [hq]
      rw [hq]; simpa [c, hval] using hD_bij q
    exact hD_q.comp (hΘ_bij (handleToEuc4 p))
  have hrng : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ Set.range D.framing := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hΘ_SH p
    exact ⟨q, (D.extMap_eq q).symm.trans (by change D.extMap (handleToEuc4 q) = D.extMap (Θ (handleToEuc4 p)); rw [hq])⟩
  let D_thin : CInfFramedDisc b := {
    framing := ⟨fun p => extM (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have h6 : 6 * ρ_D ≤ ‖(p.1.1 : Euc 2) - x₀‖ := by
        by_contra hlt; push Not at hlt
        have hm := h6_open (by rwa [Metric.mem_ball, dist_eq_norm])
        have h1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hm
        have h2 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        linarith
      change D.extMap (Θ (handleToEuc4 p.1)) = b.map p
      have hΘp : Θ (handleToEuc4 p.1) = handleToEuc4 p.1 := by
        dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hlam_out _ h6, one_smul]
      rw [hΘp, D.extMap_eq p.1, D.agrees_boundary p]
    disjoint_K := D.disjoint_K.mono_left hrng
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := locally_inj_of_bijective_fderiv hext_sm.contMDiffAt (hext_bij p)
      exact ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hUinj hp₁ hp₂ hEq)⟩
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl }
  refine ⟨D_thin, ?_, ?_, hext_bij, ?_, ?_, ?_, hrng⟩
  · ext x; change D.extMap (Θ (handleToEuc4 (x, ⟨0, _⟩))) = D.core x
    dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  · funext x; change D.extMap (Θ (euc2ProdToEuc4 (x, 0))) = D.extMap (euc2ProdToEuc4 (x, 0))
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · intro x w hx
    change D.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hlam_in x hx]
  · intro x w _ hw
    have hpos := lt_of_lt_of_le hε_pos (hlam_bounds x).1
    have hle1 := (hlam_bounds x).2
    refine ⟨⟨lam x • w, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]; nlinarith [norm_nonneg w]⟩, ?_⟩
    change D.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro x w hx
    change D.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hlam_out x hx, one_smul]

/-- **Normal thinning of a framed sphere** by a constant `ε_thin ∈ (0, 1]`. -/
theorem swarmW07_thin_sphere
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {ε_thin : ℝ} (hε_pos : 0 < ε_thin) (hε_le1 : ε_thin ≤ 1) :
    ∃ g_thin : CInfFramedSphere M K,
      g_thin.core = g.core ∧
      (∀ (y : Euc 3) (v : Euc 2), g_thin.extMap (y, v) = g.extMap (y, ε_thin • v)) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_thin.framing (y, v)) ∘ sphereLocalFramedMap4D g_thin y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      Set.range g_thin.framing ⊆ Set.range g.framing := by
  let S_sc : Euc 3 × Euc 2 → Euc 3 × Euc 2 := fun p => (p.1, ε_thin • p.2)
  have hS_cd : ContDiff ℝ ∞ S_sc := contDiff_fst.prodMk (contDiff_snd.const_smul ε_thin)
  have hv_mem : ∀ v : ClosedD2, ε_thin • v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
  let g_thin : CInfFramedSphere M K := {
    framing := ⟨fun p => g.framing (p.1, ⟨ε_thin • p.2.1, hv_mem p.2⟩),
      g.framing.continuous.comp (continuous_fst.prodMk
        (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).const_smul ε_thin) _))⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨(p.1, ⟨ε_thin • p.2.1, hv_mem p.2⟩), rfl⟩)
    locally_injective := fun p => by
      let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨ε_thin • q.2.1, hv_mem q.2⟩)
      have hf_cont : Continuous f :=
        continuous_fst.prodMk (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).const_smul ε_thin) _)
      have hf_inj : Function.Injective f := fun q₁ q₂ h => by
        have h1 := congrArg Prod.fst h
        dsimp only [f] at h1
        have h2 := congrArg (fun x : SphereS2 × ClosedD2 => (x.2 : Euc 2)) h
        dsimp only [f] at h2
        exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hε_pos.ne' h2))
      obtain ⟨U, hU, hUinj⟩ := g.locally_injective (f p)
      exact ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU,
        fun q₁ hq₁ q₂ hq₂ hEq => hf_inj (hUinj hq₁ hq₂ hEq)⟩
    extMap := g.extMap ∘ S_sc
    contMDiff_extMap := g.contMDiff_extMap.comp hS_cd.contMDiff
    extMap_eq := fun y v => g.extMap_eq y ⟨ε_thin • v.1, hv_mem v⟩ }
  refine ⟨g_thin, ?_, fun _ _ => rfl, ?_, ?_⟩
  · ext y; change g.framing (y, ⟨ε_thin • 0, _⟩) = g.core y
    simp only [smul_zero]; rfl
  · intro y v
    let L4 : Euc4 →L[ℝ] Euc4 :=
      (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        (((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ε_thin • ContinuousLinearMap.id ℝ (Euc 2))).comp
          (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))
    have hL4_apply : ∀ z : Euc4, L4 z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ε_thin • (euc4ToEuc2Prod z).2) :=
      fun _ => rfl
    have hL4_bij : Function.Bijective L4 := by
      have hsc_bij : Function.Bijective (ε_thin • ContinuousLinearMap.id ℝ (Euc 2)) :=
        ⟨fun a b h => smul_right_injective (Euc 2) hε_pos.ne' h,
         fun w => ⟨ε_thin⁻¹ • w, by simp [smul_smul, inv_mul_cancel₀ hε_pos.ne']⟩⟩
      exact euc4ProdCLE.symm.bijective.comp ((Function.bijective_id.prodMap hsc_bij).comp euc4ProdCLE.bijective)
    have hcomp : sphereLocalFramedMap4D g_thin y = sphereLocalFramedMap4D g y ∘ L4 := by
      funext z; dsimp only [sphereLocalFramedMap4D, g_thin, S_sc, Function.comp_apply]
      rw [hL4_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    let v' : ClosedD2 := ⟨ε_thin • v.1, hv_mem v⟩
    have hL4_pt : L4 (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)) = euc2ProdToEuc4 (sphereLocalCoord4D y, v'.1) := by
      rw [hL4_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (g.framing (y, v')) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v'.1)) := by
      have hparam : ContDiff ℝ ∞ (sphereLocalParam4D y) := swarmW07_sphereLocalParam4D_contDiff y
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y) :=
        g.contMDiff_extMap.comp ((hparam.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
      let c := chartAt Euc4 (g.framing (y, v'))
      have hpt : sphereLocalFramedMap4D g y (euc2ProdToEuc4 (sphereLocalCoord4D y, v'.1)) = g.framing (y, v') := by
        dsimp only [sphereLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07_sphereLocalParam4D_coord]; exact g.extMap_eq y v'
      exact contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hpt ▸ mem_chart_source _ _))).comp _ hsm.contMDiffAt
    have hval_eq : g_thin.framing (y, v) = g.framing (y, v') := rfl
    rw [hval_eq, hcomp]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (g.framing (y, v')) ∘ sphereLocalFramedMap4D g y) ∘ L4)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
    rw [fderiv_comp _ (hL4_pt.symm ▸ hcd.differentiableAt (by simp)) L4.differentiableAt, hL4_pt, L4.hasFDerivAt.fderiv]
    exact (hg_bij y v').comp hL4_bij
  · rintro _ ⟨p, rfl⟩; exact ⟨(p.1, ⟨ε_thin • p.2.1, hv_mem p.2⟩), rfl⟩

/-- **All-`w` Disc Matching Glue**: Upgrades bounded-`w` matching (`‖w‖ ^ 2 ≤ 2`, `‖x - x₀‖ ≤ 6/5 * ρ₀`)
against a `SmoothChart4D` (`e.target = Set.univ`, `scale = 1`, `center = 0`) to unbounded `∀ w : Euc 2`
matching on `‖x - x₀‖ ≤ ρ₀`, while preserving `framing`, `core`, `discCoreMap4D`, and `bij_fderiv`
IDENTICALLY! -/
theorem swarmW07_disc_match_all_w
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (pipeChart : SmoothChart4D M K)
    (hpipe_tgt : pipeChart.e.target = Set.univ)
    (hpipe_ctr : pipeChart.center = 0) (hpipe_sc : pipeChart.scale = 1)
    {x₀ : Euc 2} {ρ₀ η : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hmatch_bd : ∀ x w : Euc 2, ‖x - x₀‖ < (6 / 5 : ℝ) * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D.extMap (euc2ProdToEuc4 (x, w)) = pipeChart.scaledEmbed (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - x₀)))) :
    ∃ D_m : CInfFramedDisc b,
      D_m.framing = D.framing ∧
      D_m.core = D.core ∧
      discCoreMap4D D_m = discCoreMap4D D ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      (∀ x w : Euc 2, ‖x - x₀‖ ≤ ρ₀ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = pipeChart.scaledEmbed (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - x₀)))) ∧
      (∀ x w : Euc 2, (6 / 5 : ℝ) * ρ₀ ≤ ‖x - x₀‖ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) := by
  let β : Euc 2 → ℝ := fun x => Real.smoothTransition (10 * ((11 / 10 : ℝ) - ‖x - x₀‖ ^ 2 / ρ₀ ^ 2))
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - x₀‖ ^ 2) := by
      have hEq : (fun x : Euc 2 => ‖x - x₀‖ ^ 2) = fun x => (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (hnsq.div_const _)))
  have hβ_one : ∀ x, ‖x - x₀‖ ≤ ρ₀ → β x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      have hdiv : ‖x - x₀‖ ^ 2 / ρ₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hρ₀_pos)).mpr
        (by nlinarith [norm_nonneg (x - x₀)])
      linarith)
  have hβ_zero : ∀ x, (11 / 10 : ℝ) * ρ₀ ^ 2 ≤ ‖x - x₀‖ ^ 2 → β x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      have hdiv : (11 / 10 : ℝ) ≤ ‖x - x₀‖ ^ 2 / ρ₀ ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hρ₀_pos)).mpr hx
      linarith)
  have hpipe_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.scaledEmbed := by
    intro z
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.e.symm Set.univ := by
      rw [← hpipe_tgt]; exact contMDiffOn_symm_of_mem_maximalAtlas pipeChart.e_mem_atlas
    have hEq : pipeChart.scaledEmbed = pipeChart.e.symm := by
      funext w; change pipeChart.e.symm (pipeChart.center + pipeChart.scale • w) = _
      rw [hpipe_ctr, hpipe_sc, zero_add, one_smul]
    rw [hEq]; exact h1.contMDiffAt Filter.univ_mem
  let f_in : Euc4 → M := fun z =>
    let x := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    pipeChart.scaledEmbed (euc2ProdToEuc4 (η • ((1 - β x) • swarmW07SqWide w + β x • w), ρ₀⁻¹ • (x - x₀)))
  let f_out : Euc4 → M := fun z => D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2))
  let extM : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1 - x₀‖ < (6 / 5 : ℝ) * ρ₀ then f_in z else f_out z
  have hfin_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_in := by
    have hx : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := contDiff_fst.comp euc4ProdCLE.contDiff
    have hw : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := contDiff_snd.comp euc4ProdCLE.contDiff
    have hbl : ContDiff ℝ ∞ (fun z : Euc4 =>
        η • ((1 - β (euc4ToEuc2Prod z).1) • swarmW07SqWide (euc4ToEuc2Prod z).2 +
          β (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)) :=
      (((contDiff_const.sub (hβ_cd.comp hx)).smul (swarmW07SqWide_contDiff.comp hw)).add
        ((hβ_cd.comp hx).smul hw)).const_smul η
    exact hpipe_sm.comp (euc4ProdCLE.symm.contDiff.comp (hbl.prodMk ((hx.sub contDiff_const).const_smul ρ₀⁻¹))).contMDiff
  have hfout_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_out :=
    D.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (swarmW07SqWide_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
  have hoverlap : ∀ z : Euc4, (11 / 10 : ℝ) * ρ₀ ^ 2 ≤ ‖(euc4ToEuc2Prod z).1 - x₀‖ ^ 2 →
      ‖(euc4ToEuc2Prod z).1 - x₀‖ < (6 / 5 : ℝ) * ρ₀ → f_in z = f_out z := fun z hlo hhi => by
    dsimp only [f_in, f_out]
    rw [hβ_zero _ hlo, sub_zero, one_smul, zero_smul, add_zero]
    exact (hmatch_bd _ _ hhi ((swarmW07SqWide_norm_sq_le _).trans (by norm_num))).symm
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z => by
    by_cases h : ‖(euc4ToEuc2Prod z).1 - x₀‖ < (6 / 5 : ℝ) * ρ₀
    · refine (hfin_sm z).congr_of_eventuallyEq ?_
      have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - x₀‖ < (6 / 5 : ℝ) * ρ₀} :=
        isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
      filter_upwards [hO.mem_nhds h] with q hq
      simp only [extM, hq, ↓reduceIte]
    · push Not at h
      refine (hfout_sm z).congr_of_eventuallyEq ?_
      have hO : IsOpen {q : Euc4 | (11 / 10 : ℝ) * ρ₀ ^ 2 < ‖(euc4ToEuc2Prod q).1 - x₀‖ ^ 2} :=
        isOpen_lt continuous_const (((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm.pow 2)
      have hzO : (11 / 10 : ℝ) * ρ₀ ^ 2 < ‖(euc4ToEuc2Prod z).1 - x₀‖ ^ 2 := by nlinarith [norm_nonneg ((euc4ToEuc2Prod z).1 - x₀)]
      filter_upwards [hO.mem_nhds hzO] with q hq
      dsimp only [extM]
      split_ifs with hlt
      · exact hoverlap q hq.le hlt
      · rfl
  -- On the open set `{z | ‖w‖ ^ 2 < 3 / 2}` (containing `StandardHandle`!), `extM z = D.extMap z`!
  have hext_eq_near : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2 → extM z = D.extMap z := fun z hw => by
    have hsq := swarmW07SqWide_eq_self hw.le
    dsimp only [extM]
    split_ifs with hlt
    · dsimp only [f_in]
      rw [hsq, ← add_smul, sub_add_cancel, one_smul]
      have := (hmatch_bd (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hlt (by linarith)).symm
      rwa [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] at this
    · dsimp only [f_out]
      rw [hsq, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hext_eq_SH : ∀ p : StandardHandle, extM (handleToEuc4 p) = D.framing p := fun p => by
    have hw : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ^ 2 < 3 / 2 := by
      rw [euc4ToEuc2Prod_handleToEuc4]
      have := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [norm_nonneg (p.2 : Euc 2)]
    exact (hext_eq_near _ hw).trans (D.extMap_eq p)
  have hext_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    have hO : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} :=
      isOpen_lt ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.pow 2) continuous_const
    have hpO : handleToEuc4 p ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} := by
      change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ^ 2 < 3 / 2
      rw [euc4ToEuc2Prod_handleToEuc4]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
    have hev : extM =ᶠ[𝓝 (handleToEuc4 p)] D.extMap :=
      Filter.eventually_of_mem (hO.mem_nhds hpO) hext_eq_near
    have hval : extM (handleToEuc4 p) = D.extMap (handleToEuc4 p) := hev.self_of_nhds
    rw [hval, (hev.fun_comp (chartAt Euc4 (D.extMap (handleToEuc4 p)))).fderiv_eq]
    exact hD_bij p
  let D_m : CInfFramedDisc b := {
    framing := D.framing
    agrees_boundary := D.agrees_boundary
    disjoint_K := D.disjoint_K
    locally_injective := D.locally_injective
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := hext_eq_SH }
  refine ⟨D_m, rfl, rfl, ?_, hext_bij, ?_, ?_⟩
  · funext x
    change extM (euc2ProdToEuc4 (x, 0)) = D.extMap (euc2ProdToEuc4 (x, 0))
    exact hext_eq_near _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num)
  · intro x w hx
    change extM (euc2ProdToEuc4 (x, w)) = _
    dsimp only [extM]
    have hlt : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))).1 - x₀‖ < (6 / 5 : ℝ) * ρ₀ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    simp only [hlt, ↓reduceIte]
    dsimp only [f_in]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hβ_one x hx, sub_self, zero_smul, zero_add, one_smul]
  · intro x w hx
    change extM (euc2ProdToEuc4 (x, w)) = _
    dsimp only [extM]
    have hge : ¬ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))).1 - x₀‖ < (6 / 5 : ℝ) * ρ₀ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact not_lt.mpr hx
    simp only [hge, ↓reduceIte]
    dsimp only [f_out]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Orthogonal linear involution on `Euc 3` implementing `flipEuc2 flip_b` on `sphereReflectTo u₀ ∘ sphereS2HemispherePlus`. -/
private def swarmW07SphereFlipCLM (u₀ : SphereS2) (flip_b : Bool) : Euc 3 →L[ℝ] Euc 3 :=
  if !flip_b then ContinuousLinearMap.id ℝ (Euc 3)
  else
    let R : Euc 3 →L[ℝ] Euc 3 :=
      if u₀.1 = northPoleS2.1 then ContinuousLinearMap.id ℝ (Euc 3)
      else
        let w : Euc 3 := u₀.1 - northPoleS2.1
        ContinuousLinearMap.id ℝ (Euc 3) - ((2 / ‖w‖ ^ 2) • innerSL ℝ w).smulRight w
    let F : Euc 3 →L[ℝ] Euc 3 :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
          | ⟨1, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
          | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
    R.comp (F.comp R)

private lemma swarmW07SphereFlipCLM_apply_true (u₀ : SphereS2) (v : Euc 3) :
    swarmW07SphereFlipCLM u₀ true v =
      sphereReflectTo u₀ (WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1, (sphereReflectTo u₀ v) 2]) := by
  have hR_eq : ∀ x : Euc 3,
      (if u₀.1 = northPoleS2.1 then ContinuousLinearMap.id ℝ (Euc 3)
       else ContinuousLinearMap.id ℝ (Euc 3) -
         ((2 / ‖u₀.1 - northPoleS2.1‖ ^ 2) • innerSL ℝ (u₀.1 - northPoleS2.1)).smulRight (u₀.1 - northPoleS2.1)) x =
      sphereReflectTo u₀ x := fun x => by
    unfold sphereReflectTo
    split_ifs with h
    · rfl
    · simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply]
      congr 1; rw [real_inner_comm]; ring_nf
  unfold swarmW07SphereFlipCLM
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.comp_apply]
  rw [hR_eq, hR_eq]
  congr 1
  ext i; fin_cases i <;> rfl

private lemma swarmW07SphereFlipCLM_norm (u₀ : SphereS2) (flip_b : Bool) (v : Euc 3) :
    ‖swarmW07SphereFlipCLM u₀ flip_b v‖ = ‖v‖ := by
  cases flip_b
  · simp [swarmW07SphereFlipCLM]
  · rw [swarmW07SphereFlipCLM_apply_true, sphereReflectTo_norm]
    have hsq : ‖(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3)‖ ^ 2 = ‖sphereReflectTo u₀ v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hEq : ‖(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3)‖ = ‖sphereReflectTo u₀ v‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3), norm_nonneg (sphereReflectTo u₀ v)]
    rw [hEq, sphereReflectTo_norm]

private lemma swarmW07SphereFlipCLM_involutive (u₀ : SphereS2) (flip_b : Bool) (v : Euc 3) :
    swarmW07SphereFlipCLM u₀ flip_b (swarmW07SphereFlipCLM u₀ flip_b v) = v := by
  cases flip_b
  · simp [swarmW07SphereFlipCLM]
  · rw [swarmW07SphereFlipCLM_apply_true, swarmW07SphereFlipCLM_apply_true, sphereReflectTo_involutive]
    have h1 : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3) 0,
      -(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1, (sphereReflectTo u₀ v) 2] : Euc 3) 1,
      (WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1, (sphereReflectTo u₀ v) 2] : Euc 3) 2] : Euc 3) =
      sphereReflectTo u₀ v := by ext i; fin_cases i <;> simp
    rw [h1, sphereReflectTo_involutive]

private lemma swarmW07SphereFlipCLM_plus (u₀ : SphereS2) (flip_b : Bool) (q : Euc 2) :
    swarmW07SphereFlipCLM u₀ flip_b (sphereReflectTo u₀ (sphereS2HemispherePlus q)) =
      sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b q)) := by
  cases flip_b
  · simp [swarmW07SphereFlipCLM, flipEuc2]
  · rw [swarmW07SphereFlipCLM_apply_true, sphereReflectTo_involutive]
    congr 1
    ext i; fin_cases i
    · simp [sphereS2HemispherePlus, stereoDenom, flipEuc2]
    · simp [sphereS2HemispherePlus, stereoDenom, flipEuc2]; ring
    · simp [sphereS2HemispherePlus, stereoDenom, flipEuc2]

private lemma swarmW07SphereFlipCLM_fix_pole (u₀ : SphereS2) (flip_b : Bool) :
    swarmW07SphereFlipCLM u₀ flip_b u₀.1 = u₀.1 := by
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have h := swarmW07SphereFlipCLM_plus u₀ flip_b 0
  rwa [flipEuc2_zero, hnp, sphereReflectTo_northPole] at h

private lemma swarmW07_sphereS2HemisphereMinus_inj :
    Function.Injective sphereS2HemisphereMinus := by
  have hinv : ∀ a : Euc 2, WithLp.toLp 2 ![sphereS2HemisphereMinus a 0 / (1 - sphereS2HemisphereMinus a 2),
      sphereS2HemisphereMinus a 1 / (1 - sphereS2HemisphereMinus a 2)] = a := fun a => by
    have hden : 0 < stereoDenom a := by unfold stereoDenom; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have h1m : 1 - sphereS2HemisphereMinus a 2 = 2 / stereoDenom a := by
      change 1 - (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a = 2 / stereoDenom a
      rw [one_sub_div hden.ne']; congr 1; unfold stereoDenom; ring
    ext i; fin_cases i
    · change sphereS2HemisphereMinus a 0 / (1 - sphereS2HemisphereMinus a 2) = a 0
      rw [h1m]; change (2 * a 0 / stereoDenom a) / (2 / stereoDenom a) = a 0
      field_simp [hden.ne']
    · change sphereS2HemisphereMinus a 1 / (1 - sphereS2HemisphereMinus a 2) = a 1
      rw [h1m]; change (2 * a 1 / stereoDenom a) / (2 / stereoDenom a) = a 1
      field_simp [hden.ne']
  intro a b hab
  rw [← hinv a, ← hinv b, hab]

private lemma swarmW07_flip_continuous : Continuous swarmW04CFlip := by
  have hEq : swarmW04CFlip = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun w : Euc 2 => ![-w 0, w 1] := rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

private lemma swarmW07_flip_involutive : Function.Involutive swarmW04CFlip := fun w => by
  ext i; fin_cases i <;> simp [swarmW04CFlip]

private def swarmW07DualPsi1 (u_g : SphereS2) (c : ℝ) (a : ClosedD2) : SphereS2 :=
  ⟨sphereReflectTo u_g (sphereS2HemisphereMinus (c • (a : Euc 2))),
    sphereReflectTo_mem_sphere u_g (sphereS2HemisphereMinus_mem_sphere _)⟩

private lemma swarmW07DualPsi1_continuous (u_g : SphereS2) (c : ℝ) :
    Continuous (swarmW07DualPsi1 u_g c) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun a : ClosedD2 => c • (a : Euc 2)) := continuous_subtype_val.const_smul c
  have h2 : Continuous (fun a : ClosedD2 => sphereS2HemisphereMinus (c • (a : Euc 2))) :=
    contDiff_sphereS2HemisphereMinus.continuous.comp h1
  exact (contDiff_sphereReflectTo u_g).continuous.comp h2

private lemma swarmW07DualPsi1_injective (u_g : SphereS2) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (swarmW07DualPsi1 u_g c) := fun a₁ a₂ h => by
  have h1 := congrArg (fun q : SphereS2 => sphereReflectTo u_g q.1) h
  dsimp only [swarmW07DualPsi1] at h1
  rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at h1
  exact Subtype.ext (smul_right_injective (Euc 2) hc (swarmW07_sphereS2HemisphereMinus_inj h1))

private def swarmW07DualPsi2 (w : ClosedD2) : ClosedD2 :=
  ⟨swarmW04CFlip w.1, by rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact mem_closedBall_zero_iff.mp w.2⟩

private lemma swarmW07DualPsi2_continuous : Continuous swarmW07DualPsi2 :=
  (swarmW07_flip_continuous.comp continuous_subtype_val).subtype_mk _

private lemma swarmW07DualPsi2_injective : Function.Injective swarmW07DualPsi2 := fun _ _ h =>
  Subtype.ext (swarmW07_flip_involutive.injective (congrArg Subtype.val h))

private lemma swarmW07_dual_loc_inj_of_sphere
    {K : Set M} (g_m : CInfFramedSphere M K) (u_g : SphereS2) {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) :
    ∀ (u v : ClosedD2), ∃ U ∈ 𝓝 (u, v), Set.InjOn
      (fun p : ClosedD2 × ClosedD2 =>
        g_m.extMap (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • (p.1 : Euc 2))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) U := by
  intro u v
  let c : ℝ := (2 * (ρ₀ / 4))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by positivity)
  let ψ_map : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 :=
    Prod.map (swarmW07DualPsi1 u_g c) swarmW07DualPsi2
  have hψ_cont : Continuous ψ_map :=
    (swarmW07DualPsi1_continuous u_g c).prodMap swarmW07DualPsi2_continuous
  have hψ_inj : Function.Injective ψ_map :=
    (swarmW07DualPsi1_injective u_g hc).prodMap swarmW07DualPsi2_injective
  obtain ⟨U, hU, hUinj⟩ := g_m.locally_injective (ψ_map (u, v))
  refine ⟨ψ_map ⁻¹' U, hψ_cont.continuousAt.preimage_mem_nhds hU, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hEq' : g_m.framing (ψ_map p₁) = g_m.framing (ψ_map p₂) := by
    rw [← g_m.extMap_eq (ψ_map p₁).1 (ψ_map p₁).2, ← g_m.extMap_eq (ψ_map p₂).1 (ψ_map p₂).2]
    exact hEq
  exact hψ_inj (hUinj hp₁ hp₂ hEq')

set_option maxHeartbeats 600000 in
/-- **Orientation Absorption + Radial Normalization + All-`w` Sphere Matching Glue**:
Given `g_al : CInfFramedSphere M K` (`hg_bij`) matching `pipeChart` with arbitrary `flip_b, ε_g`
for `‖q‖ ≤ (6/5) * ρ₀`, `‖w'‖ ^ 2 ≤ 2`, constructs `g_m : CInfFramedSphere M K` with:
- `Set.range g_m.core = Set.range g_al.core` and `Set.range g_m.framing = Set.range g_al.framing`,
- `g_m.framing (y, v) = g_al.framing (⟨R_flip y, ...⟩, ⟨S_eps v, ...⟩)` (fixing `u_g`!),
- full `g_m_bij`,
- LITERAL unbounded-`w` `match_dual` with `flip_b = false` and `ε_g = 1` (`latR = ρ₀ / 4`),
- AND `dual_loc_inj` for `SmoothPipeTubingData`! -/
theorem swarmW07_sphere_absorb_and_match_all_w
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (pipeChart : SmoothChart4D M K)
    (hpipe_tgt : pipeChart.e.target = Set.univ)
    (hpipe_ctr : pipeChart.center = 0) (hpipe_sc : pipeChart.scale = 1)
    (u_g : SphereS2) (flip_b : Bool) (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1)
    {ρ₀ η : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le_half : ρ₀ ≤ 1 / 2)
    (hmatch_bd : ∀ q w' : Euc 2, ‖q‖ < (6 / 5 : ℝ) * ρ₀ → ‖w'‖ ^ 2 ≤ 2 →
      g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), w') =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], ρ₀⁻¹ • q))) :
    ∃ g_m : CInfFramedSphere M K,
      Set.range g_m.core = Set.range g.core ∧
      Set.range g_m.framing = Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2),
        ∃ (y' : SphereS2) (v' : ClosedD2),
          (y' = u_g ↔ y = u_g) ∧
          (v = ⟨0, mem_closedBall_self zero_le_one⟩ → v' = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
          g_m.framing (y, v) = g.framing (y', v')) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      (∀ (x₀ x w : Euc 2), 1 / 2 * ρ₀ ≤ ‖x - x₀‖ → ‖x - x₀‖ < 9 / 16 * ρ₀ →
        g_m.extMap (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • (ρ₀⁻¹ • (x - x₀)))),
            WithLp.toLp 2 ![-w 0, w 1]) =
          pipeChart.scaledEmbed (euc2ProdToEuc4
            (WithLp.toLp 2 ![1 - η * w 0, η * w 1],
              ((1 / (2 * ‖ρ₀⁻¹ • (x - x₀)‖ ^ 2)) : ℝ) • (ρ₀⁻¹ • (x - x₀))))) ∧
      (∀ (u v : ClosedD2), ∃ U ∈ 𝓝 (u, v), Set.InjOn
        (fun p : ClosedD2 × ClosedD2 =>
          g_m.extMap (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • (p.1 : Euc 2))),
            WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) U) := by
  let R : Euc 3 →L[ℝ] Euc 3 := swarmW07SphereFlipCLM u_g flip_b
  let S : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => ε_g • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hS_apply : ∀ v : Euc 2, S v = WithLp.toLp 2 ![v 0, ε_g * v 1] := fun v => by
    ext i; fin_cases i <;> simp [S]
  have hS_norm : ∀ v : Euc 2, ‖S v‖ = ‖v‖ := fun v => by
    have hsq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hS_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rcases hε_g with rfl | rfl <;> ring
    nlinarith [norm_nonneg (S v), norm_nonneg v]
  have hS_inv : ∀ v : Euc 2, S (S v) = v := fun v => by
    rw [hS_apply, hS_apply]; ext i; fin_cases i
    · simp
    · simp; rcases hε_g with rfl | rfl <;> ring
  have hR_S2 : ∀ y : SphereS2, R y.1 ∈ SphereS2 := fun y => by
    change R y.1 ∈ Metric.sphere (0 : Euc 3) 1
    rw [mem_sphere_zero_iff_norm, swarmW07SphereFlipCLM_norm, mem_sphere_zero_iff_norm.mp y.2]
  have hS_D2 : ∀ v : ClosedD2, S v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, hS_norm]; exact mem_closedBall_zero_iff.mp v.2
  -- Step 1: Normalized orientation-absorbed sphere `g_norm.extMap (y, v) = g.extMap (R (normProj y), S v)`
  let normProj : Euc 3 → Euc 3 := fun y =>
    if ‖y‖ ^ 2 ≤ 1 / 3 then 0 else Real.smoothTransition (4 * (‖y‖ ^ 2 - 1 / 2)) • (‖y‖⁻¹ • y)
  have hnp_cd : ContDiff ℝ ∞ normProj := by
    have hnsq : ContDiff ℝ ∞ (fun y : Euc 3 => ‖y‖ ^ 2) := by
      have hEq : (fun y : Euc 3 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : ‖y‖ ^ 2 < 1 / 2
    · refine (contDiffAt_const (c := (0 : Euc 3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds h] with x hx
      change ‖x‖ ^ 2 < 1 / 2 at hx
      dsimp only [normProj]
      split_ifs with h1
      · rfl
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    · push Not at h
      have hne : ∀ x : Euc 3, 1 / 3 < ‖x‖ ^ 2 → x ≠ 0 := fun x hx =>
        norm_pos_iff.mp (by nlinarith [norm_nonneg x])
      have hO : IsOpen {x : Euc 3 | 1 / 3 < ‖x‖ ^ 2} := isOpen_lt continuous_const (continuous_norm.pow 2)
      have hyO : 1 / 3 < ‖y‖ ^ 2 := by linarith
      have hf : ContDiffAt ℝ ∞ (fun x : Euc 3 => Real.smoothTransition (4 * (‖x‖ ^ 2 - 1 / 2)) • (‖x‖⁻¹ • x)) y :=
        ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq.sub contDiff_const))).contDiffAt).smul
          (((contDiffAt_norm ℝ (hne y hyO)).inv (norm_pos_iff.mpr (hne y hyO)).ne').smul contDiffAt_id)
      exact hf.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hyO) fun x hx => by
        change 1 / 3 < ‖x‖ ^ 2 at hx
        dsimp only [normProj]; simp only [not_le.mpr hx, ↓reduceIte])
  have hnp_eq : ∀ y : Euc 3, (3 / 4 : ℝ) ≤ ‖y‖ ^ 2 → normProj y = ‖y‖⁻¹ • y := fun y hy => by
    dsimp only [normProj]
    have hst : Real.smoothTransition (4 * (‖y‖ ^ 2 - 1 / 2)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [show ¬(‖y‖ ^ 2 ≤ 1 / 3) by linarith, ↓reduceIte, hst, one_smul]
  have hnp_S2 : ∀ y : SphereS2, normProj y.1 = y.1 := fun y => by
    have h1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    rw [hnp_eq y.1 (by rw [h1]; norm_num), h1, inv_one, one_smul]
  -- Step 2: Stereographic coordinate `q_st` on the open north cap `W_cap` around `u_g`
  let u_dir : Euc 3 → Euc 3 := fun y => ‖sphereReflectTo u_g y‖⁻¹ • sphereReflectTo u_g y
  let q_st : Euc 3 → Euc 2 := fun y =>
    WithLp.toLp 2 ![(u_dir y) 0 / (1 + (u_dir y) 2), (u_dir y) 1 / (1 + (u_dir y) 2)]
  let W_north : Set (Euc 3) := {y : Euc 3 | 7 / 8 < ‖y‖ ∧ 0 < (sphereReflectTo u_g y) 2}
  have hW_north_open : IsOpen W_north :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (contDiff_sphereReflectTo u_g).continuous))
  have hudir_cd : ContDiffOn ℝ ∞ u_dir W_north := fun y hy => by
    have hnr : ‖sphereReflectTo u_g y‖ = ‖y‖ := sphereReflectTo_norm u_g y
    have hne : sphereReflectTo u_g y ≠ 0 := norm_pos_iff.mp (by rw [hnr]; linarith [hy.1])
    have h1 : ContDiffAt ℝ ∞ (fun x : Euc 3 => ‖sphereReflectTo u_g x‖⁻¹) y :=
      ((contDiffAt_norm ℝ hne).comp y (contDiff_sphereReflectTo u_g).contDiffAt).inv (norm_pos_iff.mpr hne).ne'
    exact (h1.smul (contDiff_sphereReflectTo u_g).contDiffAt).contDiffWithinAt
  have hudir_norm : ∀ y ∈ W_north, ‖u_dir y‖ = 1 := fun y hy => by
    have hpos : 0 < ‖sphereReflectTo u_g y‖ := by rw [sphereReflectTo_norm]; linarith [hy.1]
    dsimp only [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hudir_zpos : ∀ y ∈ W_north, 0 < (u_dir y) 2 := fun y hy => by
    have hpos : 0 < ‖sphereReflectTo u_g y‖ := by rw [sphereReflectTo_norm]; linarith [hy.1]
    change ‖sphereReflectTo u_g y‖⁻¹ * (sphereReflectTo u_g y) 2 > 0
    exact mul_pos (inv_pos.mpr hpos) hy.2
  have hqst_cd : ContDiffOn ℝ ∞ q_st W_north := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    have hden_ne : ∀ y ∈ W_north, 1 + (u_dir y) 2 ≠ 0 := fun y hy => by linarith [hudir_zpos y hy]
    have hden_cd : ContDiffOn ℝ ∞ (fun y => 1 + (u_dir y) 2) W_north :=
      contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hudir_cd)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hudir_cd).div hden_cd hden_ne
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hudir_cd).div hden_cd hden_ne
  have hplus_qst : ∀ y ∈ W_north, sphereS2HemispherePlus (q_st y) = u_dir y := fun y hy => by
    have hu1 : (u_dir y) 0 ^ 2 + (u_dir y) 1 ^ 2 + (u_dir y) 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (u_dir y)
      rw [hudir_norm y hy, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hd : 1 + (u_dir y) 2 ≠ 0 := by linarith [hudir_zpos y hy]
    have hst : stereoDenom (q_st y) = 2 / (1 + (u_dir y) 2) := by
      unfold stereoDenom q_st
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd]
      linear_combination hu1
    ext i; fin_cases i
    · change (2 * ((u_dir y) 0 / (1 + (u_dir y) 2))) / stereoDenom (q_st y) = (u_dir y) 0
      rw [hst]; field_simp [hd]
    · change (2 * ((u_dir y) 1 / (1 + (u_dir y) 2))) / stereoDenom (q_st y) = (u_dir y) 1
      rw [hst]; field_simp [hd]
    · change (1 - ((u_dir y) 0 / (1 + (u_dir y) 2)) ^ 2 - ((u_dir y) 1 / (1 + (u_dir y) 2)) ^ 2) / stereoDenom (q_st y) = (u_dir y) 2
      rw [hst]; field_simp [hd]; linear_combination -hu1
  have hnormProj_qst : ∀ y ∈ W_north, normProj y = sphereReflectTo u_g (sphereS2HemispherePlus (q_st y)) := fun y hy => by
    rw [hplus_qst y hy]
    have hy34 : (3 / 4 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith [hy.1]
    rw [hnp_eq y hy34]
    dsimp only [u_dir]
    rw [sphereReflectTo_smul, sphereReflectTo_involutive, sphereReflectTo_norm]
  -- Step 3: Blend `g_norm` with `pipeChart` on `U_g_open = {y ∈ W_north | ‖q_st y‖ < (6/5) * ρ₀}`!
  let U_g : Set (Euc 3) := {y : Euc 3 | 7 / 8 < ‖y‖ ∧ 0 < (sphereReflectTo u_g y) 2 ∧ ‖q_st y‖ < (6 / 5 : ℝ) * ρ₀}
  have hUg_open : IsOpen U_g := by
    have hq_cont : ContinuousOn (fun y => ‖q_st y‖) W_north := hqst_cd.continuousOn.norm
    have hEq : U_g = W_north ∩ (fun y => ‖q_st y‖) ⁻¹' Set.Iio ((6 / 5 : ℝ) * ρ₀) := by ext y; simp [U_g, W_north, and_assoc]
    rw [hEq]; exact hq_cont.isOpen_inter_preimage hW_north_open isOpen_Iio
  have hUg_sub : U_g ⊆ W_north := fun _ hy => ⟨hy.1, hy.2.1⟩
  let β_g : Euc 3 → ℝ := fun y =>
    Real.smoothTransition (10 * ((11 / 10 : ℝ) - ‖q_st y‖ ^ 2 / ρ₀ ^ 2)) *
      Real.smoothTransition (16 * (‖y‖ ^ 2 - 13 / 16))
  have hβg_cd : ContDiffOn ℝ ∞ β_g W_north := by
    have hnsq_q : ContDiffOn ℝ ∞ (fun y : Euc 3 => ‖q_st y‖ ^ 2) W_north := by
      have hEq : (fun y : Euc 3 => ‖q_st y‖ ^ 2) = fun y => (q_st y) 0 ^ 2 + (q_st y) 1 ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hqst_cd).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hqst_cd).pow 2)
    have hnsq_y : ContDiff ℝ ∞ (fun y : Euc 3 => ‖y‖ ^ 2) := by
      have hEq : (fun y : Euc 3 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
    exact (Real.smoothTransition.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_const.sub (hnsq_q.div_const _)))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq_y.sub contDiff_const))).contDiffOn
  have hpipe_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.scaledEmbed := by
    intro z
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.e.symm Set.univ := by
      rw [← hpipe_tgt]; exact contMDiffOn_symm_of_mem_maximalAtlas pipeChart.e_mem_atlas
    have hEq : pipeChart.scaledEmbed = pipeChart.e.symm := by
      funext w; change pipeChart.e.symm (pipeChart.center + pipeChart.scale • w) = _
      rw [hpipe_ctr, hpipe_sc, zero_add, one_smul]
    rw [hEq]; exact h1.contMDiffAt Filter.univ_mem
  let f_in : Euc 3 × Euc 2 → M := fun p =>
    let v_bl : Euc 2 := (1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2
    pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * v_bl 0, η * v_bl 1], ρ₀⁻¹ • q_st p.1))
  let f_out : Euc 3 × Euc 2 → M := fun p => g.extMap (R (normProj p.1), S (swarmW07SqWide p.2))
  let extM : Euc 3 × Euc 2 → M := fun p => if p.1 ∈ U_g then f_in p else f_out p
  have hmatch_norm : ∀ y ∈ U_g, ∀ v : Euc 2, ‖v‖ ^ 2 ≤ 2 →
      g.extMap (R (normProj y), S v) =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * v 0, η * v 1], ρ₀⁻¹ • q_st y)) := fun y hy v hv => by
    rw [hnormProj_qst y (hUg_sub hy), swarmW07SphereFlipCLM_plus]
    have hSv : ‖S v‖ ^ 2 ≤ 2 := by rw [hS_norm]; exact hv
    rw [hmatch_bd (q_st y) (S v) hy.2.2 hSv]
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i
      · simp [hS_apply]
      · simp [hS_apply]; rcases hε_g with rfl | rfl <;> ring
    · rfl
  have hfout_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_out :=
    g.contMDiff_extMap.comp
      ((R.contDiff.comp (hnp_cd.comp contDiff_fst)).prodMk (S.contDiff.comp (swarmW07SqWide_contDiff.comp contDiff_snd))).contMDiff
  have hfin_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_in (W_north ×ˢ Set.univ) := by
    have hβ_p : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => β_g p.1) (W_north ×ˢ Set.univ) :=
      hβg_cd.comp contDiff_fst.contDiffOn fun _ h => (by exact h.1)
    have hq_p : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => q_st p.1) (W_north ×ˢ Set.univ) :=
      hqst_cd.comp contDiff_fst.contDiffOn fun _ h => (by exact h.1)
    have hvbl : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
        (1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2) (W_north ×ˢ Set.univ) :=
      ((contDiffOn_const.sub hβ_p).smul (swarmW07SqWide_contDiff.comp contDiff_snd).contDiffOn).add
        (hβ_p.smul contDiff_snd.contDiffOn)
    have hfst : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => WithLp.toLp 2 ![
        1 + η * ((1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2) 0,
        η * ((1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2) 1]) (W_north ×ˢ Set.univ) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvbl))
      · exact contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvbl)
    exact hpipe_sm.comp_contMDiffOn
      (euc4ProdCLE.symm.contDiff.comp_contDiffOn (hfst.prodMk (hq_p.const_smul ρ₀⁻¹))).contMDiffOn
  have hext_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM := fun p => by
    by_cases hp : p.1 ∈ U_g
    · refine (hfin_sm.contMDiffAt (Filter.mem_of_superset
        ((hUg_open.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩) (Set.prod_mono_left hUg_sub))).congr_of_eventuallyEq ?_
      filter_upwards [(hUg_open.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩] with q hq
      simp only [extM, hq.1, ↓reduceIte]
    · -- Outside `U_g`: find an open neighborhood of `p.1` on which `β_g = 0` whenever `q.1 ∈ U_g`!
      refine (hfout_sm p).congr_of_eventuallyEq ?_
      -- Define open set `V_out` containing `p.1` on which `y ∈ U_g → β_g y = 0`!
      have hV : ∃ V : Set (Euc 3), IsOpen V ∧ p.1 ∈ V ∧ ∀ y ∈ V, y ∈ U_g → β_g y = 0 := by
        by_cases hnorm : ‖p.1‖ ^ 2 < 13 / 16
        · refine ⟨{y : Euc 3 | ‖y‖ ^ 2 < 13 / 16}, isOpen_lt (continuous_norm.pow 2) continuous_const, hnorm, fun y hy _ => ?_⟩
          dsimp only [β_g]
          change ‖y‖ ^ 2 < 13 / 16 at hy
          have h2 : Real.smoothTransition (16 * (‖y‖ ^ 2 - 13 / 16)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [h2, mul_zero]
        · push Not at hnorm
          have h78 : 7 / 8 < ‖p.1‖ := by nlinarith [norm_nonneg p.1]
          by_cases hz : 0 < (sphereReflectTo u_g p.1) 2
          · have hpW : p.1 ∈ W_north := ⟨h78, hz⟩
            have hqge : (6 / 5 : ℝ) * ρ₀ ≤ ‖q_st p.1‖ := by
              by_contra hlt; push Not at hlt; exact hp ⟨h78, hz, hlt⟩
            have hqgt : (11 / 10 : ℝ) * ρ₀ ^ 2 < ‖q_st p.1‖ ^ 2 := by nlinarith [norm_nonneg (q_st p.1)]
            have hO : IsOpen (W_north ∩ (fun y => ‖q_st y‖ ^ 2) ⁻¹' Set.Ioi ((11 / 10 : ℝ) * ρ₀ ^ 2)) :=
              (hqst_cd.continuousOn.norm.pow 2).isOpen_inter_preimage hW_north_open isOpen_Ioi
            refine ⟨_, hO, ⟨hpW, hqgt⟩, fun y hy _ => ?_⟩
            dsimp only [β_g]
            have hdiv : (11 / 10 : ℝ) ≤ ‖q_st y‖ ^ 2 / ρ₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ₀_pos)).mpr hy.2.le
            rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
          · -- `(sphereReflectTo u_g p.1) 2 ≤ 0` while `‖p.1‖ > 7/8`: near `p.1`, `q_st y` blows up (`‖q_st y‖ ≥ 1 > (6/5)*ρ₀` since `ρ₀ ≤ 1/2`)!
            have hO : IsOpen {y : Euc 3 | 7 / 8 < ‖y‖ ∧ (sphereReflectTo u_g y) 2 < (1 / 4 : ℝ) * ‖y‖} :=
              (isOpen_lt continuous_const continuous_norm).inter
                (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (contDiff_sphereReflectTo u_g).continuous)
                  (continuous_const.mul continuous_norm))
            refine ⟨_, hO, ⟨h78, by linarith⟩, fun y hy hyUg => ?_⟩
            -- On `y ∈ U_g` with `(sphereReflectTo u_g y) 2 < 1/4 * ‖y‖`, `(u_dir y) 2 < 1/4`, so `‖q_st y‖ ^ 2 = (1 - z)/(1 + z) > 3/5 > (11/10)*(1/2)^2 ≥ (11/10)*ρ₀^2`!
            have hnr : ‖sphereReflectTo u_g y‖ = ‖y‖ := sphereReflectTo_norm u_g y
            have hu_zlt : (u_dir y) 2 < 1 / 4 := by
              change ‖sphereReflectTo u_g y‖⁻¹ * (sphereReflectTo u_g y) 2 < 1 / 4
              rw [hnr, inv_mul_lt_iff₀ (by linarith [hy.1])]; linarith [hy.2]
            have hu_zpos := hudir_zpos y (hUg_sub hyUg)
            have hu1 : (u_dir y) 0 ^ 2 + (u_dir y) 1 ^ 2 + (u_dir y) 2 ^ 2 = 1 := by
              have h := EuclideanSpace.norm_sq_eq (u_dir y)
              rw [hudir_norm y (hUg_sub hyUg), one_pow, Fin.sum_univ_three] at h
              simpa [Real.norm_eq_abs, sq_abs] using h.symm
            have hqsq : ‖q_st y‖ ^ 2 = (1 - (u_dir y) 2) / (1 + (u_dir y) 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [q_st, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              have hd : 1 + (u_dir y) 2 ≠ 0 := by linarith
              field_simp [hd]; linear_combination hu1
            have hq_big : (11 / 10 : ℝ) * ρ₀ ^ 2 ≤ ‖q_st y‖ ^ 2 := by
              rw [hqsq, le_div_iff₀ (by linarith)]
              nlinarith [hρ₀_le_half, hρ₀_pos]
            dsimp only [β_g]
            have hdiv : (11 / 10 : ℝ) ≤ ‖q_st y‖ ^ 2 / ρ₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ₀_pos)).mpr hq_big
            rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      obtain ⟨V, hV_open, hpV, hV_zero⟩ := hV
      filter_upwards [(hV_open.prod isOpen_univ).mem_nhds ⟨hpV, trivial⟩] with q hq
      dsimp only [extM]
      split_ifs with hqU
      · dsimp only [f_in, f_out]
        rw [hV_zero q.1 hq.1 hqU, sub_zero, one_smul, zero_smul, add_zero]
        exact (hmatch_norm q.1 hqU _ ((swarmW07SqWide_norm_sq_le _).trans (by norm_num))).symm
      · rfl
  -- On `{p | ‖p.2‖ ^ 2 < 3 / 2}` (an open neighborhood of `SphereS2 × ClosedD2`), `extM (y, v) = g.extMap (R (normProj y), S v)`!
  have hext_eq_near : ∀ p : Euc 3 × Euc 2, ‖p.2‖ ^ 2 < 3 / 2 → extM p = g.extMap (R (normProj p.1), S p.2) := fun p hv => by
    have hsq := swarmW07SqWide_eq_self hv.le
    dsimp only [extM]
    split_ifs with hpU
    · dsimp only [f_in]
      rw [hsq, ← add_smul, sub_add_cancel, one_smul]
      exact (hmatch_norm p.1 hpU p.2 (by linarith)).symm
    · dsimp only [f_out]; rw [hsq]
  let Φ_dom : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (⟨R p.1.1, hR_S2 p.1⟩, ⟨S p.2.1, hS_D2 p.2⟩)
  have hext_framing : ∀ (y : SphereS2) (v : ClosedD2), extM (y.1, v.1) = g.framing (Φ_dom (y, v)) := fun y v => by
    have hv : ‖v.1‖ ^ 2 < 3 / 2 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
    rw [hext_eq_near (y.1, v.1) hv, hnp_S2 y]
    exact g.extMap_eq ⟨R y.1, hR_S2 y⟩ ⟨S v.1, hS_D2 v⟩
  have hΦ_cont : Continuous Φ_dom :=
    (Continuous.subtype_mk (R.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
      (Continuous.subtype_mk (S.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hΦ_inv : ∀ p, Φ_dom (Φ_dom p) = p := fun p =>
    Prod.ext (Subtype.ext (swarmW07SphereFlipCLM_involutive u_g flip_b p.1.1)) (Subtype.ext (hS_inv p.2.1))
  let g_m : CInfFramedSphere M K := {
    framing := ⟨fun p => g.framing (Φ_dom p), g.framing.continuous.comp hΦ_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨Φ_dom p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := g.locally_injective (Φ_dom p)
      exact ⟨Φ_dom ⁻¹' U, hΦ_cont.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => by
          have := hUinj hp₁ hp₂ hEq
          rw [← hΦ_inv p₁, ← hΦ_inv p₂, this]⟩
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := hext_framing }
  -- Prove `g_m_bij` using `R` involution + stereographic transition `h`!
  have hgm_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))) := by
    intro y v
    let y' : SphereS2 := ⟨R y.1, hR_S2 y⟩
    let v' : ClosedD2 := ⟨S v.1, hS_D2 v⟩
    let h : Euc 2 → Euc 2 := fun a => swarmW07SphereCoordOf y' (R (sphereLocalParam4D y a))
    let h_inv : Euc 2 → Euc 2 := fun b => swarmW07SphereCoordOf y (R (sphereLocalParam4D y' b))
    have hh0 : h (sphereLocalCoord4D y) = sphereLocalCoord4D y' := by
      dsimp only [h]; rw [swarmW07_sphereLocalParam4D_coord]
      have : sphereLocalCoord4D y' = swarmW07SphereCoordOf y' y'.1 := by
        unfold sphereLocalCoord4D swarmW07SphereCoordOf; split_ifs <;> rfl
      rw [this]
    have hh_cd : ContDiffAt ℝ ∞ h (sphereLocalCoord4D y) := by
      have hy'_cond : (if 0 ≤ y'.1 2 then -1 < y'.1 2 else y'.1 2 < 1) := by
        split_ifs with h0 <;> linarith
      have harg : ContDiffAt ℝ ∞ (fun a => R (sphereLocalParam4D y a)) (sphereLocalCoord4D y) :=
        (R.contDiff.comp (swarmW07_sphereLocalParam4D_contDiff y)).contDiffAt
      have hval : R (sphereLocalParam4D y (sphereLocalCoord4D y)) = y'.1 := by
        rw [swarmW07_sphereLocalParam4D_coord]
      have hco : ContDiffAt ℝ ∞ (swarmW07SphereCoordOf y') (R (sphereLocalParam4D y (sphereLocalCoord4D y))) :=
        hval.symm ▸ swarmW07SphereCoordOf_contDiffAt y' y' hy'_cond
      exact hco.comp (sphereLocalCoord4D y) harg
    have hhinv_cd : ContDiffAt ℝ ∞ h_inv (sphereLocalCoord4D y') := by
      have hy_cond : (if 0 ≤ y.1 2 then -1 < y.1 2 else y.1 2 < 1) := by
        split_ifs with h0 <;> linarith
      have harg : ContDiffAt ℝ ∞ (fun b => R (sphereLocalParam4D y' b)) (sphereLocalCoord4D y') :=
        (R.contDiff.comp (swarmW07_sphereLocalParam4D_contDiff y')).contDiffAt
      have hRy' : R (sphereLocalParam4D y' (sphereLocalCoord4D y')) = y.1 := by
        rw [swarmW07_sphereLocalParam4D_coord]; exact swarmW07SphereFlipCLM_involutive u_g flip_b y.1
      have hco : ContDiffAt ℝ ∞ (swarmW07SphereCoordOf y) (R (sphereLocalParam4D y' (sphereLocalCoord4D y'))) :=
        hRy'.symm ▸ swarmW07SphereCoordOf_contDiffAt y y hy_cond
      exact hco.comp (sphereLocalCoord4D y') harg
    have hh_ev : ∀ᶠ a in 𝓝 (sphereLocalCoord4D y), sphereLocalParam4D y' (h a) = R (sphereLocalParam4D y a) := by
      have hopen : IsOpen {w : Euc 3 | if 0 ≤ y'.1 2 then -1 < w 2 else w 2 < 1} := by
        split_ifs
        · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
        · exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
      have hmem : R (sphereLocalParam4D y (sphereLocalCoord4D y)) ∈ {w : Euc 3 | if 0 ≤ y'.1 2 then -1 < w 2 else w 2 < 1} := by
        rw [swarmW07_sphereLocalParam4D_coord]; change if 0 ≤ y'.1 2 then -1 < y'.1 2 else y'.1 2 < 1; split_ifs <;> linarith
      filter_upwards [(R.continuous.comp (swarmW07_sphereLocalParam4D_contDiff y).continuous).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hmem)] with a ha
      exact swarmW07SphereCoordOf_param y' ⟨R (sphereLocalParam4D y a), by
        change R (sphereLocalParam4D y a) ∈ Metric.sphere (0 : Euc 3) 1
        rw [mem_sphere_zero_iff_norm, swarmW07SphereFlipCLM_norm]
        exact mem_sphere_zero_iff_norm.mp (swarmW07_sphereLocalParam4D_mem_S2 y a)⟩ ha
    have hcomp_id : h_inv ∘ h =ᶠ[𝓝 (sphereLocalCoord4D y)] id := by
      filter_upwards [hh_ev] with a ha
      change swarmW07SphereCoordOf y (R (sphereLocalParam4D y' (h a))) = a
      rw [ha, swarmW07SphereFlipCLM_involutive, swarmW07SphereCoordOf_left_inv]
    have hh_bij : Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y)) := by
      have hfd := fderiv_comp (sphereLocalCoord4D y) (hh0.symm ▸ hhinv_cd.differentiableAt (by simp))
        (hh_cd.differentiableAt (by simp))
      rw [hcomp_id.fderiv_eq, fderiv_id] at hfd
      have hinj : Function.Injective (fderiv ℝ h (sphereLocalCoord4D y)) := fun a₁ a₂ ha => by
        have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a₁) hfd
        have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a₂) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [h1, h2, ha]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h (euc4ToEuc2Prod z).1, S (euc4ToEuc2Prod z).2)
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)
    let z₀' : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y', v'.1)
    have hT4_z0 : T4 z₀ = z₀' := by
      dsimp only [T4, z₀, z₀']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hh0]
    have hT4_hfd : HasFDerivAt T4
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ h (sphereLocalCoord4D y)).prodMap S).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z₀ := by
      have h1 : HasFDerivAt (h ∘ Prod.fst)
          ((fderiv ℝ h (sphereLocalCoord4D y)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) := by
        have heq : (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D y := by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1' : HasFDerivAt h (fderiv ℝ h (sphereLocalCoord4D y)) (euc4ToEuc2Prod z₀).1 := by
          rw [heq]; exact (hh_cd.differentiableAt (by simp)).hasFDerivAt
        exact h1'.comp _ hasFDerivAt_fst
      have h2 : HasFDerivAt (S ∘ Prod.snd) (S.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) :=
        S.hasFDerivAt.comp _ hasFDerivAt_snd
      exact euc4ProdCLE.symm.hasFDerivAt.comp z₀ ((h1.prodMk h2).comp z₀ euc4ProdCLE.hasFDerivAt)
    have hS_bij : Function.Bijective S :=
      ⟨fun a b hab => by rw [← hS_inv a, ← hS_inv b, hab], fun w => ⟨S w, hS_inv w⟩⟩
    have hT4_bij : Function.Bijective (fderiv ℝ T4 z₀) := by
      rw [hT4_hfd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp ((hh_bij.prodMap hS_bij).comp euc4ProdCLE.bijective)
    have hev_map : sphereLocalFramedMap4D g_m y =ᶠ[𝓝 z₀] sphereLocalFramedMap4D g y' ∘ T4 := by
      have hO1 : {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} ∈ 𝓝 z₀ :=
        (isOpen_lt ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.pow 2) continuous_const).mem_nhds
          (by change ‖(euc4ToEuc2Prod z₀).2‖ ^ 2 < 3 / 2
              rw [show (euc4ToEuc2Prod z₀).2 = v.1 by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]]
              nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1])
      have hO2 : (fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' {a | sphereLocalParam4D y' (h a) = R (sphereLocalParam4D y a)} ∈ 𝓝 z₀ :=
        (continuous_fst.comp continuous_euc4ToEuc2Prod).continuousAt.preimage_mem_nhds
          (by change {a | sphereLocalParam4D y' (h a) = R (sphereLocalParam4D y a)} ∈ 𝓝 (euc4ToEuc2Prod z₀).1
              rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D y by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]]; exact hh_ev)
      filter_upwards [Filter.inter_mem hO1 hO2] with z ⟨hz1, hz2⟩
      change extM (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
        g.extMap (sphereLocalParam4D y' (euc4ToEuc2Prod (T4 z)).1, (euc4ToEuc2Prod (T4 z)).2)
      rw [hext_eq_near (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) hz1]
      have hnp_z : normProj (sphereLocalParam4D y (euc4ToEuc2Prod z).1) = sphereLocalParam4D y (euc4ToEuc2Prod z).1 :=
        hnp_S2 ⟨sphereLocalParam4D y (euc4ToEuc2Prod z).1, swarmW07_sphereLocalParam4D_mem_S2 y _⟩
      rw [hnp_z]
      dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz2]
    have hcd_g : ContDiffAt ℝ ∞ (chartAt Euc4 (g.framing (y', v')) ∘ sphereLocalFramedMap4D g y') z₀' := by
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y') :=
        g.contMDiff_extMap.comp (((swarmW07_sphereLocalParam4D_contDiff y').comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
      let c := chartAt Euc4 (g.framing (y', v'))
      have hpt : sphereLocalFramedMap4D g y' z₀' = g.framing (y', v') := by
        dsimp only [sphereLocalFramedMap4D, z₀']
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07_sphereLocalParam4D_coord]; exact g.extMap_eq y' v'
      exact contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hpt ▸ mem_chart_source _ _))).comp z₀' hsm.contMDiffAt
    have hval_eq : g_m.framing (y, v) = g.framing (y', v') := rfl
    rw [hval_eq, (hev_map.fun_comp (chartAt Euc4 (g.framing (y', v')))).fderiv_eq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (g.framing (y', v')) ∘ sphereLocalFramedMap4D g y') ∘ T4) z₀)
    rw [fderiv_comp z₀ (hT4_z0.symm ▸ hcd_g.differentiableAt (by simp)) hT4_hfd.differentiableAt, hT4_z0]
    exact (hg_bij y' v').comp hT4_bij
  refine ⟨g_m, ?_, ?_, ?_, hgm_bij, ?_, ?_⟩
  · ext m; constructor
    · rintro ⟨y, rfl⟩; exact ⟨⟨R y.1, hR_S2 y⟩, by
        change g.core ⟨R y.1, hR_S2 y⟩ = g.framing (⟨R y.1, hR_S2 y⟩, ⟨S 0, _⟩)
        have hS0 : (⟨S 0, hS_D2 ⟨0, mem_closedBall_self zero_le_one⟩⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
          Subtype.ext (map_zero S)
        rw [hS0]; rfl⟩
    · rintro ⟨y, rfl⟩; refine ⟨⟨R y.1, hR_S2 y⟩, ?_⟩
      change g.framing (⟨R (R y.1), _⟩, ⟨S 0, _⟩) = g.core y
      have hRR : (⟨R (R y.1), hR_S2 ⟨R y.1, hR_S2 y⟩⟩ : SphereS2) = y :=
        Subtype.ext (swarmW07SphereFlipCLM_involutive u_g flip_b y.1)
      have hS0 : (⟨S 0, hS_D2 ⟨0, mem_closedBall_self zero_le_one⟩⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (map_zero S)
      rw [hRR, hS0]; rfl
  · ext m; constructor
    · rintro ⟨p, rfl⟩; exact ⟨Φ_dom p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨Φ_dom p, by change g.framing (Φ_dom (Φ_dom p)) = _; rw [hΦ_inv]⟩
  · intro y v
    refine ⟨⟨R y.1, hR_S2 y⟩, ⟨S v.1, hS_D2 v⟩, ?_, fun hv => by subst hv; exact Subtype.ext (map_zero S), rfl⟩
    constructor
    · intro h
      have h1 := congrArg (fun s : SphereS2 => R s.1) h
      dsimp only at h1
      rw [swarmW07SphereFlipCLM_involutive, swarmW07SphereFlipCLM_fix_pole] at h1
      exact Subtype.ext h1
    · intro h; rw [h]; exact Subtype.ext (swarmW07SphereFlipCLM_fix_pole u_g flip_b)
  · -- Unbounded `match_dual` for ALL `w : Euc 2`!
    intro x₀ x w hx_lo hx_hi
    set u : Euc 2 := ρ₀⁻¹ • (x - x₀)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖x - x₀‖ := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu_lo : 1 / 2 ≤ ‖u‖ := by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    set z : Euc 2 := ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u
    have hz_norm : ‖z‖ ≤ 1 := by
      dsimp only [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u‖ ^ 2))]
      have hpos : 0 < ‖u‖ := by linarith
      calc 1 / (2 * ‖u‖ ^ 2) * ‖u‖ = 1 / (2 * ‖u‖) := by field_simp [hpos.ne']
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set q : Euc 2 := ρ₀ • z
    have hq_norm : ‖q‖ ≤ ρ₀ := by
      dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith
    have h4lat : (4 * (ρ₀ / 4)) • z = q := by dsimp only [q]; congr 1; ring
    have hpt_eq : sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • u) = sphereS2HemispherePlus q := by
      have h := sphereS2HemisphereMinus_eq_plus_inv false (by positivity : 0 < ρ₀ / 4) hu_ne
      simp only [flipEuc2, Bool.false_eq_true, ↓reduceIte] at h
      rw [h, ← h4lat]
    let y : Euc 3 := sphereReflectTo u_g (sphereS2HemispherePlus q)
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]; rw [sphereReflectTo_norm]
      exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere q)
    have hy_refl : sphereReflectTo u_g y = sphereS2HemispherePlus q := sphereReflectTo_involutive u_g _
    have hy_zpos : 0 < (sphereReflectTo u_g y) 2 := by
      rw [hy_refl]
      change 0 < (1 - q 0 ^ 2 - q 1 ^ 2) / stereoDenom q
      have hden : 0 < stereoDenom q := by unfold stereoDenom; linarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hqsq : q 0 ^ 2 + q 1 ^ 2 ≤ 1 / 4 := by
        have h1 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [hq_norm, hρ₀_le_half, norm_nonneg q]
      exact div_pos (by linarith) hden
    have hqst_y : q_st y = q := by
      have hud : u_dir y = sphereS2HemispherePlus q := by
        dsimp only [u_dir]; rw [hy_refl, mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere q), inv_one, one_smul]
      have hden : 0 < stereoDenom q := by unfold stereoDenom; linarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      ext i; fin_cases i <;> simp [q_st, hud, sphereS2HemispherePlus, stereoDenom] <;> (field_simp [hden.ne']; ring)
    have hy_Ug : y ∈ U_g := ⟨by rw [hy_norm]; norm_num, hy_zpos, by rw [hqst_y]; linarith⟩
    have hβ_one : β_g y = 1 := by
      dsimp only [β_g]
      have h1 : Real.smoothTransition (10 * ((11 / 10 : ℝ) - ‖q_st y‖ ^ 2 / ρ₀ ^ 2)) = 1 :=
        Real.smoothTransition.one_of_one_le (by
          rw [hqst_y]
          have : ‖q‖ ^ 2 / ρ₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hρ₀_pos)).mpr (by nlinarith [norm_nonneg q])
          linarith)
      have h2 : Real.smoothTransition (16 * (‖y‖ ^ 2 - 13 / 16)) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [hy_norm]; norm_num)
      rw [h1, h2, mul_one]
    change extM (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • u)), WithLp.toLp 2 ![-w 0, w 1]) = _
    rw [hpt_eq]
    change extM (y, WithLp.toLp 2 ![-w 0, w 1]) = _
    dsimp only [extM]; simp only [hy_Ug, ↓reduceIte]
    dsimp only [f_in]; rw [hβ_one, sub_self, zero_smul, zero_add, one_smul, hqst_y]
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i
      · simp; ring
      · simp
    · dsimp only [q]; rw [smul_smul, inv_mul_cancel₀ hρ₀_pos.ne', one_smul]
  · -- `dual_loc_inj` for `SmoothPipeTubingData`:
    exact swarmW07_dual_loc_inj_of_sphere g_m u_g hρ₀_pos

end SquashThinAndMatch

/-! ## Section 3: Regularity (`bij_fderiv`) Preservation for `swarmW04C_exists_preparedFramedPipeReplacement` -/

section RegularityOfSwarmW04C

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Even at the boundary `‖w‖ = 1` of `ClosedD2`, `fderiv ℝ swarmW04CSq w = id`! -/
theorem swarmW07_fderiv_swarmW04CSq_of_norm_le_one {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    fderiv ℝ swarmW04CSq w = ContinuousLinearMap.id ℝ (Euc 2) := by
  by_cases hlt : ‖w‖ < 1
  · have hev : swarmW04CSq =ᶠ[𝓝 w] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with v hv
      exact swarmW04C_sq_eq (mem_ball_zero_iff.mp hv).le
    rw [hev.fderiv_eq, fderiv_id]
  · have h1 : ‖w‖ = 1 := le_antisymm hw (not_lt.mp hlt)
    have hnsq_cd : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
      have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => v 0 ^ 2 + v 1 ^ 2 := by
        funext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    have ha_cd : ContDiff ℝ ∞ (fun v : Euc 2 => Real.smoothTransition (‖v‖ ^ 2 - 1)) :=
      Real.smoothTransition.contDiff.comp (hnsq_cd.sub contDiff_const)
    have hb_cd : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2 - 1) := hnsq_cd.sub contDiff_const
    have ha0 : Real.smoothTransition (‖w‖ ^ 2 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [h1]; norm_num)
    have hb0 : ‖w‖ ^ 2 - 1 = 0 := by rw [h1]; norm_num
    have hprod_hfd : HasFDerivAt (fun v : Euc 2 => Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1)) (0 : Euc 2 →L[ℝ] ℝ) w :=
      ((ha_cd.differentiable (by simp) w).hasFDerivAt.mul
        (hb_cd.differentiable (by simp) w).hasFDerivAt).congr_fderiv (by ext u; simp [hb0])
    have hrad_hfd : HasFDerivAt (fun v : Euc 2 => 1 + Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1)) (0 : Euc 2 →L[ℝ] ℝ) w :=
      hprod_hfd.const_add 1
    have hrad_val : (1 : ℝ) + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) = 1 := by rw [ha0, zero_mul, add_zero]
    have hsq_hfd : HasFDerivAt (fun v : Euc 2 => Real.sqrt (1 + Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1))) (0 : Euc 2 →L[ℝ] ℝ) w :=
      ((Real.hasDerivAt_sqrt (by rw [hrad_val]; norm_num)).comp_hasFDerivAt w hrad_hfd).congr_fderiv
        (by ext u; simp)
    have hsc_hfd : HasFDerivAt (fun v : Euc 2 => 1 / Real.sqrt (1 + Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1))) (0 : Euc 2 →L[ℝ] ℝ) w := by
      have hinv : HasFDerivAt (fun v : Euc 2 => (Real.sqrt (1 + Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1)))⁻¹)
          (0 : Euc 2 →L[ℝ] ℝ) w :=
        ((hasDerivAt_inv (by rw [hrad_val, Real.sqrt_one]; norm_num :
            Real.sqrt (1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) ≠ 0)).comp_hasFDerivAt w hsq_hfd).congr_fderiv
          (by ext u; simp)
      have hfun : (fun v : Euc 2 => (Real.sqrt (1 + Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1)))⁻¹) =
          (fun v : Euc 2 => 1 / Real.sqrt (1 + Real.smoothTransition (‖v‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1))) := by
        funext v; rw [one_div]
      rwa [hfun] at hinv
    have hsc_val : (1 : ℝ) / Real.sqrt (1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) = 1 := by
      rw [hrad_val, Real.sqrt_one, div_one]
    have htot' : HasFDerivAt swarmW04CSq (ContinuousLinearMap.id ℝ (Euc 2)) w :=
      (hsc_hfd.smul (hasFDerivAt_id w)).congr_fderiv (by ext u; simp [hsc_val])
    exact htot'.fderiv

private lemma swarmW07_exists_sphereHemisphereMinus_coord
    (u₀ : SphereS2) (flip_b : Bool) (x₀ : Euc 2) {c : ℝ} (hc : 0 < c) (x : Euc 2) :
    let ψ : Euc 2 → Euc 3 := fun u => sphereReflectTo u₀ (sphereS2HemisphereMinus (flipEuc2 flip_b (c • (u - x₀))))
    let y : SphereS2 := ⟨ψ x, sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
    ∃ h_coord : Euc 2 → Euc 2,
      ContDiffAt ℝ ∞ h_coord x ∧
      h_coord x = sphereLocalCoord4D y ∧
      Function.Bijective (fderiv ℝ h_coord x) ∧
      (∀ᶠ u in 𝓝 x, sphereLocalParam4D y (h_coord u) = ψ u) := by
  have hcr := sphereHemisphereMinus_bijective_coord u₀ flip_b x₀ hc x
  exact ⟨_, hcr.2.1, hcr.1, hcr.2.2.1, hcr.2.2.2⟩

private lemma swarmW07_scaledEmbed_bijective_fderiv
    {K : Set M} (C : SmoothChart4D M K) {w₀ : Euc4}
    (hw0_mem : w₀ ∈ Metric.ball (0 : Euc4) (C.radius / C.scale)) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀ ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀) := by
  have hsc_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed
      (Metric.ball (0 : Euc4) (C.radius / C.scale)) := by
    have hsymm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm C.e.target :=
      contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas
    have haff : ContDiff ℝ ∞ C.scaledAffine := contDiff_const.add (contDiff_id.const_smul C.scale)
    exact hsymm.comp haff.contMDiff.contMDiffOn fun w hw =>
      C.closedBall_subset_target (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball hw))
  have hsc_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed w₀ :=
    hsc_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hw0_mem)
  let c := chartAt Euc4 (C.scaledEmbed w₀)
  have hc_sc_cd : ContDiffAt ℝ ∞ (c ∘ C.scaledEmbed) w₀ := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))).comp w₀ hsc_cd
  refine ⟨hc_sc_cd, ?_⟩
  let invSc : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hsrc : C.scaledEmbed w₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball hw0_mem)))
  have hinv_cd : ContDiffAt ℝ ∞ (invSc ∘ c.symm) (c (C.scaledEmbed w₀)) := by
    have hc_inv : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (c (C.scaledEmbed w₀)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (c.symm (c (C.scaledEmbed w₀))) := by
      rw [c.left_inv (mem_chart_source _ _)]
      exact (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
    have hlin : ContDiff ℝ ∞ (fun t : Euc4 => C.scale⁻¹ • (t - C.center)) :=
      (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    exact hlin.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.mp (he_at.comp _ hc_inv))
  have hev_id : (invSc ∘ c.symm) ∘ (c ∘ C.scaledEmbed) =ᶠ[𝓝 w₀] id := by
    have hO1 := Metric.isOpen_ball.mem_nhds hw0_mem
    have hO2 := hsc_cd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [Filter.inter_mem hO1 hO2] with w ⟨hwB, hwC⟩
    change C.scale⁻¹ • (C.e (c.symm (c (C.scaledEmbed w))) - C.center) = w
    rw [c.left_inv hwC]
    have haff : C.scaledAffine w ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball hwB))
    dsimp only [SmoothChart4D.scaledEmbed]; rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hfd := fderiv_comp w₀ (hinv_cd.differentiableAt (by simp)) (hc_sc_cd.differentiableAt (by simp))
  rw [hev_id.fderiv_eq, fderiv_id] at hfd
  have hinj : Function.Injective (fderiv ℝ (c ∘ C.scaledEmbed) w₀) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hfd
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 600000 in
/-- **Regularity (`bij_fderiv`) of `swarmW04CSingleExt T`** on every point of `StandardHandle`! -/
theorem swarmW07_single_bijective_fderiv
    {K : Set M} {b : FramedDiskBoundary M K} {D : CInfFramedDisc b} {g : CInfFramedSphere M K}
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (T : SmoothPipeTubingData D g) (hη : T.η ≤ swarmW04CEtaTube) (p : StandardHandle) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (swarmW04CSingleExt T (handleToEuc4 p)) ∘ swarmW04CSingleExt T)
      (handleToEuc4 p)) := by
  let z₀ : Euc4 := handleToEuc4 p
  have hρ := T.ρ₀_pos
  have hsq_p : swarmW04CSq p.2.1 = p.2.1 := swarmW04C_sq_eq (mem_closedBall_zero_iff.mp p.2.2)
  have hsq_fd : fderiv ℝ swarmW04CSq p.2.1 = ContinuousLinearMap.id ℝ (Euc 2) :=
    swarmW07_fderiv_swarmW04CSq_of_norm_le_one (mem_closedBall_zero_iff.mp p.2.2)
  by_cases h1 : ‖(p.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀
  · -- Zone 1 (inner dual sphere): `swarmW04CSingleExt T =ᶠ[𝓝 z₀] swarmW04CDualSq T`
    have hO : IsOpen {z : Euc4 | swarmW04CRad T.x₀ z < 9 / 16 * T.ρ₀} :=
      isOpen_lt (swarmW04C_continuous_rad T.x₀) continuous_const
    have hev : swarmW04CSingleExt T =ᶠ[𝓝 z₀] swarmW04CDualSq T := by
      filter_upwards [hO.mem_nhds (by change swarmW04CRad T.x₀ (handleToEuc4 p) < 9 / 16 * T.ρ₀; rw [swarmW04C_rad_handle]; exact h1)] with z hz
      by_cases hle : swarmW04CRad T.x₀ z ≤ 1 / 2 * T.ρ₀
      · exact swarmW04C_single_of_le T hle
      · push Not at hle
        rw [swarmW04C_single_of_mid T hle (by linarith), swarmW04C_tubeSq_eq_dualSq T hle.le hz]
    have hval : swarmW04CSingleExt T z₀ = swarmW04CDualSq T z₀ := hev.self_of_nhds
    rw [hval, (hev.fun_comp (chartAt Euc4 (swarmW04CDualSq T z₀))).fderiv_eq]
    -- Apply `sphereHemisphereMinus_bijective_coord` with `flip_b = false`, `c = (2 * T.latR)⁻¹ * T.ρ₀⁻¹`!
    set c_sc : ℝ := (2 * T.latR)⁻¹ * T.ρ₀⁻¹
    have hc_pos : 0 < c_sc := mul_pos (inv_pos.mpr (by linarith [T.latR_pos])) (inv_pos.mpr hρ)
    let ψ : Euc 2 → Euc 3 := fun u => sphereReflectTo T.u₀ (sphereS2HemisphereMinus (flipEuc2 false (c_sc • (u - T.x₀))))
    let y : SphereS2 := ⟨ψ p.1.1, sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
    obtain ⟨h_coord, hh_cd, hhx, hh_bij, hh_ev⟩ :=
      swarmW07_exists_sphereHemisphereMinus_coord T.u₀ false T.x₀ hc_pos p.1.1
    let v_fl : ClosedD2 := ⟨swarmW04CFlip p.2.1, by
      rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact mem_closedBall_zero_iff.mp p.2.2⟩
    let flipCLM : Euc 2 →L[ℝ] Euc 2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    have hfl_eq : ∀ w, flipCLM w = swarmW04CFlip w := fun w => by ext i; fin_cases i <;> simp [flipCLM, swarmW04CFlip]
    have hfl_bij : Function.Bijective flipCLM := by
      have hinv : ∀ w, flipCLM (flipCLM w) = w := fun w => by ext i; fin_cases i <;> simp [flipCLM]
      exact ⟨fun a b h => by rw [← hinv a, ← hinv b, h], fun w => ⟨flipCLM w, hinv w⟩⟩
    let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h_coord (euc4ToEuc2Prod z).1, flipCLM (swarmW04CSq (euc4ToEuc2Prod z).2))
    have hT4_z0 : T4 z₀ = euc2ProdToEuc4 (sphereLocalCoord4D y, v_fl.1) := by
      dsimp only [T4, z₀]; rw [euc4ToEuc2Prod_handleToEuc4, hsq_p, hfl_eq, hhx]
    have hev_g : swarmW04CDualSq T =ᶠ[𝓝 z₀] sphereLocalFramedMap4D g y ∘ T4 := by
      have hnh : (fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' {u | sphereLocalParam4D y (h_coord u) = ψ u} ∈ 𝓝 z₀ :=
        (continuous_fst.comp continuous_euc4ToEuc2Prod).continuousAt.preimage_mem_nhds
          (by change {u | sphereLocalParam4D y (h_coord u) = ψ u} ∈ 𝓝 (euc4ToEuc2Prod z₀).1
              rw [show (euc4ToEuc2Prod z₀).1 = p.1.1 by simp [z₀, euc4ToEuc2Prod_handleToEuc4]]; exact hh_ev)
      filter_upwards [hnh] with z hz
      dsimp only [swarmW04CDualSq, sphereLocalFramedMap4D, T4, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz, hfl_eq]
      congr 1; apply Prod.ext
      · simp only [ψ, flipEuc2, c_sc, Bool.false_eq_true, ↓reduceIte, mul_smul]
      · rfl
    have hval_g : swarmW04CDualSq T z₀ = g.framing (y, v_fl) := by
      rw [hev_g.self_of_nhds]; dsimp only [Function.comp_apply, sphereLocalFramedMap4D]
      rw [hT4_z0, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07_sphereLocalParam4D_coord]; exact g.extMap_eq y v_fl
    have hT4_hfd : HasFDerivAt T4
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ h_coord p.1.1).prodMap flipCLM).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z₀ := by
      have h1 : HasFDerivAt (h_coord ∘ Prod.fst)
          ((fderiv ℝ h_coord p.1.1).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) := by
        have heq : (euc4ToEuc2Prod z₀).1 = p.1.1 := by simp [z₀, euc4ToEuc2Prod_handleToEuc4]
        have h1' : HasFDerivAt h_coord (fderiv ℝ h_coord p.1.1) (euc4ToEuc2Prod z₀).1 := by
          rw [heq]; exact (hh_cd.differentiableAt (by simp)).hasFDerivAt
        exact h1'.comp _ hasFDerivAt_fst
      have h2 : HasFDerivAt ((flipCLM ∘ swarmW04CSq) ∘ Prod.snd)
          (flipCLM.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) := by
        have heq : (euc4ToEuc2Prod z₀).2 = p.2.1 := by simp [z₀, euc4ToEuc2Prod_handleToEuc4]
        have hsq_at : HasFDerivAt swarmW04CSq (ContinuousLinearMap.id ℝ (Euc 2)) (euc4ToEuc2Prod z₀).2 := by
          rw [heq, ← hsq_fd]; exact (swarmW04C_contDiff_sq.differentiable (by simp) _).hasFDerivAt
        have hcomp := (flipCLM.hasFDerivAt.comp _ hsq_at).comp _ hasFDerivAt_snd
        simpa [ContinuousLinearMap.comp_id] using hcomp
      exact euc4ProdCLE.symm.hasFDerivAt.comp z₀ ((h1.prodMk h2).comp z₀ euc4ProdCLE.hasFDerivAt)
    have hT4_bij : Function.Bijective (fderiv ℝ T4 z₀) := by
      rw [hT4_hfd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp ((hh_bij.prodMap hfl_bij).comp euc4ProdCLE.bijective)
    have hcd_g : ContDiffAt ℝ ∞ (chartAt Euc4 (g.framing (y, v_fl)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v_fl.1)) := by
      have hparam : ContDiff ℝ ∞ (sphereLocalParam4D y) := swarmW07_sphereLocalParam4D_contDiff y
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y) :=
        g.contMDiff_extMap.comp ((hparam.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
      let c := chartAt Euc4 (g.framing (y, v_fl))
      have hpt : sphereLocalFramedMap4D g y (euc2ProdToEuc4 (sphereLocalCoord4D y, v_fl.1)) = g.framing (y, v_fl) := by
        dsimp only [sphereLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07_sphereLocalParam4D_coord]; exact g.extMap_eq y v_fl
      exact contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hpt ▸ mem_chart_source _ _))).comp _ hsm.contMDiffAt
    rw [hval_g, (hev_g.fun_comp (chartAt Euc4 (g.framing (y, v_fl)))).fderiv_eq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (g.framing (y, v_fl)) ∘ sphereLocalFramedMap4D g y) ∘ T4) z₀)
    rw [fderiv_comp z₀ (hT4_z0.symm ▸ hcd_g.differentiableAt (by simp)) hT4_hfd.differentiableAt, hT4_z0]
    exact (hg_bij y v_fl).comp hT4_bij
  · push Not at h1
    by_cases h2 : 15 / 16 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖
    · -- Zone 2 (outer disc): `swarmW04CSingleExt T =ᶠ[𝓝 z₀] swarmW04CDiscSq D`
      have hO : IsOpen {z : Euc4 | 15 / 16 * T.ρ₀ < swarmW04CRad T.x₀ z} :=
        isOpen_lt continuous_const (swarmW04C_continuous_rad T.x₀)
      have hev : swarmW04CSingleExt T =ᶠ[𝓝 z₀] swarmW04CDiscSq D := by
        filter_upwards [hO.mem_nhds (by change 15 / 16 * T.ρ₀ < swarmW04CRad T.x₀ (handleToEuc4 p); rw [swarmW04C_rad_handle]; exact h2)] with z hz
        by_cases hge : T.ρ₀ ≤ swarmW04CRad T.x₀ z
        · exact swarmW04C_single_of_ge T hge
        · push Not at hge
          rw [swarmW04C_single_of_mid T (by linarith) hge, swarmW04C_tubeSq_eq_discSq T hz hge.le]
      let Sq4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW04CSq (euc4ToEuc2Prod z).2)
      have hSq4_z0 : Sq4 z₀ = z₀ := by
        dsimp only [Sq4, z₀]; rw [euc4ToEuc2Prod_handleToEuc4, hsq_p]; rfl
      have hSq4_hfd : HasFDerivAt Sq4 (ContinuousLinearMap.id ℝ Euc4) z₀ := by
        have h1' : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) (euc4ToEuc2Prod z₀) := hasFDerivAt_fst
        have h2' : HasFDerivAt (swarmW04CSq ∘ Prod.snd) (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)) (euc4ToEuc2Prod z₀) := by
          have heq : (euc4ToEuc2Prod z₀).2 = p.2.1 := by simp [z₀, euc4ToEuc2Prod_handleToEuc4]
          have hsq_at : HasFDerivAt swarmW04CSq (ContinuousLinearMap.id ℝ (Euc 2)) (euc4ToEuc2Prod z₀).2 := by
            rw [heq, ← hsq_fd]; exact (swarmW04C_contDiff_sq.differentiable (by simp) _).hasFDerivAt
          simpa [ContinuousLinearMap.id_comp] using hsq_at.comp _ hasFDerivAt_snd
        have hcomp := euc4ProdCLE.symm.hasFDerivAt.comp z₀ ((h1'.prodMk h2').comp z₀ euc4ProdCLE.hasFDerivAt)
        have hId : (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).comp
              (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))) = ContinuousLinearMap.id ℝ Euc4 :=
          ContinuousLinearMap.ext fun z => by simp
        rwa [hId] at hcomp
      have hval : swarmW04CSingleExt T z₀ = D.extMap z₀ := by
        rw [hev.self_of_nhds]; change D.extMap (Sq4 z₀) = _; rw [hSq4_z0]
      have hcd_D : ContDiffAt ℝ ∞ (chartAt Euc4 (D.extMap z₀) ∘ D.extMap) z₀ := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp z₀ D.contMDiff_extMap.contMDiffAt
      rw [hval, (hev.fun_comp (chartAt Euc4 (D.extMap z₀))).fderiv_eq]
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.extMap z₀) ∘ D.extMap) ∘ Sq4) z₀)
      rw [fderiv_comp z₀ (hSq4_z0.symm ▸ hcd_D.differentiableAt (by simp)) hSq4_hfd.differentiableAt, hSq4_z0, hSq4_hfd.fderiv,
        ContinuousLinearMap.comp_id]
      exact hD_bij p
    · -- Zone 3 (middle tube annulus): `swarmW04CSingleExt T =ᶠ[𝓝 z₀] swarmW04CTubeSq T`
      push Not at h2
      have hO : IsOpen {z : Euc4 | 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ z ∧ swarmW04CRad T.x₀ z < T.ρ₀} :=
        (isOpen_lt continuous_const (swarmW04C_continuous_rad T.x₀)).inter
          (isOpen_lt (swarmW04C_continuous_rad T.x₀) continuous_const)
      have hpO : 1 / 2 * T.ρ₀ < swarmW04CRad T.x₀ z₀ ∧ swarmW04CRad T.x₀ z₀ < T.ρ₀ := by
        rw [swarmW04C_rad_handle]; exact ⟨by linarith, by linarith⟩
      have hev : swarmW04CSingleExt T =ᶠ[𝓝 z₀] swarmW04CTubeSq T :=
        Filter.eventually_of_mem (hO.mem_nhds hpO) fun z hz => swarmW04C_single_of_mid T hz.1 hz.2
      have hval : swarmW04CSingleExt T z₀ = swarmW04CTubeSq T z₀ := hev.self_of_nhds
      rw [hval, (hev.fun_comp (chartAt Euc4 (swarmW04CTubeSq T z₀))).fderiv_eq]
      let A4 : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀), swarmW04CSq (euc4ToEuc2Prod z).2)
      let u₀ : Euc4 := A4 z₀
      have hu0_eq : u₀ = euc2ProdToEuc4 (T.ρ₀⁻¹ • (p.1.1 - T.x₀), p.2.1) := by
        dsimp only [u₀, A4, z₀]; rw [euc4ToEuc2Prod_handleToEuc4, hsq_p]
      have hA4_hfd : HasFDerivAt A4
          ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (((T.ρ₀⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
              (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z₀ := by
        have h1' : HasFDerivAt (fun q : Euc 2 × Euc 2 => T.ρ₀⁻¹ • (q.1 - T.x₀))
            ((T.ρ₀⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))
            (euc4ToEuc2Prod z₀) :=
          (((hasFDerivAt_fst (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := euc4ToEuc2Prod z₀)).sub_const T.x₀).const_smul
            T.ρ₀⁻¹).congr_fderiv (ContinuousLinearMap.ext fun q => by simp)
        have h2' : HasFDerivAt (swarmW04CSq ∘ Prod.snd)
            ((ContinuousLinearMap.id ℝ (Euc 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))
            (euc4ToEuc2Prod z₀) := by
          have heq : (euc4ToEuc2Prod z₀).2 = p.2.1 := by simp [z₀, euc4ToEuc2Prod_handleToEuc4]
          have hsq_at : HasFDerivAt swarmW04CSq (ContinuousLinearMap.id ℝ (Euc 2)) (euc4ToEuc2Prod z₀).2 := by
            rw [heq, ← hsq_fd]; exact (swarmW04C_contDiff_sq.differentiable (by simp) _).hasFDerivAt
          exact hsq_at.comp _ hasFDerivAt_snd
        exact euc4ProdCLE.symm.hasFDerivAt.comp z₀ ((h1'.prodMk h2').comp z₀ euc4ProdCLE.hasFDerivAt)
      have hA4_bij : Function.Bijective (fderiv ℝ A4 z₀) := by
        rw [hA4_hfd.fderiv]
        have hsc : Function.Bijective (T.ρ₀⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) :=
          ⟨fun a b h => smul_right_injective (Euc 2) (inv_ne_zero hρ.ne') h,
           fun w => ⟨T.ρ₀ • w, by simp [smul_smul, mul_inv_cancel₀ hρ.ne']⟩⟩
        exact euc4ProdCLE.symm.bijective.comp ((hsc.prodMap Function.bijective_id).comp euc4ProdCLE.bijective)
      have hu0_lo : 1 / 2 < ‖(euc4ToEuc2Prod u₀).1‖ := by
        rw [hu0_eq, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW04C_norm_smul_inv hρ, lt_div_iff₀ hρ]; linarith
      have hu0_hi : ‖(euc4ToEuc2Prod u₀).1‖ < 1 := by
        rw [hu0_eq, euc4ToEuc2Prod_euc2ProdToEuc4, swarmW04C_norm_smul_inv hρ, div_lt_one hρ]; linarith
      have hu0_w : ‖(euc4ToEuc2Prod u₀).2‖ ≤ 1 := by
        rw [hu0_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
      have hm_bij : Function.Bijective (fderiv ℝ (modelFramedTube4D T.η) u₀) :=
        swarmW04C_tube_bijective T.η_pos hη hu0_lo hu0_hi (by nlinarith [hu0_w, norm_nonneg (euc4ToEuc2Prod u₀).2])
      have hm_cd : ContDiffAt ℝ ∞ (modelFramedTube4D T.η) u₀ := by
        have hsm := contDiffOn_modelFramedTube4D_local T.η
        have hOm : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1} :=
          (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
            (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
        exact hsm.contDiffAt (hOm.mem_nhds ⟨hu0_lo, hu0_hi⟩)
      -- Bijectivity of `fderiv (chartAt ∘ pipeChart.scaledEmbed) (modelFramedTube4D T.η u₀)`:
      let w₀ : Euc4 := modelFramedTube4D T.η u₀
      have hw0_mem : w₀ ∈ Metric.ball (0 : Euc4) (T.pipeChart.radius / T.pipeChart.scale) := by
        have hrad1 : 1 / 2 * T.ρ₀ ≤ swarmW04CRad T.x₀ z₀ := by
          change 1 / 2 * T.ρ₀ ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - T.x₀‖
          rw [euc4ToEuc2Prod_handleToEuc4]; linarith
        have hrad2 : swarmW04CRad T.x₀ z₀ ≤ T.ρ₀ := by
          change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - T.x₀‖ ≤ T.ρ₀
          rw [euc4ToEuc2Prod_handleToEuc4]; linarith
        exact swarmW04C_closedBall_two_subset T (swarmW04C_tubeSq_arg_mem T hrad1 hrad2)
      let c := chartAt Euc4 (T.pipeChart.scaledEmbed w₀)
      obtain ⟨hc_sc_cd, hsc_bij⟩ := swarmW07_scaledEmbed_bijective_fderiv T.pipeChart hw0_mem
      have hcomp_eq : chartAt Euc4 (swarmW04CTubeSq T z₀) ∘ swarmW04CTubeSq T =
          ((c ∘ T.pipeChart.scaledEmbed) ∘ modelFramedTube4D T.η) ∘ A4 := rfl
      rw [hcomp_eq,
        fderiv_comp z₀ ((hc_sc_cd.differentiableAt (by simp)).comp u₀ (hm_cd.differentiableAt (by simp))) hA4_hfd.differentiableAt,
        fderiv_comp u₀ (hc_sc_cd.differentiableAt (by simp)) (hm_cd.differentiableAt (by simp))]
      exact (hsc_bij.comp hm_bij).comp hA4_bij

/-- **Regularity-upgraded `swarmW04C_exists_preparedFramedPipeReplacement`**: emits a literal
`PreparedFramedPipeReplacement D D' g` together with full `bij_fderiv` on `D'` and range control! -/
theorem swarmW07_exists_preparedFramedPipeReplacement_regular
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (g : CInfFramedSphere M K)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (T : SmoothPipeTubingData D g) (hη : T.η ≤ swarmW04CEtaTube) :
    ∃ D' : CInfFramedDisc b,
      PreparedFramedPipeReplacement D D' g ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing ∧
      (∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ → D'.framing p = D.framing p) ∧
      (∀ F : Set M,
        (∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ → D.framing p ∉ F) →
        (F ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
          T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2)) →
        (∀ p : StandardHandle, ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
          g.extMap (swarmW04CSpherePt T p.1, swarmW04CFlip p.2) ∉ F) →
        Disjoint (Set.range D'.framing) F) := by
  let gU : Unit → CInfFramedSphere M K := fun _ => g
  let TU : ∀ j : Unit, SmoothPipeTubingData D (gU j) := fun _ => T
  have hdisj : SwarmW04CBallsDisjoint TU := fun j l hne => absurd (Subsingleton.elim j l) hne
  have hηU : ∀ j : Unit, (TU j).η ≤ swarmW04CEtaTube := fun _ => hη
  let D' : CInfFramedDisc b := swarmW04CMultiTube TU hdisj hηU
  have hext_eq : D'.extMap = swarmW04CSingleExt T := by
    funext z
    change swarmW04CMultiExt TU z = swarmW04CSingleExt T z
    exact swarmW04C_multi_eq_single TU () fun l hl => absurd (Subsingleton.elim l ()) hl
  refine ⟨D', ⟨T, fun p hp => swarmW04CMultiTube_framing_outside fun _ => hp,
    fun p h1 h2 => swarmW04CMultiTube_framing_tube (T := TU) () h1.le h2.le,
    fun p hp => swarmW04CMultiTube_framing_dual (T := TU) () hp⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [hext_eq]
    exact swarmW07_single_bijective_fderiv hD_bij hg_bij T hη p
  · intro y hy
    rcases swarmW04CMultiTube_range_subset (T := TU) (hdisj := hdisj) (hη := hηU) hy with (h | h) | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inl (Or.inr hj)
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inr hj
  · intro p hp
    exact swarmW04CMultiTube_framing_outside fun _ => hp
  · intro F hout hpipe hdual
    exact swarmW04CMultiTube_disjoint (T := TU) (hdisj := hdisj) (hη := hηU)
      (fun p hp => hout p (hp ())) (fun _ => hpipe) (fun _ p hp => hdual p hp)

/-- `PreparedFramedPipeReplacement D D' g` depends on `D'` ONLY through `D'.framing`! -/
theorem swarmW07_preparedFramedPipeReplacement_of_framing_eq
    {K : Set M} {b : FramedDiskBoundary M K} {D D₁ D₂ : CInfFramedDisc b} {g : CInfFramedSphere M K}
    (hP : PreparedFramedPipeReplacement D D₁ g) (hEq : D₂.framing = D₁.framing) :
    PreparedFramedPipeReplacement D D₂ g := by
  rcases hP with ⟨T, h1, h2, h3⟩
  exact ⟨T, fun p hp => by rw [hEq]; exact h1 p hp,
    fun p hlo hhi => by rw [hEq]; exact h2 p hlo hhi,
    fun p hp => by rw [hEq]; exact h3 p hp⟩

/-- Full `bij_fderiv` regularity on every point of `StandardHandle` for `swarmW04CMultiExt`! -/
theorem swarmW07_multiExt_bijective_fderiv
    {K : Set M} {b : FramedDiskBoundary M K} {D : CInfFramedDisc b}
    {J : Type} [Finite J] {g : J → CInfFramedSphere M K}
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hg_bij : ∀ j (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g j).framing (y, v)) ∘ sphereLocalFramedMap4D (g j) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (T : ∀ j, SmoothPipeTubingData D (g j)) (hdisj : SwarmW04CBallsDisjoint T)
    (hη : ∀ j, (T j).η ≤ swarmW04CEtaTube) (p : StandardHandle) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (swarmW04CMultiExt T (handleToEuc4 p)) ∘
      swarmW04CMultiExt T) (handleToEuc4 p)) := by
  let z₀ : Euc4 := handleToEuc4 p
  by_cases hex : ∃ j : J, swarmW04CRad (T j).x₀ z₀ ≤ (T j).ρ₀
  · obtain ⟨j, hj⟩ := hex
    let V : Set Euc4 := ⋂ l, {q | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ q}
    have hVo : IsOpen V := isOpen_iInter_of_finite fun l => by
      by_cases hl : l = j
      · have hEq : {q : Euc4 | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ q} = Set.univ := by ext q; simp [hl]
        rw [hEq]; exact isOpen_univ
      · have hEq : {q : Euc4 | l = j ∨ (T l).ρ₀ < swarmW04CRad (T l).x₀ q} = {q | (T l).ρ₀ < swarmW04CRad (T l).x₀ q} := by
          ext q; simp [hl]
        rw [hEq]; exact isOpen_lt continuous_const (swarmW04C_continuous_rad (T l).x₀)
    have hzV : z₀ ∈ V := mem_iInter.mpr fun l => by
      by_cases hl : l = j
      · exact Or.inl hl
      · right; by_contra hle; push Not at hle
        exact hl (swarmW04C_rad_unique hdisj hle hj)
    have hev : swarmW04CMultiExt T =ᶠ[𝓝 z₀] swarmW04CSingleExt (T j) :=
      Filter.eventually_of_mem (hVo.mem_nhds hzV) fun q hq =>
        swarmW04C_multi_eq_single T j fun l hl => ((mem_iInter.mp hq l).resolve_left hl).le
    have hval : swarmW04CMultiExt T z₀ = swarmW04CSingleExt (T j) z₀ := hev.self_of_nhds
    rw [hval, (hev.fun_comp (chartAt Euc4 (swarmW04CSingleExt (T j) z₀))).fderiv_eq]
    exact swarmW07_single_bijective_fderiv hD_bij (hg_bij j) (T j) (hη j) p
  · push Not at hex
    let V : Set Euc4 := ⋂ l, {q | (T l).ρ₀ < swarmW04CRad (T l).x₀ q}
    have hVo : IsOpen V := isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (swarmW04C_continuous_rad (T l).x₀)
    have hzV : z₀ ∈ V := mem_iInter.mpr hex
    have hev : swarmW04CMultiExt T =ᶠ[𝓝 z₀] swarmW04CDiscSq D :=
      Filter.eventually_of_mem (hVo.mem_nhds hzV) fun q hq =>
        swarmW04C_multi_eq_disc T fun l => (mem_iInter.mp hq l).le
    have hval : swarmW04CMultiExt T z₀ = D.extMap z₀ := by
      rw [hev.self_of_nhds]
      change D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1, swarmW04CSq (euc4ToEuc2Prod (handleToEuc4 p)).2)) = _
      rw [euc4ToEuc2Prod_handleToEuc4, swarmW04C_sq_eq (mem_closedBall_zero_iff.mp p.2.2)]; rfl
    rw [hval, (hev.fun_comp (chartAt Euc4 (D.extMap z₀))).fderiv_eq]
    let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW04CSq (euc4ToEuc2Prod z).2)
    have hS4_z0 : S4 z₀ = z₀ := by
      dsimp only [S4, z₀]; rw [euc4ToEuc2Prod_handleToEuc4, swarmW04C_sq_eq (mem_closedBall_zero_iff.mp p.2.2)]; rfl
    have hS4_hfd : HasFDerivAt S4 (ContinuousLinearMap.id ℝ Euc4) z₀ := by
      have hsq_at : HasFDerivAt swarmW04CSq (ContinuousLinearMap.id ℝ (Euc 2)) (euc4ToEuc2Prod z₀).2 := by
        have heq : (euc4ToEuc2Prod z₀).2 = p.2.1 := by simp [z₀, euc4ToEuc2Prod_handleToEuc4]
        rw [heq, ← swarmW07_fderiv_swarmW04CSq_of_norm_le_one (mem_closedBall_zero_iff.mp p.2.2)]
        exact (swarmW04C_contDiff_sq.differentiable (by simp) _).hasFDerivAt
      have h1 : HasFDerivAt (fun q : Euc 2 × Euc 2 => (q.1, swarmW04CSq q.2))
          (ContinuousLinearMap.id ℝ (Euc 2 × Euc 2)) (euc4ToEuc2Prod z₀) :=
        (hasFDerivAt_fst.prodMk (hsq_at.comp _ hasFDerivAt_snd)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp)
      exact (euc4ProdCLE.symm.hasFDerivAt.comp z₀ (h1.comp z₀ euc4ProdCLE.hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
          exact euc4ProdCLE.symm_apply_apply v)
    let c := chartAt Euc4 (D.extMap z₀)
    have hcD_diff : DifferentiableAt ℝ (c ∘ D.extMap) z₀ :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp z₀ D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcD_diff' : DifferentiableAt ℝ (c ∘ D.extMap) (S4 z₀) := by rw [hS4_z0]; exact hcD_diff
    have hcomp : c ∘ swarmW04CDiscSq D = (c ∘ D.extMap) ∘ S4 := rfl
    rw [hcomp, fderiv_comp z₀ hcD_diff' hS4_hfd.differentiableAt, hS4_hfd.fderiv,
      ContinuousLinearMap.comp_id, hS4_z0]
    exact hD_bij p

private lemma swarmW07_disjoint_closedBall_gap {x₁ x₂ : Euc 2} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall x₁ r₁) (Metric.closedBall x₂ r₂)) :
    r₁ + r₂ < dist x₁ x₂ := by
  by_contra hle; push Not at hle
  let t : ℝ := r₁ / (r₁ + r₂)
  have ht0 : 0 < t := div_pos hr₁ (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let p : Euc 2 := x₁ + t • (x₂ - x₁)
  have hp1 : p ∈ Metric.closedBall x₁ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [p]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, dist_comm]
    have h1 : t * dist x₁ x₂ ≤ t * (r₁ + r₂) := mul_le_mul_of_nonneg_left hle ht0.le
    rwa [show t * (r₁ + r₂) = r₁ from div_mul_cancel₀ _ (by linarith)] at h1
  have hp2 : p ∈ Metric.closedBall x₂ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hEq : p - x₂ = (t - 1) • (x₂ - x₁) := by dsimp only [p]; module
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub, ← dist_eq_norm, dist_comm]
    have h1 : (1 - t) * dist x₁ x₂ ≤ (1 - t) * (r₁ + r₂) := mul_le_mul_of_nonneg_left hle (by linarith)
    have h2 : (1 - t) * (r₁ + r₂) = r₂ := by dsimp only [t]; field_simp [(by linarith : r₁ + r₂ ≠ 0)]; ring
    linarith
  exact Set.disjoint_left.mp hdisj hp1 hp2

set_option maxHeartbeats 600000 in
/-- **Sequential `PreparedFramedPipeReplacement` Chain from Disjoint Simultaneous `SmoothPipeTubingData`**:
Given a single disc `D₀` carrying `n` pairwise-disjoint `SmoothPipeTubingData D₀ (g j)` (`hdisj`, `hη`),
constructs an **actual sequential chain** `D : ℕ → CInfFramedDisc b` such that:
- `D 0 = D₀` and `(D n).framing = (swarmW04CMultiTube T hdisj hη).framing`,
- EVERY `D m` (`m ≤ n`) has full `bij_fderiv` on `StandardHandle`,
- EVERY step `m < n` has an EXPLICIT `T_m : SmoothPipeTubingData (D m) (g ⟨m, hm⟩)` with the EXACT
  same `x₀, ρ₀, pipeChart` as `T ⟨m, hm⟩`, discharging BOTH literal
  `PreparedFramedPipeReplacement (D m) (D (m + 1)) (g ⟨m, hm⟩)` AND central-ball preservation! -/
theorem swarmW07_iterated_pipe_chain_of_disjoint
    {K : Set M} {b : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b)
    (n : ℕ) (g : Fin n → CInfFramedSphere M K)
    (hD₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) (handleToEuc4 p)))
    (hg_bij : ∀ j (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g j).framing (y, v)) ∘ sphereLocalFramedMap4D (g j) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (T : ∀ j : Fin n, SmoothPipeTubingData D₀ (g j))
    (hdisj : SwarmW04CBallsDisjoint T) (hη : ∀ j, (T j).η ≤ swarmW04CEtaTube) :
    ∃ D : ℕ → CInfFramedDisc b,
      D 0 = D₀ ∧
      (D n).framing = (swarmW04CMultiTube T hdisj hη).framing ∧
      (∀ m ≤ n, ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((D m).extMap (handleToEuc4 p)) ∘ (D m).extMap) (handleToEuc4 p))) ∧
      (∀ (m : ℕ) (hm : m < n),
        ∃ Tm : SmoothPipeTubingData (D m) (g ⟨m, hm⟩),
          Tm.x₀ = (T ⟨m, hm⟩).x₀ ∧ Tm.ρ₀ = (T ⟨m, hm⟩).ρ₀ ∧
          Tm.u₀ = (T ⟨m, hm⟩).u₀ ∧ Tm.latR = (T ⟨m, hm⟩).latR ∧
          Tm.η = (T ⟨m, hm⟩).η ∧ Tm.pipeChart = (T ⟨m, hm⟩).pipeChart ∧
          (∀ p : StandardHandle, Tm.ρ₀ ≤ ‖(p.1 : Euc 2) - Tm.x₀‖ →
            (D (m + 1)).framing p = (D m).framing p) ∧
          (∀ p : StandardHandle, 1 / 2 * Tm.ρ₀ < ‖(p.1 : Euc 2) - Tm.x₀‖ →
            ‖(p.1 : Euc 2) - Tm.x₀‖ < Tm.ρ₀ →
            (D (m + 1)).framing p = Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η
              (euc2ProdToEuc4 (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀), (p.2 : Euc 2))))) ∧
          (∀ p : StandardHandle, ‖(p.1 : Euc 2) - Tm.x₀‖ ≤ 1 / 2 * Tm.ρ₀ →
            (D (m + 1)).framing p =
              (g ⟨m, hm⟩).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
                ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀)))),
                WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))) ∧
      Set.range (D n).framing ⊆ Set.range D₀.framing ∪ ⋃ j : Fin n, ((T j).pipeChart.imgBall ∪ Set.range (g j).framing) ∧
      (∀ p : StandardHandle, (∀ j : Fin n, (T j).ρ₀ ≤ ‖(p.1 : Euc 2) - (T j).x₀‖) →
        (D n).framing p = D₀.framing p) := by
  -- For any `m : ℕ`, define the restricted multi-tube `D_seq m` using `{j : Fin n // j.1 < m}`.
  let Tsub (m : ℕ) : ∀ j : {j : Fin n // j.1 < m}, SmoothPipeTubingData D₀ (g j.1) := fun j => T j.1
  have hdisj_sub (m : ℕ) : SwarmW04CBallsDisjoint (Tsub m) := fun j l hne =>
    hdisj (fun h => hne (Subtype.ext h))
  have hη_sub (m : ℕ) : ∀ j : {j : Fin n // j.1 < m}, (Tsub m j).η ≤ swarmW04CEtaTube := fun j => hη j.1
  let D_seq (m : ℕ) : CInfFramedDisc b := swarmW04CMultiTube (Tsub m) (hdisj_sub m) (hη_sub m)
  -- Helper: positive gap between ball `m` and all earlier balls `j < m` (when `m < n`).
  have hgap : ∀ (m : ℕ) (hm : m < n), ∃ δ : ℝ, 0 < δ ∧
      ∀ (j : Fin n), j.1 < m →
        Disjoint (Metric.ball (T ⟨m, hm⟩).x₀ ((T ⟨m, hm⟩).ρ₀ + δ)) (Metric.closedBall (T j).x₀ (T j).ρ₀) := by
    intro m hm
    let S_idx : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < m
    have hpos_j : ∀ j ∈ S_idx, 0 < dist (T ⟨m, hm⟩).x₀ (T j).x₀ - (T ⟨m, hm⟩).ρ₀ - (T j).ρ₀ := by
      intro j hj
      have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
      have hne : (⟨m, hm⟩ : Fin n) ≠ j := fun h => Nat.ne_of_lt hjm (congrArg Fin.val h).symm
      have hg := swarmW07_disjoint_closedBall_gap (T ⟨m, hm⟩).ρ₀_pos (T j).ρ₀_pos (hdisj hne)
      linarith
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ j ∈ S_idx, δ ≤ dist (T ⟨m, hm⟩).x₀ (T j).x₀ - (T ⟨m, hm⟩).ρ₀ - (T j).ρ₀ := by
      by_cases hne : S_idx.Nonempty
      · let f : Fin n → ℝ := fun j => dist (T ⟨m, hm⟩).x₀ (T j).x₀ - (T ⟨m, hm⟩).ρ₀ - (T j).ρ₀
        obtain ⟨j0, hj0, hmin⟩ := S_idx.exists_min_image f hne
        exact ⟨f j0, hpos_j j0 hj0, fun j hj => hmin j hj⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun j hj => by rw [hne] at hj; exact absurd hj (Finset.notMem_empty j)⟩
    refine ⟨δ, hδ_pos, fun j hjm => Set.disjoint_left.mpr fun x hxB hxC => ?_⟩
    have hjS : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩
    have h1 : dist x (T ⟨m, hm⟩).x₀ < (T ⟨m, hm⟩).ρ₀ + δ := Metric.mem_ball.mp hxB
    have h2 : dist x (T j).x₀ ≤ (T j).ρ₀ := Metric.mem_closedBall.mp hxC
    have htri : dist (T ⟨m, hm⟩).x₀ (T j).x₀ ≤ dist (T ⟨m, hm⟩).x₀ x + dist x (T j).x₀ := dist_triangle _ _ _
    rw [dist_comm (T ⟨m, hm⟩).x₀ x] at htri
    linarith [hδ_le j hjS]
  -- Build `D_clean m` for `0 < m < n` by unsquashing `extMap` on `closedBall x_m ρ_m` via smooth `w_blend`!
  have hbuild_mid : ∀ (m : ℕ) (hm : m < n),
      ∃ Dm : CInfFramedDisc b,
        Dm.framing = (D_seq m).framing ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (Dm.extMap (handleToEuc4 p)) ∘ Dm.extMap) (handleToEuc4 p))) ∧
        (∀ x w : Euc 2, ‖x - (T ⟨m, hm⟩).x₀‖ ≤ (T ⟨m, hm⟩).ρ₀ →
          Dm.extMap (euc2ProdToEuc4 (x, w)) = D₀.extMap (euc2ProdToEuc4 (x, w))) := by
    intro m hm
    obtain ⟨δ, hδ_pos, hδ_disj⟩ := hgap m hm
    let xm : Euc 2 := (T ⟨m, hm⟩).x₀
    let ρm : ℝ := (T ⟨m, hm⟩).ρ₀
    have hρm_pos : 0 < ρm := (T ⟨m, hm⟩).ρ₀_pos
    let r1 : ℝ := ρm + δ / 2
    have hden_pos : 0 < r1 ^ 2 - ρm ^ 2 := by dsimp only [r1]; nlinarith
    let α : Euc 2 → ℝ := fun x => Real.smoothTransition (1 - (‖x - xm‖ ^ 2 - ρm ^ 2) / (r1 ^ 2 - ρm ^ 2))
    have hα_cd : ContDiff ℝ ∞ α := by
      have hnsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - xm‖ ^ 2) := by
        have hEq : (fun x : Euc 2 => ‖x - xm‖ ^ 2) = fun x => (x 0 - xm 0) ^ 2 + (x 1 - xm 1) ^ 2 := by
          funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [hEq]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
      exact Real.smoothTransition.contDiff.comp (contDiff_const.sub ((hnsq.sub contDiff_const).div_const _))
    have hα_one : ∀ x : Euc 2, ‖x - xm‖ ≤ ρm → α x = 1 := fun x hx =>
      Real.smoothTransition.one_of_one_le (by
        have h1 : ‖x - xm‖ ^ 2 - ρm ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - xm)]
        have h2 : (‖x - xm‖ ^ 2 - ρm ^ 2) / (r1 ^ 2 - ρm ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hden_pos.le
        linarith)
    have hα_zero : ∀ x : Euc 2, r1 ≤ ‖x - xm‖ → α x = 0 := fun x hx =>
      Real.smoothTransition.zero_of_nonpos (by
        have hr1_nn : 0 ≤ r1 := by dsimp only [r1]; linarith
        have h1 : r1 ^ 2 - ρm ^ 2 ≤ ‖x - xm‖ ^ 2 - ρm ^ 2 := by nlinarith [norm_nonneg (x - xm)]
        have h2 : 1 ≤ (‖x - xm‖ ^ 2 - ρm ^ 2) / (r1 ^ 2 - ρm ^ 2) := (one_le_div hden_pos).mpr h1
        linarith)
    let blend4 : Euc4 → Euc4 := fun z =>
      let x := (euc4ToEuc2Prod z).1
      let w := (euc4ToEuc2Prod z).2
      euc2ProdToEuc4 (x, (1 - α x) • swarmW04CSq w + α x • w)
    have hbl_cd : ContDiff ℝ ∞ blend4 :=
      euc4ProdCLE.symm.contDiff.comp <| (contDiff_fst.comp euc4ProdCLE.contDiff).prodMk <|
        ((contDiff_const.sub (hα_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff))).smul
          (swarmW04C_contDiff_sq.comp (contDiff_snd.comp euc4ProdCLE.contDiff))).add
        ((hα_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff))
    let extM : Euc4 → M := fun z =>
      if ‖(euc4ToEuc2Prod z).1 - xm‖ < ρm + δ then D₀.extMap (blend4 z)
      else swarmW04CMultiExt (Tsub m) z
    have hagree_ann : ∀ z : Euc4, r1 ≤ ‖(euc4ToEuc2Prod z).1 - xm‖ →
        ‖(euc4ToEuc2Prod z).1 - xm‖ < ρm + δ →
        D₀.extMap (blend4 z) = swarmW04CMultiExt (Tsub m) z := fun z hlo hhi => by
      have hbl_eq : blend4 z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW04CSq (euc4ToEuc2Prod z).2) := by
        dsimp only [blend4]; rw [hα_zero _ hlo, sub_zero, one_smul, zero_smul, add_zero]
      rw [hbl_eq]
      symm
      exact swarmW04C_multi_eq_disc (Tsub m) fun j => by
        by_contra hlt; push Not at hlt
        have hB : (euc4ToEuc2Prod z).1 ∈ Metric.ball xm (ρm + δ) := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hhi
        have hC : (euc4ToEuc2Prod z).1 ∈ Metric.closedBall (T j.1).x₀ (T j.1).ρ₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le
        exact Set.disjoint_left.mp (hδ_disj j.1 j.2) hB hC
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z => by
      by_cases h : ‖(euc4ToEuc2Prod z).1 - xm‖ < ρm + δ
      · have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - xm‖ < ρm + δ} :=
          isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
        have hev : extM =ᶠ[𝓝 z] (D₀.extMap ∘ blend4) :=
          Filter.eventually_of_mem (hO.mem_nhds h) fun q hq => by
            change ‖(euc4ToEuc2Prod q).1 - xm‖ < ρm + δ at hq
            dsimp only [extM]; simp only [hq, ↓reduceIte]; rfl
        exact ((D₀.contMDiff_extMap.comp hbl_cd.contMDiff) z).congr_of_eventuallyEq hev
      · push Not at h
        have hlt : r1 < ‖(euc4ToEuc2Prod z).1 - xm‖ := by dsimp only [r1]; linarith
        have hO : IsOpen {q : Euc4 | r1 < ‖(euc4ToEuc2Prod q).1 - xm‖} :=
          isOpen_lt continuous_const ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm
        have hev : extM =ᶠ[𝓝 z] swarmW04CMultiExt (Tsub m) :=
          Filter.eventually_of_mem (hO.mem_nhds hlt) fun q hq => by
            dsimp only [extM]; split_ifs with h1
            · exact hagree_ann q hq.le h1
            · rfl
        exact ((swarmW04C_contMDiff_multi (hdisj_sub m)) z).congr_of_eventuallyEq hev
    have hext_SH : ∀ p : StandardHandle, extM (handleToEuc4 p) = (D_seq m).framing p := fun p => by
      dsimp only [extM]
      split_ifs with h1
      · have hsq := swarmW04C_sq_eq (mem_closedBall_zero_iff.mp p.2.2)
        have hbl : blend4 (handleToEuc4 p) = handleToEuc4 p := by
          dsimp only [blend4]; rw [euc4ToEuc2Prod_handleToEuc4, hsq]
          have : (1 - α p.1.1) • p.2.1 + α p.1.1 • p.2.1 = p.2.1 := by module
          rw [this]; rfl
        rw [hbl, D₀.extMap_eq p]
        symm
        refine swarmW04CMultiTube_framing_outside (T := Tsub m) (hdisj := hdisj_sub m) (hη := hη_sub m) fun j => ?_
        by_contra hlt; push Not at hlt
        have hB : (p.1 : Euc 2) ∈ Metric.ball xm (ρm + δ) := by
          rw [Metric.mem_ball, dist_eq_norm]; rw [euc4ToEuc2Prod_handleToEuc4] at h1; exact h1
        have hC : (p.1 : Euc 2) ∈ Metric.closedBall (T j.1).x₀ (T j.1).ρ₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le
        exact Set.disjoint_left.mp (hδ_disj j.1 j.2) hB hC
      · exact (D_seq m).extMap_eq p
    have hext_bij : ∀ p : StandardHandle,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
      let z₀ : Euc4 := handleToEuc4 p
      by_cases h1 : ‖(p.1 : Euc 2) - xm‖ < ρm + δ
      · have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - xm‖ < ρm + δ} :=
          isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
        have hz0 : z₀ ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - xm‖ < ρm + δ} := by
          change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - xm‖ < ρm + δ
          rw [euc4ToEuc2Prod_handleToEuc4]; exact h1
        have hev : extM =ᶠ[𝓝 z₀] (D₀.extMap ∘ blend4) :=
          Filter.eventually_of_mem (hO.mem_nhds hz0) fun q hq => by
            change ‖(euc4ToEuc2Prod q).1 - xm‖ < ρm + δ at hq
            dsimp only [extM]; simp only [hq, ↓reduceIte]; rfl
        have hsq := swarmW04C_sq_eq (mem_closedBall_zero_iff.mp p.2.2)
        have hbl_z0 : blend4 z₀ = z₀ := by
          dsimp only [blend4, z₀]; rw [euc4ToEuc2Prod_handleToEuc4, hsq]
          have : (1 - α p.1.1) • p.2.1 + α p.1.1 • p.2.1 = p.2.1 := by module
          rw [this]; rfl
        have hval : extM z₀ = D₀.extMap z₀ := by rw [hev.self_of_nhds]; change D₀.extMap (blend4 z₀) = _; rw [hbl_z0]
        rw [hval, (hev.fun_comp (chartAt Euc4 (D₀.extMap z₀))).fderiv_eq]
        -- Derivative of `blend4` at `z₀` is `id`!
        have hbl_hfd : HasFDerivAt blend4 (ContinuousLinearMap.id ℝ Euc4) z₀ := by
          have hsq_at : HasFDerivAt swarmW04CSq (ContinuousLinearMap.id ℝ (Euc 2)) (euc4ToEuc2Prod z₀).2 := by
            have heq : (euc4ToEuc2Prod z₀).2 = p.2.1 := by simp [z₀, euc4ToEuc2Prod_handleToEuc4]
            rw [heq, ← swarmW07_fderiv_swarmW04CSq_of_norm_le_one (mem_closedBall_zero_iff.mp p.2.2)]
            exact (swarmW04C_contDiff_sq.differentiable (by simp) _).hasFDerivAt
          have hα_at : HasFDerivAt (fun q : Euc 2 × Euc 2 => α q.1)
              ((fderiv ℝ α (euc4ToEuc2Prod z₀).1).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) :=
            (hα_cd.differentiable (by simp) _).hasFDerivAt.comp _ hasFDerivAt_fst
          have ht1 := (hα_at.const_sub 1).smul (hsq_at.comp _ hasFDerivAt_snd)
          have ht2 := hα_at.smul hasFDerivAt_snd
          have h2nd : HasFDerivAt (fun q : Euc 2 × Euc 2 => (1 - α q.1) • swarmW04CSq q.2 + α q.1 • q.2)
              (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)) (euc4ToEuc2Prod z₀) := by
            refine (ht1.add ht2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
            have hsq0 : swarmW04CSq (euc4ToEuc2Prod z₀).2 = (euc4ToEuc2Prod z₀).2 := by
              rw [show (euc4ToEuc2Prod z₀).2 = p.2.1 by simp [z₀, euc4ToEuc2Prod_handleToEuc4]]; exact hsq
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.id_apply]
            change (1 - α (euc4ToEuc2Prod z₀).1) • v.2 +
                (-((fderiv ℝ α (euc4ToEuc2Prod z₀).1) v.1)) • swarmW04CSq (euc4ToEuc2Prod z₀).2 +
                (α (euc4ToEuc2Prod z₀).1 • v.2 + ((fderiv ℝ α (euc4ToEuc2Prod z₀).1) v.1) • (euc4ToEuc2Prod z₀).2) = v.2
            rw [hsq0]; module
          have hpair : HasFDerivAt (fun q : Euc 2 × Euc 2 => (q.1, (1 - α q.1) • swarmW04CSq q.2 + α q.1 • q.2))
              (ContinuousLinearMap.id ℝ (Euc 2 × Euc 2)) (euc4ToEuc2Prod z₀) :=
            (hasFDerivAt_fst.prodMk h2nd).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
          exact (euc4ProdCLE.symm.hasFDerivAt.comp z₀ (hpair.comp z₀ euc4ProdCLE.hasFDerivAt)).congr_fderiv
            (ContinuousLinearMap.ext fun v => by
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
              exact euc4ProdCLE.symm_apply_apply v)
        let c := chartAt Euc4 (D₀.extMap z₀)
        have hcD_diff : DifferentiableAt ℝ (c ∘ D₀.extMap) z₀ :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (c.open_source.mem_nhds (mem_chart_source _ _))).comp z₀ D₀.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        have hcD_diff' : DifferentiableAt ℝ (c ∘ D₀.extMap) (blend4 z₀) := by rw [hbl_z0]; exact hcD_diff
        have hcomp : c ∘ (D₀.extMap ∘ blend4) = (c ∘ D₀.extMap) ∘ blend4 := rfl
        rw [hcomp, fderiv_comp z₀ hcD_diff' hbl_hfd.differentiableAt, hbl_hfd.fderiv,
          ContinuousLinearMap.comp_id, hbl_z0]
        exact hD₀_bij p
      · push Not at h1
        have hlt : r1 < ‖(euc4ToEuc2Prod z₀).1 - xm‖ := by
          rw [show (euc4ToEuc2Prod z₀).1 = p.1.1 by simp [z₀, euc4ToEuc2Prod_handleToEuc4]]; dsimp only [r1]; linarith
        have hO : IsOpen {q : Euc4 | r1 < ‖(euc4ToEuc2Prod q).1 - xm‖} :=
          isOpen_lt continuous_const ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm
        have hev : extM =ᶠ[𝓝 z₀] swarmW04CMultiExt (Tsub m) :=
          Filter.eventually_of_mem (hO.mem_nhds hlt) fun q hq => by
            dsimp only [extM]; split_ifs with h2
            · exact hagree_ann q hq.le h2
            · rfl
        have hval : extM z₀ = swarmW04CMultiExt (Tsub m) z₀ := hev.self_of_nhds
        rw [hval, (hev.fun_comp (chartAt Euc4 (swarmW04CMultiExt (Tsub m) z₀))).fderiv_eq]
        exact swarmW07_multiExt_bijective_fderiv hD₀_bij (fun j => hg_bij j.1) (Tsub m) (hdisj_sub m) (hη_sub m) p
    let Dm : CInfFramedDisc b := {
      framing := (D_seq m).framing
      agrees_boundary := (D_seq m).agrees_boundary
      disjoint_K := (D_seq m).disjoint_K
      locally_injective := (D_seq m).locally_injective
      extMap := extM
      contMDiff_extMap := hext_sm
      extMap_eq := hext_SH }
    refine ⟨Dm, rfl, hext_bij, fun x w hx => ?_⟩
    change extM (euc2ProdToEuc4 (x, w)) = _
    dsimp only [extM]
    have hlt : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))).1 - xm‖ < ρm + δ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    simp only [hlt, ↓reduceIte]
    dsimp only [blend4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hα_one x hx, sub_self, zero_smul, zero_add, one_smul]
  choose Dmid hDmid_fr hDmid_bij hDmid_ext using hbuild_mid
  let D : ℕ → CInfFramedDisc b := fun m =>
    if m = 0 then D₀
    else if hm : m < n then Dmid m hm
    else D_seq n
  have hD_fr : ∀ m ≤ n, (D m).framing = (D_seq m).framing := by
    intro m hm
    by_cases h0 : m = 0
    · subst h0
      simp only [D, ↓reduceIte]
      ext p; symm
      exact swarmW04CMultiTube_framing_outside (T := Tsub 0) (hdisj := hdisj_sub 0) (hη := hη_sub 0)
        fun j => absurd j.2 (Nat.not_lt_zero _)
    · by_cases hlt : m < n
      · simp only [D, h0, hlt, ↓reduceIte, ↓reduceDIte]; exact hDmid_fr m hlt
      · have hmn : m = n := le_antisymm hm (not_lt.mp hlt)
        subst hmn
        simp only [D, h0, hlt, ↓reduceIte, ↓reduceDIte]
  have hDn_fr_full : (D_seq n).framing = (swarmW04CMultiTube T hdisj hη).framing := by
    ext p
    by_cases hex : ∃ j : Fin n, ‖(p.1 : Euc 2) - (T j).x₀‖ < (T j).ρ₀
    · obtain ⟨j, hj⟩ := hex
      have h1 : (D_seq n).framing p = swarmW04CSingleExt (T j) (handleToEuc4 p) := by
        rw [← (D_seq n).extMap_eq p]
        exact swarmW04C_multi_eq_single_of_le (T := Tsub n) (hdisj_sub n) (j := ⟨j, j.2⟩)
          (by rw [swarmW04C_rad_handle]; exact hj.le)
      have h2 : (swarmW04CMultiTube T hdisj hη).framing p = swarmW04CSingleExt (T j) (handleToEuc4 p) := by
        rw [← (swarmW04CMultiTube T hdisj hη).extMap_eq p]
        exact swarmW04C_multi_eq_single_of_le (T := T) hdisj (j := j)
          (by rw [swarmW04C_rad_handle]; exact hj.le)
      rw [h1, h2]
    · push Not at hex
      rw [swarmW04CMultiTube_framing_outside (T := Tsub n) (hdisj := hdisj_sub n) (hη := hη_sub n) (fun j => hex j.1),
        swarmW04CMultiTube_framing_outside (T := T) (hdisj := hdisj) (hη := hη) hex]
  refine ⟨D, by simp [D], (hD_fr n le_rfl).trans hDn_fr_full, ?_, ?_, ?_, ?_⟩
  · intro m hm p
    by_cases h0 : m = 0
    · subst h0; simp only [D, ↓reduceIte]; exact hD₀_bij p
    · by_cases hlt : m < n
      · simp only [D, h0, hlt, ↓reduceIte, ↓reduceDIte]; exact hDmid_bij m hlt p
      · have hmn : m = n := le_antisymm hm (not_lt.mp hlt)
        subst hmn; simp only [D, h0, hlt, ↓reduceIte, ↓reduceDIte]
        exact swarmW07_multiExt_bijective_fderiv hD₀_bij (fun j => hg_bij j.1) (Tsub m) (hdisj_sub m) (hη_sub m) p
  · intro m hm
    let Tj := T ⟨m, hm⟩
    have hDm_ext : ∀ x w : Euc 2, ‖x - Tj.x₀‖ ≤ Tj.ρ₀ →
        (D m).extMap (euc2ProdToEuc4 (x, w)) = D₀.extMap (euc2ProdToEuc4 (x, w)) := by
      intro x w hx
      by_cases h0 : m = 0
      · subst h0; simp [D]
      · simp only [D, h0, hm, ↓reduceIte, ↓reduceDIte]; exact hDmid_ext m hm x w hx
    let Tm : SmoothPipeTubingData (D m) (g ⟨m, hm⟩) := {
      x₀ := Tj.x₀
      ρ₀ := Tj.ρ₀
      ρ₀_pos := Tj.ρ₀_pos
      ball_in_open := Tj.ball_in_open
      u₀ := Tj.u₀
      latR := Tj.latR
      latR_pos := Tj.latR_pos
      η := Tj.η
      η_pos := Tj.η_pos
      η_small := Tj.η_small
      pipeChart := Tj.pipeChart
      pipe_scale := Tj.pipe_scale
      match_disc := fun x w hlo hhi => by rw [hDm_ext x w hhi]; exact Tj.match_disc x w hlo hhi
      match_dual := Tj.match_dual
      dual_loc_inj := Tj.dual_loc_inj }
    refine ⟨Tm, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro p hp
      rw [hD_fr (m + 1) hm, hD_fr m hm.le]
      by_cases hex : ∃ j : Fin n, j.1 < m ∧ ‖(p.1 : Euc 2) - (T j).x₀‖ < (T j).ρ₀
      · obtain ⟨j, hjm, hjp⟩ := hex
        have h1 : (D_seq (m + 1)).framing p = swarmW04CSingleExt (T j) (handleToEuc4 p) := by
          rw [← (D_seq (m + 1)).extMap_eq p]
          exact swarmW04C_multi_eq_single_of_le (T := Tsub (m + 1)) (hdisj_sub (m + 1))
            (j := ⟨j, Nat.lt_succ_of_lt hjm⟩) (by rw [swarmW04C_rad_handle]; exact hjp.le)
        have h2 : (D_seq m).framing p = swarmW04CSingleExt (T j) (handleToEuc4 p) := by
          rw [← (D_seq m).extMap_eq p]
          exact swarmW04C_multi_eq_single_of_le (T := Tsub m) (hdisj_sub m)
            (j := ⟨j, hjm⟩) (by rw [swarmW04C_rad_handle]; exact hjp.le)
        rw [h1, h2]
      · push Not at hex
        have h1 := swarmW04CMultiTube_framing_outside (T := Tsub (m + 1)) (hdisj := hdisj_sub (m + 1)) (hη := hη_sub (m + 1))
          (fun j => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hlt | heq
            · exact hex j.1 hlt
            · have hj_eq : j.1 = ⟨m, hm⟩ := Fin.ext heq
              change (T j.1).ρ₀ ≤ ‖(p.1 : Euc 2) - (T j.1).x₀‖
              rw [hj_eq]; exact hp)
        have h2 := swarmW04CMultiTube_framing_outside (T := Tsub m) (hdisj := hdisj_sub m) (hη := hη_sub m)
          (fun j => hex j.1 j.2)
        rw [h1, h2]
    · intro p hlo hhi
      rw [hD_fr (m + 1) hm]
      exact swarmW04CMultiTube_framing_tube (T := Tsub (m + 1)) (hdisj := hdisj_sub (m + 1)) (hη := hη_sub (m + 1))
        ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩ hlo.le hhi.le
    · intro p hp
      rw [hD_fr (m + 1) hm]
      exact swarmW04CMultiTube_framing_dual (T := Tsub (m + 1)) (hdisj := hdisj_sub (m + 1)) (hη := hη_sub (m + 1))
        ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩ hp
  · rw [(hD_fr n le_rfl).trans hDn_fr_full]
    intro y hy
    rcases swarmW04CMultiTube_range_subset (T := T) (hdisj := hdisj) (hη := hη) hy with (h | h) | h
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  · intro p hp
    rw [(hD_fr n le_rfl).trans hDn_fr_full]
    exact swarmW04CMultiTube_framing_outside (T := T) (hdisj := hdisj) (hη := hη) hp

set_option maxHeartbeats 600000 in
/-- **Gluing `n` Locally Aligned Discs on Pairwise-Disjoint Balls into One `C^∞` Disc**:
Combines `n` locally aligned outputs `(D_j, g_j, T_j)` of `swarmW07_disc_match_all_w` supported on
pairwise-disjoint open balls `Metric.ball (y j) (ρ_cap j)` into ONE `D_all : CInfFramedDisc b`
carrying ALL `n` pairwise-disjoint `SmoothPipeTubingData D_all (g j)` simultaneously! -/
theorem swarmW07_glue_disjoint_pipeData
    {K : Set M} {b : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b)
    (n : ℕ) (y : Fin n → Euc 2) (ρ_cap : Fin n → ℝ)
    (hdisj_cap : Pairwise fun j l : Fin n =>
      Disjoint (Metric.closedBall (y j) (ρ_cap j)) (Metric.closedBall (y l) (ρ_cap l)))
    (hD₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) (handleToEuc4 p)))
    (D_loc : Fin n → CInfFramedDisc b) (g : Fin n → CInfFramedSphere M K)
    (T_loc : ∀ j : Fin n, SmoothPipeTubingData (D_loc j) (g j))
    (hT_x0 : ∀ j, (T_loc j).x₀ = y j)
    (hT_ρ : ∀ j, (T_loc j).ρ₀ < ρ_cap j)
    (hD_core : ∀ j, (D_loc j).core = D₀.core)
    (hD_bij : ∀ j (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D_loc j).extMap (handleToEuc4 p)) ∘ (D_loc j).extMap) (handleToEuc4 p)))
    (hD_out : ∀ j, ∃ r_supp : ℝ, (T_loc j).ρ₀ < r_supp ∧ r_supp < ρ_cap j ∧
      ∀ x w : Euc 2, r_supp ≤ ‖x - y j‖ →
        (D_loc j).extMap (euc2ProdToEuc4 (x, w)) = D₀.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w)))
    (hD_rng : ∀ j, Set.range (D_loc j).framing ⊆ Set.range D₀.framing) :
    ∃ (D_all : CInfFramedDisc b) (T_all : ∀ j : Fin n, SmoothPipeTubingData D_all (g j)),
      D_all.core = D₀.core ∧
      Set.range D_all.framing ⊆ Set.range D₀.framing ∧
      (∀ p : StandardHandle, (∀ j, ρ_cap j ≤ ‖(p.1 : Euc 2) - y j‖) → D_all.framing p = D₀.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_all.extMap (handleToEuc4 p)) ∘ D_all.extMap) (handleToEuc4 p))) ∧
      SwarmW04CBallsDisjoint T_all ∧
      (∀ j, (T_all j).x₀ = (T_loc j).x₀ ∧ (T_all j).ρ₀ = (T_loc j).ρ₀ ∧
        (T_all j).u₀ = (T_loc j).u₀ ∧ (T_all j).latR = (T_loc j).latR ∧
        (T_all j).η = (T_loc j).η ∧ (T_all j).pipeChart = (T_loc j).pipeChart) := by
  choose r_supp hr_gt hr_lt hD_eq_out using hD_out
  let baseExt : Euc4 → M := fun z =>
    D₀.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2))
  have hbase_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseExt :=
    D₀.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (swarmW07SqWide_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
  let extM : Euc4 → M := fun z =>
    if h : ∃ j : Fin n, ‖(euc4ToEuc2Prod z).1 - y j‖ < ρ_cap j then (D_loc h.choose).extMap z
    else baseExt z
  have huniq : ∀ {j l : Fin n} {x : Euc 2}, ‖x - y j‖ ≤ ρ_cap j → ‖x - y l‖ ≤ ρ_cap l → j = l := by
    intro j l x hj hl
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_cap hne)
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hj))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hl))
  have hext_in : ∀ (j : Fin n) (z : Euc4), ‖(euc4ToEuc2Prod z).1 - y j‖ < ρ_cap j →
      extM z = (D_loc j).extMap z := fun j z hz => by
    dsimp only [extM]
    have hex : ∃ l : Fin n, ‖(euc4ToEuc2Prod z).1 - y l‖ < ρ_cap l := ⟨j, hz⟩
    rw [dite_eq_left hex]
    rw [huniq hex.choose_spec.le hz.le]
  have hext_out : ∀ z : Euc4, (∀ j : Fin n, r_supp j ≤ ‖(euc4ToEuc2Prod z).1 - y j‖) →
      extM z = baseExt z := fun z hz => by
    dsimp only [extM]
    by_cases hex : ∃ j : Fin n, ‖(euc4ToEuc2Prod z).1 - y j‖ < ρ_cap j
    · rw [dite_eq_left hex]
      have hEq := hD_eq_out hex.choose (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (hz hex.choose)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq
    · rw [dite_eq_right hex]
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z => by
    by_cases hex : ∃ j : Fin n, ‖(euc4ToEuc2Prod z).1 - y j‖ < ρ_cap j
    · obtain ⟨j, hj⟩ := hex
      have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y j‖ < ρ_cap j} :=
        isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
      exact ((D_loc j).contMDiff_extMap z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hj) fun q hq => hext_in j q hq)
    · push Not at hex
      let V : Set Euc4 := ⋂ j : Fin n, {q | r_supp j < ‖(euc4ToEuc2Prod q).1 - y j‖}
      have hVo : IsOpen V := isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm
      have hzV : z ∈ V := mem_iInter.mpr fun j => lt_of_lt_of_le (hr_lt j) (hex j)
      exact (hbase_sm z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVo.mem_nhds hzV) fun q hq => hext_out q fun j => (mem_iInter.mp hq j).le)
  have hfr_cont : Continuous (fun p : StandardHandle => extM (handleToEuc4 p)) :=
    hext_sm.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_subtype_val.prodMap continuous_subtype_val))
  have hbase_SH : ∀ p : StandardHandle, baseExt (handleToEuc4 p) = D₀.framing p := fun p => by
    dsimp only [baseExt]; rw [euc4ToEuc2Prod_handleToEuc4, swarmW07SqWide_eq_self (by
      have := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc 2)])]
    exact D₀.extMap_eq p
  have hext_SH_in : ∀ (j : Fin n) (p : StandardHandle), ‖(p.1 : Euc 2) - y j‖ < ρ_cap j →
      extM (handleToEuc4 p) = (D_loc j).framing p := fun j p hp => by
    rw [hext_in j _ (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp), (D_loc j).extMap_eq p]
  have hext_SH_out : ∀ p : StandardHandle, (∀ j : Fin n, r_supp j ≤ ‖(p.1 : Euc 2) - y j‖) →
      extM (handleToEuc4 p) = D₀.framing p := fun p hp => by
    rw [hext_out _ (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp), hbase_SH p]
  have hext_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    let z₀ : Euc4 := handleToEuc4 p
    by_cases hex : ∃ j : Fin n, ‖(p.1 : Euc 2) - y j‖ < ρ_cap j
    · obtain ⟨j, hj⟩ := hex
      have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y j‖ < ρ_cap j} :=
        isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
      have hz0 : z₀ ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y j‖ < ρ_cap j} := by
        change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - y j‖ < ρ_cap j
        rw [euc4ToEuc2Prod_handleToEuc4]; exact hj
      have hev : extM =ᶠ[𝓝 z₀] (D_loc j).extMap :=
        Filter.eventually_of_mem (hO.mem_nhds hz0) fun q hq => hext_in j q hq
      have hval : extM z₀ = (D_loc j).extMap z₀ := hev.self_of_nhds
      rw [hval, (hev.fun_comp (chartAt Euc4 ((D_loc j).extMap z₀))).fderiv_eq]
      exact hD_bij j p
    · push Not at hex
      let V : Set Euc4 := ⋂ j : Fin n, {q | r_supp j < ‖(euc4ToEuc2Prod q).1 - y j‖}
      have hVo : IsOpen V := isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm
      have hzV : z₀ ∈ V := mem_iInter.mpr fun j => by
        change r_supp j < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - y j‖
        rw [euc4ToEuc2Prod_handleToEuc4]
        exact lt_of_lt_of_le (hr_lt j) (hex j)
      have hW : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ ^ 2 < 3 / 2} :=
        isOpen_lt ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.pow 2) continuous_const
      have hzW : ‖(euc4ToEuc2Prod z₀).2‖ ^ 2 < 3 / 2 := by
        rw [show (euc4ToEuc2Prod z₀).2 = p.2.1 by simp [z₀, euc4ToEuc2Prod_handleToEuc4]]
        have := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc 2)]
      have hev : extM =ᶠ[𝓝 z₀] D₀.extMap :=
        Filter.eventually_of_mem ((hVo.inter hW).mem_nhds ⟨hzV, hzW⟩) fun q ⟨hqV, hqW⟩ => by
          rw [hext_out q fun j => (mem_iInter.mp hqV j).le]
          dsimp only [baseExt]; rw [swarmW07SqWide_eq_self hqW.le, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hval : extM z₀ = D₀.extMap z₀ := hev.self_of_nhds
      rw [hval, (hev.fun_comp (chartAt Euc4 (D₀.extMap z₀))).fderiv_eq]
      exact hD₀_bij p
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => extM (handleToEuc4 q)) U := by
    intro p
    by_cases hex : ∃ j : Fin n, ‖(p.1 : Euc 2) - y j‖ < ρ_cap j
    · obtain ⟨j, hj⟩ := hex
      obtain ⟨U, hU, hUinj⟩ := (D_loc j).locally_injective p
      have hO : IsOpen {q : StandardHandle | ‖(q.1 : Euc 2) - y j‖ < ρ_cap j} :=
        isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
      refine ⟨U ∩ {q | ‖(q.1 : Euc 2) - y j‖ < ρ_cap j}, Filter.inter_mem hU (hO.mem_nhds hj), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      dsimp only at hEq
      rw [hext_SH_in j q₁ hq₁.2, hext_SH_in j q₂ hq₂.2] at hEq
      exact hUinj hq₁.1 hq₂.1 hEq
    · push Not at hex
      obtain ⟨U, hU, hUinj⟩ := D₀.locally_injective p
      let V : Set StandardHandle := ⋂ j : Fin n, {q | r_supp j < ‖(q.1 : Euc 2) - y j‖}
      have hVo : IsOpen V := isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
      have hpV : p ∈ V := mem_iInter.mpr fun j => lt_of_lt_of_le (hr_lt j) (hex j)
      refine ⟨U ∩ V, Filter.inter_mem hU (hVo.mem_nhds hpV), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      dsimp only at hEq
      rw [hext_SH_out q₁ fun j => (mem_iInter.mp hq₁.2 j).le,
        hext_SH_out q₂ fun j => (mem_iInter.mp hq₂.2 j).le] at hEq
      exact hUinj hq₁.1 hq₂.1 hEq
  have hrng_sub : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ Set.range D₀.framing := by
    rintro _ ⟨p, rfl⟩
    dsimp only
    by_cases hex : ∃ j : Fin n, ‖(p.1 : Euc 2) - y j‖ < ρ_cap j
    · obtain ⟨j, hj⟩ := hex; rw [hext_SH_in j p hj]; exact hD_rng j ⟨p, rfl⟩
    · push Not at hex; rw [hext_SH_out p fun j => (hr_lt j).le.trans (hex j)]; exact ⟨p, rfl⟩
  let D_all : CInfFramedDisc b := {
    framing := ⟨fun p => extM (handleToEuc4 p), hfr_cont⟩
    agrees_boundary := fun p => by
      by_cases hex : ∃ j : Fin n, ‖(p.1.1 : Euc 2) - y j‖ < ρ_cap j
      · obtain ⟨j, hj⟩ := hex
        change extM (handleToEuc4 p.1) = b.map p
        rw [hext_SH_in j p.1 hj]; exact (D_loc j).agrees_boundary p
      · push Not at hex
        change extM (handleToEuc4 p.1) = b.map p
        rw [hext_SH_out p.1 fun j => (hr_lt j).le.trans (hex j)]; exact D₀.agrees_boundary p
    disjoint_K := D₀.disjoint_K.mono_left hrng_sub
    locally_injective := hloc_inj
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl }
  let T_all : ∀ j : Fin n, SmoothPipeTubingData D_all (g j) := fun j => {
    x₀ := (T_loc j).x₀
    ρ₀ := (T_loc j).ρ₀
    ρ₀_pos := (T_loc j).ρ₀_pos
    ball_in_open := (T_loc j).ball_in_open
    u₀ := (T_loc j).u₀
    latR := (T_loc j).latR
    latR_pos := (T_loc j).latR_pos
    η := (T_loc j).η
    η_pos := (T_loc j).η_pos
    η_small := (T_loc j).η_small
    pipeChart := (T_loc j).pipeChart
    pipe_scale := (T_loc j).pipe_scale
    match_disc := fun x w hlo hhi => by
      have hlt : ‖x - y j‖ < ρ_cap j := by rw [← hT_x0 j]; exact lt_of_le_of_lt hhi (hT_ρ j)
      change extM (euc2ProdToEuc4 (x, w)) = _
      rw [hext_in j _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hlt)]
      exact (T_loc j).match_disc x w hlo hhi
    match_dual := (T_loc j).match_dual
    dual_loc_inj := (T_loc j).dual_loc_inj }
  refine ⟨D_all, T_all, ?_, hrng_sub, ?_, hext_bij, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · ext x
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hex : ∃ j : Fin n, ‖(x : Euc 2) - y j‖ < ρ_cap j
    · obtain ⟨j, hj⟩ := hex
      change extM (handleToEuc4 p0) = D₀.core x
      have hc : (D_loc j).framing p0 = (D_loc j).core x := rfl
      rw [hext_SH_in j p0 hj, hc, hD_core j]
    · push Not at hex
      change extM (handleToEuc4 p0) = D₀.core x
      rw [hext_SH_out p0 fun j => (hr_lt j).le.trans (hex j)]; rfl
  · intro p hp
    exact hext_SH_out p fun j => (hr_lt j).le.trans (hp j)
  · intro j l hne
    refine (hdisj_cap hne).mono ?_ ?_
    · change Metric.closedBall (T_loc j).x₀ (T_loc j).ρ₀ ⊆ Metric.closedBall (y j) (ρ_cap j)
      rw [hT_x0 j]; exact Metric.closedBall_subset_closedBall (hT_ρ j).le
    · change Metric.closedBall (T_loc l).x₀ (T_loc l).ρ₀ ⊆ Metric.closedBall (y l) (ρ_cap l)
      rw [hT_x0 l]; exact Metric.closedBall_subset_closedBall (hT_ρ l).le

end RegularityOfSwarmW04C

/-! ## Section 4: Turnkey Guiding-Arc `SmoothPipeTubingData` & `PreparedFramedPipeReplacement` -/

section GuidingArcPreparedPipe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW07_isCompact_rect2D (a b c : ℝ) :
    IsCompact {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} := by
  have hEq : {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc a b else Set.Icc (-c) c) := by
    ext u; constructor
    · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
      fin_cases i
      · simpa using hu.1
      · simpa [abs_le] using hu.2
    · rintro ⟨f, hf, rfl⟩
      exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
  rw [hEq]
  refine (isCompact_univ_pi fun i => ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  fin_cases i <;> exact isCompact_Icc

private lemma swarmW07_isOpen_pipeBox (a b r : ℝ) :
    IsOpen {z : Euc4 | -a < z 0 ∧ z 0 < 1 + a ∧ |z 1| < b ∧ ‖(euc4ToEuc2Prod z).2‖ < r} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)))

private lemma swarmW07_manifoldTransverseSign4D_congr_nhds
    (orient : SmoothOrientation4D M)
    {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  have hx : α₁ x = α₂ x := hα.eq_of_nhds
  rw [hx]
  unfold transverseSign
  have hfd1 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  have hfd2 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₂) y :=
    (hβ.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap, hfd1, hfd2]
  rfl

private lemma swarmW07_exists_gl2PosPath_single {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    ∃ P : ℝ → Euc 2 → Euc 2,
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => P p.1 p.2) ∧
      (∀ t, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, P t v = L v) ∧
      (∀ t ≤ 0, ∀ v, P t v = v) ∧
      (∀ t ≥ 1, ∀ v, P t v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]) ∧
      (∀ t, Function.Bijective (P t)) :=
  ⟨gl2PosPath a b c d, gl2PosPath_contDiff a b c d, gl2PosPath_linear a b c d,
    fun _ ht v => gl2PosPath_zero_of_nonpos a b c d ht v,
    fun _ ht v => gl2PosPath_one_of_one_le hdet ht v,
    gl2PosPath_bijective hdet⟩

private lemma swarmW07_exists_gl2PosPath_between
    {L₀ L₁ : Euc 2 →L[ℝ] Euc 2} {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ}
    (hdet₀ : 0 < a₀ * d₀ - b₀ * c₀) (hdet₁ : 0 < a₁ * d₁ - b₁ * c₁)
    (hL₀ : ∀ v, L₀ v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1])
    (hL₁ : ∀ v, L₁ v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1]) :
    ∃ P_b : ℝ → Euc 2 → Euc 2,
      ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => P_b q.1 q.2) ∧
      (∀ t, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, P_b t v = L v) ∧
      (∀ t ≤ 0, ∀ v, P_b t v = L₀ v) ∧
      (∀ t ≥ 1, ∀ v, P_b t v = L₁ v) ∧
      (∀ t, Function.Bijective (P_b t)) := by
  obtain ⟨P₀, hP₀_cd, hP₀_lin, hP₀_0, hP₀_1, hP₀_bij⟩ := swarmW07_exists_gl2PosPath_single hdet₀
  obtain ⟨P₁, hP₁_cd, hP₁_lin, hP₁_0, hP₁_1, hP₁_bij⟩ := swarmW07_exists_gl2PosPath_single hdet₁
  refine ⟨fun t v => P₀ (1 - 2 * t) (P₁ (2 * t - 1) v), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => 1 - 2 * q.1) := contDiff_const.sub (contDiff_const.mul contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => 2 * q.1 - 1) := (contDiff_const.mul contDiff_fst).sub contDiff_const
    exact hP₀_cd.comp (h1.prodMk (hP₁_cd.comp (h2.prodMk contDiff_snd)))
  · intro t
    obtain ⟨L0, hL0⟩ := hP₀_lin (1 - 2 * t)
    obtain ⟨L1, hL1⟩ := hP₁_lin (2 * t - 1)
    exact ⟨L0.comp L1, fun v => by dsimp only; rw [hL1, hL0]; rfl⟩
  · intro t ht v
    dsimp only; rw [hP₁_0 (2 * t - 1) (by linarith only [ht]), hP₀_1 (1 - 2 * t) (by linarith only [ht]), hL₀ v]
  · intro t ht v
    dsimp only; rw [hP₁_1 (2 * t - 1) (by linarith only [ht]), hP₀_0 (1 - 2 * t) (by linarith only [ht]), hL₁ v]
  · intro t
    exact (hP₀_bij (1 - 2 * t)).comp (hP₁_bij (2 * t - 1))

set_option maxHeartbeats 1600000 in
/-- **Turnkey Guiding-Arc `SmoothPipeTubingData` Builder**:
Upgrades the local guiding-arc straightening and framing-alignment pipeline of
`BKKPR15_16GlobalProp16Unconditional4D.lean` through Sections 1–2 (`swarmW07_pipeChart_of_openBox`,
`swarmW07_disc_match_all_w`, `swarmW07_sphere_absorb_and_match_all_w`) to emit:
- locally aligned `D_m : CInfFramedDisc b_D` (`D_m.core = D.core`, `bij_fderiv`, unchanged outside `r_supp < ρ_cap`),
- orientation-absorbed `g_m : CInfFramedSphere M K` (`Set.range g_m.core = Set.range g.core`, `Set.range g_m.framing = Set.range g.framing`, `bij_fderiv`),
- **literal** `T : SmoothPipeTubingData D_m g_m` with `T.x₀ = y_D`, `T.ρ₀ < r_supp < ρ_cap`, `T.u₀ = u_g`,
  `T.η ≤ swarmW04CEtaTube`, `T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ ball 0 r_out))`
  avoiding `C_avoid` and isolating `F.core` inside `PlaneA`! -/
theorem swarmW07_exists_pipeData_along_arc
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D x_start ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid) (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_supp r_out : ℝ) (K_arc : Set (Euc 2)),
      T.x₀ = y_D ∧ T.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T.u₀ = u_g ∧ T.latR = T.ρ₀ / 4 ∧
      T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range D_m.framing ⊆ Set.range D.framing ∧
      D_m.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ x w : Euc 2, r_supp ≤ ‖x - y_D‖ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      Set.range g_m.core = Set.range g.core ∧
      (∀ y : SphereS2, ∃ y' : SphereS2, (y' = u_g ↔ y = u_g) ∧ g_m.core y = g.core y') ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      IsCompact K_arc ∧ K_arc ⊆ OpenD2 \ Z ∧ x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
        Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
          T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2)) := by
  -- Step 1: Guiding arc `Φ_arc` on `F`
  obtain ⟨Φ_arc, Φ_arc_inv, δ_s_raw, r_t_raw, hδ_s_raw, hr_t_raw, hΦa_cd, hΦainv_cd, hΦa_linv, hΦa_rinv, hΦa_0, hΦa_1, hΦa_rect_raw⟩ :=
    exists_poly_guiding_arc_in_openD2 hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z
  set δ_s : ℝ := δ_s_raw / 2
  set r_t : ℝ := r_t_raw / 2
  have hδ_s : 0 < δ_s := by positivity
  have hr_t : 0 < r_t := by positivity
  have hδ_half : δ_s = δ_s_raw / 2 := rfl
  have hr_half : r_t = r_t_raw / 2 := rfl
  have hΦa_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) → |u 1| ≤ r_t → Φ_arc u ∈ OpenD2 ∧ Φ_arc u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect_raw u ⟨by linarith only [hu0.1, hδ_half, hδ_s_raw], by linarith only [hu0.2, hδ_half, hδ_s_raw]⟩ (by linarith only [hu1, hr_half, hr_t_raw])
  have hΦa_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ Φ_arc u) := fun u => by
    have hcomp : Φ_arc_inv ∘ Φ_arc = id := funext hΦa_linv
    have hc := fderiv_comp u (hΦainv_cd.differentiable (by simp) _) (hΦa_cd.differentiable (by simp) _)
    rw [hcomp, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Φ_arc u).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
      have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hv' : fderiv ℝ Φ_arc u v₁ = fderiv ℝ Φ_arc u v₂ := hv
      rw [h1, h2, hv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 2: Local chart `e_D` of `D.extMap` around `(y_D, 0)`
  obtain ⟨r_D, e_D, hr_D_pos, _, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D hD_bij hy_D
  -- Step 3: Pick `flip_t` so `D_v (e_D (F.core (Φ_arc (flip_t v)))).2 |_0` has `det > 0`
  have h0_euc2 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  have hΦa_0' : Φ_arc 0 = x_start := by rw [← h0_euc2]; exact hΦa_0
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
    F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hFD_tr_arc : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_arc) (discCoreMap4D D) 0 y_D ≠ 0 := by
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x_start) ∘ discCoreMap4D F) x_start := by
      let c := chartAt Euc4 (discCoreMap4D F x_start)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp x_start hF_core_sm.contMDiffAt)).differentiableAt (by simp)
    have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D)
      (h := Φ_arc) (x := 0) (y := y_D) (hΦa_0' ▸ hF_diff) (hΦa_cd.differentiable (by simp) 0)
      (det_ne_zero_of_bijective_euc2 (hΦa_bij 0))
    rw [hcomp, hΦa_0', manifoldTransverseSign4D_swap orient hDF_eq]
    intro h0; apply hDF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hFa_mem_eD : discCoreMap4D F (Φ_arc 0) ∈ e_D.source := by
    rw [hΦa_0', ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  have hD_horiz_eD : ∀ᶠ a in 𝓝 y_D, e_D (discCoreMap4D D a) = euc2ProdToEuc4 (a, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_D_pos)] with a ha
    exact (heD_inv a 0 (by rwa [Metric.mem_ball, dist_eq_norm] at ha) (by simpa using hr_D_pos)).2
  have hFa_eD_cd : ContDiffAt ℝ ∞ (e_D ∘ (discCoreMap4D F ∘ Φ_arc)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heD_max).contMDiffAt (e_D.open_source.mem_nhds hFa_mem_eD)).comp 0
        (hF_core_sm.comp hΦa_cd.contMDiff).contMDiffAt
  have hL_D_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc v)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_D heD_max
      (by rw [hΦa_0']; exact hDF_eq.symm) hFa_mem_eD hD_horiz_eD hFa_eD_cd
      (hF_core_sm.continuous.comp hΦa_cd.continuous).continuousAt hD_core_sm.continuous.continuousAt hFD_tr_arc
  obtain ⟨flip_t, a_D, b_D, c_D, d_D, hdet_D, hLD_mat⟩ := exists_flip_pos_det_2d _ hL_D_bij
  let Φ_fl : Euc 2 → Euc 2 := Φ_arc ∘ flipEuc2 flip_t
  let Φ_fl_inv : Euc 2 → Euc 2 := flipEuc2 flip_t ∘ Φ_arc_inv
  have hΦfl_cd : ContDiff ℝ ∞ Φ_fl := hΦa_cd.comp (flipEuc2_contDiff flip_t)
  have hΦfl_linv : ∀ u, Φ_fl_inv (Φ_fl u) = u := fun u => by
    dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [hΦa_linv, flipEuc2_involutive]
  have hΦfl_bij : ∀ u, Function.Bijective (fderiv ℝ Φ_fl u) := fun u => by
    have hc := fderiv_comp u (hΦa_cd.differentiable (by simp) _) ((flipEuc2_contDiff flip_t).differentiable (by simp) _)
    rw [hc, show fderiv ℝ (flipEuc2 flip_t) u = (flipEuc2CLE flip_t : Euc 2 →L[ℝ] Euc 2) from
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    exact (hΦa_bij _).comp (flipEuc2CLE flip_t).bijective
  have hΦfl_0 : Φ_fl 0 = x_start := by dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_zero, hΦa_0']
  have hΦfl_1 : Φ_fl (WithLp.toLp 2 ![1, 0]) = x_end := by
    dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_e0]; exact hΦa_1
  have hΦfl_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) → |u 1| ≤ r_t → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect (flipEuc2 flip_t u) (by rwa [flipEuc2_apply0]) (by rwa [flipEuc2_abs1])
  -- Step 4: Build `e_box_raw`, pick `flip_F` for `α₀`, build `Ξ₀_fl` & `e_box`, pick `flip_b` for `α₁`
  let R_arc : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s) (1 + δ_s) ∧ |u 1| ≤ r_t}
  let K_arc : Set (Euc 2) := Φ_fl '' R_arc
  let R_outer : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) ∧ |u 1| ≤ r_t_raw}
  let K_outer : Set (Euc 2) := Φ_fl '' R_outer
  have hK_outer_cpt : IsCompact K_outer := (swarmW07_isCompact_rect2D _ _ _).image hΦfl_cd.continuous
  have hK_outer_sub : K_outer ⊆ OpenD2 \ Z := by
    rintro _ ⟨u, hu, rfl⟩
    exact hΦa_rect_raw (flipEuc2 flip_t u) (by rw [flipEuc2_apply0]; exact hu.1) (by rw [flipEuc2_abs1]; exact hu.2)
  have hK_arc_cpt : IsCompact K_arc := (swarmW07_isCompact_rect2D _ _ _).image hΦfl_cd.continuous
  have hK_arc_sub_outer : K_arc ⊆ K_outer := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw]⟩, by linarith only [hu.2, hr_half, hr_t_raw]⟩, rfl⟩
  have hK_arc_sub : K_arc ⊆ OpenD2 \ Z := hK_arc_sub_outer.trans hK_outer_sub
  obtain ⟨r_v0_raw, hr_v0_raw_pos, hr_v0_raw_le_half, hr_v0_outer_inj_raw⟩ :=
    disc_extMap_injOn_compact_core_nbhd F hK_outer_cpt (fun x hx => (hK_outer_sub hx).1)
      (fun x₁ hx₁ x₂ hx₂ hEq => hF_arc_inj x₁ x₂ (hK_outer_sub hx₁) (hK_outer_sub hx₂) hEq)
  have hr_v0_outer_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      have h := hr_v0_outer_inj_raw p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2
        (mem_ball_zero_iff.mp hp₁.2) (mem_ball_zero_iff.mp hp₂.2) hEq
      exact Prod.ext h.1 h.2
  have hr_v0_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    hr_v0_outer_inj.mono (Set.prod_mono_left hK_arc_sub_outer)
  set r_v0 : ℝ := min r_v0_raw r_tube_max
  have hr_v0_pos : 0 < r_v0 := lt_min hr_v0_raw_pos hr_tube_max
  have hr_v0_lt1 : r_v0 < 1 := lt_of_le_of_lt ((min_le_left _ _).trans hr_v0_raw_le_half) (by norm_num)
  let U_box_euc4 : Set Euc4 := {z : Euc4 | -δ_s < z 0 ∧ z 0 < 1 + δ_s ∧ |z 1| < r_t ∧ ‖(euc4ToEuc2Prod z).2‖ < r_v0}
  have hU_box_open : IsOpen U_box_euc4 := swarmW07_isOpen_pipeBox δ_s r_t r_v0
  have hbuild_box : ∀ fb : Bool,
      let Ξ : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2))
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        e.source = Ξ '' U_box_euc4 ∧ e.target = U_box_euc4 ∧
        (∀ z ∈ U_box_euc4, e.symm z = Ξ z) ∧ (∀ z ∈ U_box_euc4, e (Ξ z) = z) := by
    intro fb Ξ
    let T_box : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2)
    have hT_cd : ContDiff ℝ ∞ T_box :=
      euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff fb).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hΞ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ := F.contMDiff_extMap.comp hT_cd.contMDiff
    have hΞ_inj : Set.InjOn Ξ U_box_euc4 := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1_mem : (Φ_fl (euc4ToEuc2Prod z₁).1, flipEuc2 fb (euc4ToEuc2Prod z₁).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₁).1, ⟨⟨hz₁.1.le, hz₁.2.1.le⟩, hz₁.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₁.2.2.2.trans_le (min_le_left _ _)⟩
      have h2_mem : (Φ_fl (euc4ToEuc2Prod z₂).1, flipEuc2 fb (euc4ToEuc2Prod z₂).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₂).1, ⟨⟨hz₂.1.le, hz₂.2.1.le⟩, hz₂.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₂.2.2.2.trans_le (min_le_left _ _)⟩
      have hp_eq := hr_v0_inj h1_mem h2_mem hEq
      have ha_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg Φ_fl_inv (congrArg Prod.fst hp_eq); rwa [hΦfl_linv, hΦfl_linv] at this
      have hb_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (flipEuc2 fb) (congrArg Prod.snd hp_eq); rwa [flipEuc2_involutive, flipEuc2_involutive] at this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext ha_eq hb_eq)
    have hΞ_bij : ∀ z ∈ U_box_euc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ξ z) ∘ Ξ) z) := by
      intro z hz
      have h1_open : Φ_fl (euc4ToEuc2Prod z).1 ∈ OpenD2 := (hΦfl_rect _ ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.1.le).1
      have h2_cl : flipEuc2 fb (euc4ToEuc2Prod z).2 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hz.2.2.2.trans hr_v0_lt1).le
      let q : StandardHandle := (⟨Φ_fl (euc4ToEuc2Prod z).1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 fb (euc4ToEuc2Prod z).2, h2_cl⟩)
      have hTz : T_box z = handleToEuc4 q := rfl
      let c := chartAt Euc4 (Ξ z)
      have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_box z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp (T_box z) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hchain : fderiv ℝ (c ∘ Ξ) z = (fderiv ℝ (c ∘ F.extMap) (T_box z)).comp (fderiv ℝ T_box z) :=
        fderiv_comp z hF_diff (hT_cd.differentiable (by simp) z)
      rw [hchain]
      have hT_hfd : HasFDerivAt T_box
          ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).prodMap (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2)).comp
              (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z := by
        have hd1 : HasFDerivAt (Φ_fl ∘ Prod.fst)
            ((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z) :=
          (hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_fst
        have hd2 : HasFDerivAt ((flipEuc2CLE fb : Euc 2 → Euc 2) ∘ Prod.snd)
            ((flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z) :=
          (flipEuc2CLE fb).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_snd
        exact euc4ProdCLE.symm.hasFDerivAt.comp z ((hd1.prodMk hd2).comp z euc4ProdCLE.hasFDerivAt)
      have hT_bij : Function.Bijective (fderiv ℝ T_box z) := by
        rw [hT_hfd.fderiv]
        exact euc4ProdCLE.symm.bijective.comp (((hΦfl_bij _).prodMap (flipEuc2CLE fb).bijective).comp euc4ProdCLE.bijective)
      exact (by rw [hTz]; exact hF_bij q : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_box z))).comp hT_bij
    exact openPartialHomeomorph_of_injOn_bijective_fderiv hU_box_open hΞ_sm.contMDiffOn hΞ_inj hΞ_bij
  obtain ⟨e_box_raw, hebr_max, hebr_src, _, _, hebr_left⟩ := hbuild_box false
  have h0_in_box : (0 : Euc4) ∈ U_box_euc4 := by
    refine ⟨by change -δ_s < 0; linarith, by change (0 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [h02, norm_zero]; exact hr_v0_pos
  have h1_in_box : euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0) ∈ U_box_euc4 := by
    refine ⟨by change -δ_s < 1; linarith, by change (1 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos
  have hDF_tr_fl : manifoldTransverseSign4D orient (fun w : Euc 2 => discCoreMap4D D (y_D + w)) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0 := by
    have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D y_D) ∘ discCoreMap4D D) y_D := by
      let c := chartAt Euc4 (discCoreMap4D D y_D)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp y_D hD_core_sm.contMDiffAt)).differentiableAt (by simp)
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x_start) ∘ discCoreMap4D F) x_start := by
      let c := chartAt Euc4 (discCoreMap4D F x_start)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp x_start hF_core_sm.contMDiffAt)).differentiableAt (by simp)
    have htr1 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D) 0 y_D ≠ 0 := by
      have hc := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D)
        (h := Φ_fl) (x := 0) (y := y_D) (hΦfl_0 ▸ hF_diff) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0))
      rw [hc, hΦfl_0, manifoldTransverseSign4D_swap orient hDF_eq]
      intro h0; apply hDF_transv
      rcases mul_eq_zero.mp h0 with h1 | h2
      · split_ifs at h1; all_goals norm_num at h1
      · exact h2
    have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add y_D).fderiv
    have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap ≠ 0 := by rw [hshift_fd]; simp
    have htr2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D) (β := discCoreMap4D F ∘ Φ_fl)
      (h := fun w => y_D + w) (x := 0) (y := 0) (by simpa using hD_diff)
      ((differentiableAt_const y_D).fun_add differentiableAt_id) hshift_det
    change manifoldTransverseSign4D orient (discCoreMap4D D ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0
    rw [htr2, add_zero, manifoldTransverseSign4D_swap orient (by change discCoreMap4D F (Φ_fl 0) = discCoreMap4D D y_D; rw [hΦfl_0]; exact hDF_eq.symm)]
    intro h0; apply htr1
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hD0_mem_ebr : discCoreMap4D D (y_D + 0) ∈ e_box_raw.source := by
    rw [add_zero, hDF_eq, hebr_src]
    refine ⟨0, h0_in_box, ?_⟩
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    dsimp only [discCoreMap4D]; rw [h0p, hΦfl_0]; rfl
  have hF_horiz_ebr : ∀ᶠ a in 𝓝 (0 : Euc 2), e_box_raw (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := by
    have hO : IsOpen {a : Euc 2 | -δ_s < a 0 ∧ a 0 < 1 + δ_s ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨by change -δ_s < 0; linarith, by change (0 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2] using hebr_left (euc2ProdToEuc4 (a, 0)) hmem
  have hD0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ fun w : Euc 2 => discCoreMap4D D (y_D + w)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt (e_box_raw.open_source.mem_nhds hD0_mem_ebr)).comp 0
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hL0_bij : Function.Bijective (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box_raw hebr_max
      (by rw [add_zero, hΦfl_0]; exact hDF_eq) hD0_mem_ebr hF_horiz_ebr hD0_ebr_cd
      (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hDF_tr_fl
  obtain ⟨flip_F, a₀, b₀, c₀, d₀, hdet₀, hL0_mat⟩ := exists_flip_pos_det_2d_left _ hL0_bij
  let Ξ₀_fl : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2))
  obtain ⟨e_box, heb_max, heb_src, heb_tgt, heb_symm, heb_left⟩ := hbuild_box flip_F
  have heb_symm' : ∀ z ∈ U_box_euc4, e_box.symm z = Ξ₀_fl z := heb_symm
  have heb_left' : ∀ z ∈ U_box_euc4, e_box (Ξ₀_fl z) = z := heb_left
  have heb_eq_raw : ∀ m ∈ e_box_raw.source,
      e_box m = euc2ProdToEuc4 ((euc4ToEuc2Prod (e_box_raw m)).1, flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw m)).2) := by
    intro m hm; rw [hebr_src] at hm; rcases hm with ⟨z, hz, rfl⟩
    rw [hebr_left z hz]
    set z' := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2)
    have hz'_in : z' ∈ U_box_euc4 := ⟨hz.1, hz.2.1, hz.2.2.1, by dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_norm]; exact hz.2.2.2⟩
    have hΞ_eq : F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2)) = Ξ₀_fl z' := by
      dsimp only [Ξ₀_fl, z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_involutive]; rfl
    change e_box (F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) = z'
    rw [hΞ_eq]; exact heb_left' z' hz'_in
  let α₀ : Euc 2 → Euc 2 × Euc 2 := fun w => euc4ToEuc2Prod (e_box (discCoreMap4D D (y_D + w)))
  have hα₀_0 : α₀ 0 = (0, 0) := by
    dsimp only [α₀]; rw [add_zero, hDF_eq]
    have h0eq : discCoreMap4D F x_start = Ξ₀_fl 0 := by
      dsimp only [Ξ₀_fl, discCoreMap4D]
      have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
      rw [h0p, hΦfl_0, flipEuc2_zero]
    rw [h0eq, heb_left 0 h0_in_box]; apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  have hDα₀ : ∀ v : Euc 2, fderiv ℝ (fun w => (α₀ w).2) 0 v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1] := by
    have hev : (fun w => (α₀ w).2) =ᶠ[𝓝 0] (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘
        (fun w => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) := by
      filter_upwards [(hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually
        (e_box_raw.open_source.mem_nhds hD0_mem_ebr)] with w hw
      have hw' : discCoreMap4D D (y_D + w) ∈ e_box_raw.source := hw
      change (euc4ToEuc2Prod (e_box (discCoreMap4D D (y_D + w)))).2 =
        flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2
      rw [heb_eq_raw _ hw', euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D (y_D + w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hD0_ebr_cd).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    intro v; exact hL0_mat v
  -- Step 4b: At `s = 1` (on `g`), pick `flip_b` so `α₁` has `det(D_q (α₁ q).2 |_0) > 0`
  let ψ_g0 : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)
  have hψ_g0_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ ψ_g0 :=
    g.contMDiff_extMap.comp (((contDiff_sphereReflectTo u_g).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hψ_g0_0 : ψ_g0 0 = discCoreMap4D F x_end := by
    dsimp only [ψ_g0]
    have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hnp, sphereReflectTo_northPole u_g, g.extMap_eq u_g ⟨0, mem_closedBall_self zero_le_one⟩]; exact hgF_eq
  have hgF_tr_raw : manifoldTransverseSign4D orient ψ_g0 (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
    obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u_g false 0
    have hy0_eq : (⟨sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 false 0)),
        sphereReflectTo_mem_sphere u_g (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u_g := by
      apply Subtype.ext
      have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
      change sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1
      rw [hnp, sphereReflectTo_northPole u_g]
    have hy0_val : sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1 := congrArg Subtype.val hy0_eq
    let h0 : Euc 2 → Euc 2 := fun u =>
      if 0 ≤ u_g.1 2 then
        WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 / (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
          sphereReflectTo u_g (sphereS2HemispherePlus u) 1 / (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2)]
      else
        WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 / (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
          -(sphereReflectTo u_g (sphereS2HemispherePlus u) 1 / (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2))]
    have hh0_x' : h0 0 = sphereLocalCoord4D u_g := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_x
    have hh0_cd' : ContDiffAt ℝ ∞ h0 0 := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_cd
    have hh0_bij' : Function.Bijective (fderiv ℝ h0 0) := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_bij
    have hev_g : ψ_g0 =ᶠ[𝓝 0] sphereLocalCoreMap4D g u_g ∘ h0 := by
      have hh0_ev' : ∀ᶠ u in 𝓝 0, sphereLocalParam4D u_g (h0 u) = sphereReflectTo u_g (sphereS2HemispherePlus u) := by
        simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_ev
      filter_upwards [hh0_ev'] with u hu
      dsimp only [ψ_g0, Function.comp_apply, sphereLocalCoreMap4D]; rw [hu]
    rw [swarmW07_manifoldTransverseSign4D_congr_nhds orient hev_g Filter.EventuallyEq.rfl]
    have hg_loc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g u_g) :=
      g.contMDiff_extMap.comp ((swarmW07_sphereLocalParam4D_contDiff u_g).prodMk contDiff_const).contMDiff
    have hg_diff : DifferentiableAt ℝ (chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0)) ∘ sphereLocalCoreMap4D g u_g) (h0 0) := by
      let c := chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (h0 0) hg_loc_sm.contMDiffAt)).differentiableAt (by simp)
    rw [manifoldTransverseSign4D_comp_diffeo_left orient hg_diff (hh0_cd'.differentiableAt (by simp))
      (det_ne_zero_of_bijective_euc2 hh0_bij'), hh0_x']
    have hEq_pt : (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = sphereLocalCoreMap4D g u_g (sphereLocalCoord4D u_g) := by
      have h1 : ψ_g0 0 = sphereLocalCoreMap4D g u_g (h0 0) := hev_g.self_of_nhds
      rw [hh0_x'] at h1; rw [← h1, hψ_g0_0]; dsimp only [Function.comp_apply]; rw [hΦfl_1]
    rw [manifoldTransverseSign4D_swap orient hEq_pt]
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x_end) ∘ discCoreMap4D F) x_end := by
      let c := chartAt Euc4 (discCoreMap4D F x_end)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp x_end hF_core_sm.contMDiffAt)).differentiableAt (by simp)
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hΦfl_1 ▸ hF_diff) (hΦfl_cd.differentiable (by simp) _)
      (det_ne_zero_of_bijective_euc2 (hΦfl_bij _)), hΦfl_1]
    intro h0; apply hgF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · split_ifs at h3; all_goals norm_num at h3
      · exact h4
  have hg0_mem_eb : ψ_g0 0 ∈ e_box.source := by
    rw [hψ_g0_0, heb_src]
    refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hF_horiz_eb1 : ∀ᶠ a in 𝓝 (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2),
      e_box (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := by
    have hO : IsOpen {a : Euc 2 | -δ_s < a 0 ∧ a 0 < 1 + δ_s ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨by change -δ_s < 1; linarith, by change (1 : ℝ) < 1 + δ_s; linarith, by change |(0 : ℝ)| < r_t; simpa⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [Ξ₀_fl, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero] using heb_left (euc2ProdToEuc4 (a, 0)) hmem
  have hg0_eb_cd : ContDiffAt ℝ ∞ (e_box ∘ ψ_g0) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heb_max).contMDiffAt (e_box.open_source.mem_nhds hg0_mem_eb)).comp 0 hψ_g0_sm.contMDiffAt
  have hL1_bij : Function.Bijective (fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box heb_max
      (by rw [hψ_g0_0]; dsimp only [Function.comp_apply]; rw [hΦfl_1]) hg0_mem_eb hF_horiz_eb1 hg0_eb_cd
      hψ_g0_sm.continuous.continuousAt (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hgF_tr_raw
  obtain ⟨flip_b, a₁, b₁, c₁, d₁, hdet₁, hL1_mat⟩ := exists_flip_pos_det_2d _ hL1_bij
  let α₁ : Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_box (ψ_g0 (flipEuc2 flip_b q)))
  have hα₁_0 : α₁ 0 = (WithLp.toLp 2 ![1, 0], 0) := by
    dsimp only [α₁]; rw [flipEuc2_zero, hψ_g0_0]
    have h1eq : discCoreMap4D F x_end = Ξ₀_fl (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) := by
      dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
    rw [h1eq, heb_left _ h1_in_box, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDα₁ : ∀ v : Euc 2, fderiv ℝ (fun q => (α₁ q).2) 0 v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1] := by
    have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hg0_eb_cd).differentiableAt (by simp)
    have hcomp : (fun q => (α₁ q).2) = (fun q => (euc4ToEuc2Prod (e_box (ψ_g0 q))).2) ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) := rfl
    rw [hcomp, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_b).differentiableAt,
      (flipEuc2CLE flip_b).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hL1_mat v
  -- Step 5: Straighten both transverse slices `α₀, α₁`
  have hD0_mem_eb : discCoreMap4D D (y_D + 0) ∈ e_box.source := by
    rw [add_zero, hDF_eq, heb_src]; refine ⟨0, h0_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    rw [h0p, hΦfl_0, flipEuc2_zero]
  obtain ⟨r_α, hr_α_pos, hr_α_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((e_box.open_source.preimage (hD_core_sm.continuous.comp (continuous_const.add continuous_id))).inter
      (e_box.open_source.preimage (hψ_g0_sm.continuous.comp (flipEuc2_contDiff flip_b).continuous))).mem_nhds
      ⟨hD0_mem_eb, by simpa [flipEuc2_zero] using hg0_mem_eb⟩
  have hα₀_cd : ContDiffOn ℝ ∞ α₀ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn (fun w hw => (hr_α_sub hw).1)
  have hα₁_cd : ContDiffOn ℝ ∞ α₁ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp
        (hψ_g0_sm.comp (flipEuc2_contDiff flip_b).contMDiff).contMDiffOn (fun q hq => (hr_α_sub hq).2)
  obtain ⟨P_b, hPb_cd, hPb_lin, hPb_zero, hPb_one, hPb_bij⟩ := swarmW07_exists_gl2PosPath_between hdet₀ hdet₁ hDα₀ hDα₁
  obtain ⟨ρ_str, c_low, C_high, S_str, hρ_str_pos, h2ρ_str_α, hc_low_pos, hc_le_C,
      hS_cd, hS_core, hS_0, hS_1, hS_in_box, hS_inj, hS_bij, hS_ann⟩ :=
    straighten_two_transverse_slices_4d hδ_s hr_t hr_v0_pos hr_α_pos α₀ α₁ hα₀_cd hα₁_cd hα₀_0 hα₁_0
      P_b hPb_cd hPb_lin hPb_zero hPb_one hPb_bij
  let U_str : Set (Euc 2 × Euc 2) := {q | -δ_s / 2 < q.1 0 ∧ q.1 0 < 1 + δ_s / 2 ∧ |q.1 1| < r_t / 2 ∧ ‖q.2‖ < 2 * ρ_str}
  have hU_str_open : IsOpen U_str :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).abs) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  let Ξ_str : Euc 2 × Euc 2 → M := fun q => Ξ₀_fl (euc2ProdToEuc4 (S_str q))
  have hΞ_str_sm : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ξ_str U_str := by
    have hΞ0_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ₀_fl :=
      F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff flip_F).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
    exact hΞ0_sm.comp_contMDiffOn (euc4ProdCLE.symm.contDiff.comp_contDiffOn hS_cd).contMDiffOn
  have hΞ_str_core : ∀ a : Euc 2, Ξ_str (a, 0) = discCoreMap4D F (Φ_fl a) := fun a => by
    dsimp only [Ξ_str, Ξ₀_fl, discCoreMap4D]; rw [hS_core a, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have hΞ_str_0 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (0, b) = discCoreMap4D D (y_D + b) := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_0 b]
    have hmem : discCoreMap4D D (y_D + b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).1
    have hmem_tgt : e_box (discCoreMap4D D (y_D + b)) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₀]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  have hΞ_str_1 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (WithLp.toLp 2 ![1, 0], b) = ψ_g0 (flipEuc2 flip_b b) := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_1 b]
    have hmem : ψ_g0 (flipEuc2 flip_b b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).2
    have hmem_tgt : e_box (ψ_g0 (flipEuc2 flip_b b)) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₁]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  -- Step 6: Align `D` locally inside `R_D ≤ ρ_cap`
  let H_D : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_D (Ξ_str (q.2, q.1 - y_D)))
  have hHD_open : IsOpen {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    have hswap : Continuous (fun q : Euc 2 × Euc 2 => (q.2, q.1 - y_D)) := continuous_snd.prodMk (continuous_fst.sub continuous_const)
    exact (hΞ_str_sm.continuousOn.comp hswap.continuousOn (fun _ h => h)).isOpen_inter_preimage (hU_str_open.preimage hswap) e_D.open_source
  have hHD_mem0 : (y_D, (0 : Euc 2)) ∈ {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    refine ⟨⟨by change -δ_s / 2 < 0; linarith, by change (0 : ℝ) < 1 + δ_s / 2; linarith,
      by change |(0 : ℝ)| < r_t / 2; simpa, by rw [sub_self, norm_zero]; positivity⟩, ?_⟩
    rw [sub_self, hΞ_str_core 0, hΦfl_0, ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  obtain ⟨ε_HD, hε_HD_pos, hε_HD_sub⟩ := Metric.mem_nhds_iff.mp (hHD_open.mem_nhds hHD_mem0)
  set R_D : ℝ := min (min (r_D / 4) (ρ_str / 2)) (min (ε_HD / 4) ρ_cap)
  have hR_D_pos : 0 < R_D := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hρ_cap)
  have hRD_le_rD : R_D ≤ r_D / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hRD_le_str : R_D ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hRD_le_ε : R_D ≤ ε_HD / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRD_le_cap : R_D ≤ ρ_cap := (min_le_right _ _).trans (min_le_right _ _)
  have hHD_ball_sub : Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) ⊆
      {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := fun q hq => by
    apply hε_HD_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by linarith [Metric.mem_ball.mp hq.1], by linarith [Metric.mem_ball.mp hq.2]⟩
  have hHD_cd : ContDiffOn ℝ ∞ H_D (Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heD_max).comp
        (hΞ_str_sm.comp (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)).contMDiff.contMDiffOn (fun q hq => (hHD_ball_sub hq).1))
        (fun q hq => (hHD_ball_sub hq).2)
  have hHD_core : ∀ x ∈ Metric.ball y_D (2 * R_D), H_D (x, 0) = (x, 0) := fun x hx => by
    have h1 : ‖x - y_D‖ < 2 * R_D := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    dsimp only [H_D]; rw [hΞ_str_0 (x - y_D) (by linarith), add_sub_cancel]
    dsimp only [discCoreMap4D]
    rw [(heD_inv x 0 (by linarith) (by rw [norm_zero]; exact hr_D_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHD_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_D (y_D, w)).2) 0 v =
      WithLp.toLp 2 ![a_D * v 0 + b_D * v 1, c_D * v 0 + d_D * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_D (y_D, w)).2) =
        (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) ∘ (flipEuc2CLE flip_t : Euc 2 → Euc 2) := by
      funext w; dsimp only [H_D, Function.comp_apply, flipEuc2CLE]; rw [sub_self, hΞ_str_core w]; rfl
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hFa_eD_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_t).differentiableAt,
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLD_mat v
  have hRD_open : Metric.ball y_D R_D ⊆ OpenD2 := (Metric.ball_subset_ball (by linarith)).trans h2rD_open
  obtain ⟨ρ_D, σ_D, hρD_pos, hρD_lt, hσD_pos, _, hσD_rw, halign_D⟩ :=
    align_disc_framing_locally D hD_bij y_D hR_D_pos hR_D_pos hRD_open H_D hHD_cd hHD_core hdet_D hHD_lin
  -- Step 7: Align `g` locally around `u_g`
  obtain ⟨r_g, e_g, hr_g_pos, _, heg_max, heg_tgt, heg_src, heg_inv⟩ :=
    sphere_local_plus_chart_4d g hg_bij u_g flip_b
  let ψ_gb : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), 0)
  have hgF_tr_fl_b : manifoldTransverseSign4D orient (fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) ψ_gb 0 0 ≠ 0 := by
    have hψ_diff : DifferentiableAt ℝ (chartAt Euc4 (ψ_g0 0) ∘ ψ_g0) 0 := by
      let c := chartAt Euc4 (ψ_g0 0)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp 0 hψ_g0_sm.contMDiffAt)).differentiableAt (by simp)
    have h1 : manifoldTransverseSign4D orient ψ_gb (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
      change manifoldTransverseSign4D orient (ψ_g0 ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2)) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (by simpa [flipEuc2CLE, flipEuc2_zero] using hψ_diff)
        (flipEuc2CLE flip_b).differentiableAt (by rw [(flipEuc2CLE flip_b).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE flip_b).bijective)]
      intro h0; apply hgF_tr_raw
      rcases mul_eq_zero.mp h0 with h1' | h2'
      · split_ifs at h1'; all_goals norm_num at h1'
      · simpa [flipEuc2CLE, flipEuc2_zero] using h2'
    have h2 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) ψ_gb (WithLp.toLp 2 ![1, 0]) 0 ≠ 0 := by
      rw [manifoldTransverseSign4D_swap orient (by dsimp only [ψ_gb, Function.comp_apply]; rw [flipEuc2_zero, hΦfl_1]; exact hψ_g0_0)]; exact h1
    have hFfl_diff : DifferentiableAt ℝ (chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0])) ∘ (discCoreMap4D F ∘ Φ_fl)) (WithLp.toLp 2 ![1, 0]) := by
      let c := chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (WithLp.toLp 2 ![1, 0]) (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt)).differentiableAt (by simp)
    have hsh_fd : fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add _).fderiv
    change manifoldTransverseSign4D orient ((discCoreMap4D F ∘ Φ_fl) ∘ fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) ψ_gb 0 0 ≠ 0
    have htr_sh := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F ∘ Φ_fl) (β := ψ_gb)
      (h := fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (x := 0) (y := 0) (by simpa using hFfl_diff)
      ((differentiableAt_const _).fun_add differentiableAt_id) (by rw [hsh_fd]; simp)
    rw [htr_sh]
    intro h0; apply h2
    rcases mul_eq_zero.mp h0 with h1' | h2'
    · split_ifs at h1'; all_goals norm_num at h1'
    · simpa using h2'
  have hF1_mem_eg : discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + 0)) ∈ e_g.source := by
    rw [add_zero, hΦfl_1, ← hψ_g0_0, heg_src, heg_tgt]
    refine ⟨euc2ProdToEuc4 (0, 0), ⟨(0, 0), ⟨Metric.mem_ball_self hr_g_pos, Metric.mem_ball_self hr_g_pos⟩, rfl⟩, ?_⟩
    dsimp only [ψ_g0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have hg_horiz_eg : ∀ᶠ q in 𝓝 (0 : Euc 2), e_g (ψ_gb q) = euc2ProdToEuc4 (q, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_g_pos)] with q hq
    simpa [ψ_gb, euc4ToEuc2Prod_euc2ProdToEuc4] using (heg_inv q 0 (mem_ball_zero_iff.mp hq) (by simpa using hr_g_pos)).2
  have hF1_eg_cd : ContDiffAt ℝ ∞ (e_g ∘ fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heg_max).contMDiffAt (e_g.open_source.mem_nhds hF1_mem_eg)).comp 0
        ((hF_core_sm.comp hΦfl_cd.contMDiff).comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hLg_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_g heg_max
      (by rw [add_zero, hΦfl_1]; dsimp only [ψ_gb]; rw [flipEuc2_zero]; exact hψ_g0_0.symm)
      hF1_mem_eg hg_horiz_eg hF1_eg_cd
      ((hF_core_sm.continuous.comp hΦfl_cd.continuous).comp (continuous_const.add continuous_id)).continuousAt
      (hψ_g0_sm.continuous.comp (flipEuc2_contDiff flip_b).continuous).continuousAt hgF_tr_fl_b
  obtain ⟨flip_g, a_g, b_g, c_g, d_g, hdet_g, hLg_mat⟩ := exists_flip_pos_det_2d _ hLg_bij
  let ε_g : ℝ := if flip_g then -1 else 1
  have hε_g : ε_g = 1 ∨ ε_g = -1 := by cases flip_g <;> simp [ε_g]
  have h1_plus_fl : ∀ v : Euc 2, WithLp.toLp 2 ![1 + v 0, ε_g * v 1] = WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g v := fun v => by
    cases flip_g <;> (ext i; fin_cases i <;> simp [ε_g, flipEuc2])
  let f_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (WithLp.toLp 2 ![1 + p.2 0, ε_g * p.2 1], p.1)
  have hfg_cd : ContDiff ℝ ∞ f_g := by
    have heq : f_g = fun p => (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g p.2, p.1) := by funext p; dsimp only [f_g]; rw [h1_plus_fl]
    rw [heq]; exact (contDiff_const.add ((flipEuc2_contDiff flip_g).comp contDiff_snd)).prodMk contDiff_fst
  let H_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => euc4ToEuc2Prod (e_g (Ξ_str (f_g p)))
  have hHg_open : IsOpen {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} :=
    (hΞ_str_sm.continuousOn.comp hfg_cd.continuous.continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage hfg_cd.continuous) e_g.open_source
  have hHg_mem0 : ((0 : Euc 2), (0 : Euc 2)) ∈ {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} := by
    have h10 : f_g (0, 0) = (WithLp.toLp 2 ![1, 0], 0) := by apply Prod.ext; (ext i; fin_cases i <;> simp [f_g]); rfl
    show f_g (0, 0) ∈ U_str ∧ Ξ_str (f_g (0, 0)) ∈ e_g.source
    rw [h10]
    refine ⟨⟨by change -δ_s / 2 < 1; linarith, by change (1 : ℝ) < 1 + δ_s / 2; linarith,
      by change |(0 : ℝ)| < r_t / 2; simpa, by rw [norm_zero]; positivity⟩, ?_⟩
    rw [hΞ_str_core]; simpa [add_zero] using hF1_mem_eg
  obtain ⟨ε_Hg, hε_Hg_pos, hε_Hg_sub⟩ := Metric.mem_nhds_iff.mp (hHg_open.mem_nhds hHg_mem0)
  set R_g : ℝ := min (min (r_g / 4) (ρ_str / 2)) (min (1 / 4) (ε_Hg / 4))
  have hR_g_pos : 0 < R_g := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hR_g_le : R_g ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hHg_ball_sub : Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g) ⊆
      {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_g.source} := fun p hp => by
    apply hε_Hg_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hR_ε : R_g ≤ ε_Hg / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [Metric.mem_ball.mp hp.1], by linarith [Metric.mem_ball.mp hp.2]⟩
  have hHg_cd : ContDiffOn ℝ ∞ H_g (Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heg_max).comp
        (hΞ_str_sm.comp hfg_cd.contMDiff.contMDiffOn (fun p hp => (hHg_ball_sub hp).1))
        (fun p hp => (hHg_ball_sub hp).2)
  have hHg_core : ∀ q ∈ Metric.ball (0 : Euc 2) (2 * R_g), H_g (q, 0) = (q, 0) := fun q hq => by
    have h1 : ‖q‖ < 2 * R_g := mem_ball_zero_iff.mp hq
    have hRg_str : R_g ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hRg_rg : R_g ≤ r_g / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [H_g, f_g]
    have h10 : (WithLp.toLp 2 ![1 + (0 : Euc 2) 0, ε_g * (0 : Euc 2) 1] : Euc 2) = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp
    rw [h10, hΞ_str_1 q (by linarith)]
    simpa [ψ_g0, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod (heg_inv q 0 (by linarith) (by rw [norm_zero]; exact hr_g_pos)).2
  have hHg_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_g (0, w)).2) 0 v =
      WithLp.toLp 2 ![a_g * v 0 + b_g * v 1, c_g * v 0 + d_g * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_g (0, w)).2) =
        (fun v : Euc 2 => (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) ∘ (flipEuc2CLE flip_g : Euc 2 → Euc 2) := by
      funext w
      change (euc4ToEuc2Prod (e_g (Ξ_str (WithLp.toLp 2 ![1 + w 0, ε_g * w 1], 0)))).2 =
        (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g w))))).2
      rw [h1_plus_fl, hΞ_str_core]
    have hdiff : DifferentiableAt ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_g (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hF1_eg_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_g).differentiableAt,
      (flipEuc2CLE flip_g).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLg_mat v
  obtain ⟨ρ_g, σ_g, hρg_pos, hρg_lt, hσg_pos, _, hσg_rw, halign_g⟩ :=
    align_sphere_framing_locally g hg_bij u_g flip_b hR_g_pos hR_g_le hR_g_pos H_g hHg_cd hHg_core hdet_g hHg_lin
  -- Step 8: Separation radii + choose `ρ₀ ≤ min (ρ_D / 2) (ρ_g / 2)` and `η ≤ swarmW04CEtaTube`!
  obtain ⟨r_sep_C, hr_sep_C_pos, hr_sep_C_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hC_cpt (hC_disj.mono_left (Set.image_mono hK_arc_sub))
  let U_outer_open : Set (Euc 2) :=
    Φ_fl_inv ⁻¹' {u : Euc 2 | -δ_s_raw < u 0 ∧ u 0 < 1 + δ_s_raw ∧ |u 1| < r_t_raw}
  have hU_outer_open : IsOpen U_outer_open :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))).preimage
        ((flipEuc2_contDiff flip_t).continuous.comp hΦainv_cd.continuous)
  have hK_arc_sub_Uouter : K_arc ⊆ U_outer_open := by
    rintro _ ⟨u, hu, rfl⟩
    show -δ_s_raw < (Φ_fl_inv (Φ_fl u)) 0 ∧ (Φ_fl_inv (Φ_fl u)) 0 < 1 + δ_s_raw ∧ |(Φ_fl_inv (Φ_fl u)) 1| < r_t_raw
    rw [hΦfl_linv]
    exact ⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw], by linarith only [hu.2, hr_half, hr_t_raw]⟩
  have hUouter_sub_Kouter : U_outer_open ⊆ K_outer := fun x hx => by
    refine ⟨Φ_fl_inv x, ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩, ?_⟩
    dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [flipEuc2_involutive, hΦa_rinv]
  let S_F_far_all : Set M := F.core '' {x : ClosedD2 | x.1 ∉ U_outer_open}
  have hSF_all_cpt : IsCompact S_F_far_all :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hU_outer_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)).image F.core.continuous
  obtain ⟨r_sep_Fall, hr_sep_Fall_pos, hr_sep_Fall_disj⟩ :
      ∃ r_sep_Fall : ℝ, 0 < r_sep_Fall ∧
        ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
          Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_Fall))) S_F_far_all) := by
    by_cases hall : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁
    · have hdisj : Disjoint (discCoreMap4D F '' K_arc) S_F_far_all := by
        rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        exact hx₂ ((hall x₁ (hK_arc_sub hx₁) x₂ hEq).symm ▸ hK_arc_sub_Uouter hx₁)
      obtain ⟨r, hr, hd⟩ := disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSF_all_cpt hdisj
      exact ⟨r, hr, fun _ => hd⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hall h)⟩
  have hC_pos : 0 < C_high := lt_of_lt_of_le hc_low_pos hc_le_C
  set r_sep_all : ℝ := min (min r_tube_max r_v0_raw) (min r_sep_C r_sep_Fall)
  have hr_sep_all_pos : 0 < r_sep_all := lt_min (lt_min hr_tube_max hr_v0_raw_pos) (lt_min hr_sep_C_pos hr_sep_Fall_pos)
  set ρ₀ : ℝ := min (min (ρ_D / 2) (ρ_g / 2)) (min (min (1 / 2) ρ_str) (min (r_sep_all / (2 * C_high)) (min (1 / (2 * C_high)) (r_D / 2))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by norm_num) hρ_str_pos) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hρ₀_le_D2 : ρ₀ ≤ ρ_D / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_g2 : ρ₀ ≤ ρ_g / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_le_half : ρ₀ ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₀_le_str : ρ₀ ≤ ρ_str := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_sep : ρ₀ ≤ r_sep_all / (2 * C_high) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_one : ρ₀ ≤ 1 / (2 * C_high) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_rD : ρ₀ ≤ r_D / 2 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set η : ℝ := min (min σ_D σ_g) (min swarmW04CEtaTube (min (δ_s / 16) (r_t / 16)))
  have hη_pos : 0 < η := lt_min (lt_min hσD_pos hσg_pos) (lt_min swarmW04C_etaTube_pos (lt_min (by positivity) (by positivity)))
  have hη_le_σD : η ≤ σ_D := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_σg : η ≤ σ_g := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_t : η ≤ swarmW04CEtaTube := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_s : η ≤ δ_s / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_le_rt : η ≤ r_t / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨D_al, hDal_core, hDal_bij, hDal_out, hDal_in, hDal_rng, hDal_int⟩ := halign_D η hη_pos hη_le_σD
  obtain ⟨g_al, hgal_core, hgal_bij, hgal_in, hgal_rng⟩ := halign_g η hη_pos hη_le_σg
  -- Step 9: Build `Φ_pipe`, promote to `pipeChart : SmoothChart4D M K` (`e.target = Set.univ`) via Section 1!
  let Φ_pipe : Euc4 → M := fun y => Ξ_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
  let U_pipe : Set Euc4 := {y : Euc4 | -(δ_s / 2) < y 0 ∧ y 0 < 1 + δ_s / 2 ∧ |y 1| < r_t / 2 ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hpipe_to_str : ∀ y ∈ U_pipe, ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2) ∈ U_str := fun y hy => by
    refine ⟨by change -δ_s / 2 < y 0; linarith only [hy.1], hy.2.1, hy.2.2.1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_le_str, hρ₀_pos]
  have hΦ_pipe_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe U_pipe :=
    hΞ_str_sm.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ρ₀)).contMDiff.contMDiffOn hpipe_to_str
  have hΦ_pipe_inj : Set.InjOn Φ_pipe U_pipe := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hq1 := hpipe_to_str y₁ hy₁; have hq2 := hpipe_to_str y₂ hy₂
    have hs1 : euc2ProdToEuc4 (S_str ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2)) ∈ U_box_euc4 := by
      have hb := hS_in_box _ hq1; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hs2 : euc2ProdToEuc4 (S_str ((euc4ToEuc2Prod y₂).1, ρ₀ • (euc4ToEuc2Prod y₂).2)) ∈ U_box_euc4 := by
      have hb := hS_in_box _ hq2; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hS_eq : S_str ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) = S_str ((euc4ToEuc2Prod y₂).1, ρ₀ • (euc4ToEuc2Prod y₂).2) := by
      have h1 := congrArg (fun m => euc4ToEuc2Prod (e_box m)) hEq
      change euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str _)))) = euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str _)))) at h1
      rw [heb_left' _ hs1, heb_left' _ hs2, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; exact h1
    have hp_eq := hS_inj hq1 hq2 hS_eq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod y₁, ← euc2ProdToEuc4_euc4ToEuc2Prod y₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext (Prod.mk.inj hp_eq).1 (smul_right_injective (Euc 2) hρ₀_pos.ne' (Prod.mk.inj hp_eq).2))
  have hΦ_pipe_bij : ∀ y, -(δ_s / 2) < y 0 → y 0 < 1 + δ_s / 2 → |y 1| < r_t / 2 → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y) := by
    intro y h1 h2 h3 h4
    have hq := hpipe_to_str y ⟨h1, h2, h3, h4⟩; have hb := hS_in_box _ hq
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    have h1_open : Φ_fl s.1 ∈ OpenD2 := (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1
    have h2_cl : flipEuc2 flip_F s.2 ∈ ClosedD2 := by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le
    let p_sh : StandardHandle := (⟨Φ_fl s.1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 flip_F s.2, h2_cl⟩)
    let L_scale : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ρ₀ • ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))
    let T_fl : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 (Φ_fl q.1, flipEuc2 flip_F q.2)
    have hLsc_bij : Function.Bijective L_scale :=
      (Function.bijective_id.prodMap ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hρ₀_pos.ne' h,
        fun w => ⟨ρ₀⁻¹ • w, by simp [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne']⟩⟩).comp euc4ProdCLE.bijective
    have hTfl_hfd : HasFDerivAt T_fl ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((fderiv ℝ Φ_fl s.1).prodMap (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2))) s :=
      euc4ProdCLE.symm.hasFDerivAt.comp s
        (((hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp s hasFDerivAt_fst).prodMk
          ((flipEuc2CLE flip_F).hasFDerivAt.comp s hasFDerivAt_snd))
    let c := chartAt Euc4 (Φ_pipe y)
    have hval_s : F.extMap (T_fl s) = Φ_pipe y := by dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, T_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_fl s) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hval_s ▸ mem_chart_source _ _))).comp (T_fl s) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S_str (L_scale y) := (hS_cd.contDiffAt (hU_str_open.mem_nhds hq)).differentiableAt (by simp)
    have hcomp_eq : c ∘ Φ_pipe = (((c ∘ F.extMap) ∘ T_fl) ∘ S_str) ∘ L_scale := by
      funext z
      change c (Ξ_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2)) =
        c (F.extMap (T_fl (S_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2))))
      dsimp only [Ξ_str, Ξ₀_fl, T_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htot := ((hF_diff.hasFDerivAt.comp s hTfl_hfd).comp (L_scale y) hS_at.hasFDerivAt).comp y L_scale.hasFDerivAt
    rw [hcomp_eq, htot.fderiv]
    have hF_bij_s : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_fl s)) := by
      have hTs_eq : T_fl s = handleToEuc4 p_sh := rfl
      have hc_eq : c = chartAt Euc4 (F.extMap (handleToEuc4 p_sh)) := by rw [← hTs_eq, hval_s]
      rw [hTs_eq, hc_eq]; exact hF_bij p_sh
    have hTfl_bij : Function.Bijective ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((fderiv ℝ Φ_fl s.1).prodMap (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2))) :=
      euc4ProdCLE.symm.bijective.comp ((hΦfl_bij s.1).prodMap (flipEuc2CLE flip_F).bijective)
    exact hF_bij_s.comp (hTfl_bij.comp ((hS_bij _ hq).comp hLsc_bij))
  have hΦ_pipe_avoid : ∀ y, -(δ_s / 2) < y 0 → y 0 < 1 + δ_s / 2 → |y 1| < r_t / 2 → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Φ_pipe y ∉ K := fun y h1 h2 h3 h4 => by
    have hb := hS_in_box _ (hpipe_to_str y ⟨h1, h2, h3, h4⟩)
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    let p_sh : StandardHandle :=
      (⟨Φ_fl s.1, Metric.ball_subset_closedBall (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1⟩,
       ⟨flipEuc2 flip_F s.2, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le⟩)
    exact Set.disjoint_left.mp F.disjoint_K ⟨p_sh, (F.extMap_eq p_sh).symm.trans (by
      dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, p_sh, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])⟩
  obtain ⟨pipeChart, hInv, hpc_ctr, hpc_sc, hpc_rad, hpc_tgt, hpc_img, hpc_inv, hpc_id⟩ :=
    swarmW07_pipeChart_of_openBox (a := δ_s / 2) (b := r_t / 2) (by positivity) (by positivity)
      Φ_pipe hΦ_pipe_sm hΦ_pipe_inj hΦ_pipe_bij hΦ_pipe_avoid
  -- Step 10: Bounded-`w` matching of `D_al` and `g_al` against `pipeChart.scaledEmbed`, then promote to all-`w`!
  have hmatch_D_bd : ∀ x w : Euc 2, ‖x - y_D‖ < (6 / 5 : ℝ) * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D_al.extMap (euc2ProdToEuc4 (x, w)) = pipeChart.scaledEmbed (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := by
    intro x w hx hw
    have hxD : ‖x - y_D‖ ≤ ρ_D := by linarith only [hx, hρ₀_le_D2, hρ₀_pos]
    rw [hDal_in x w hxD hw]
    have hxw_in : (x, η • w) ∈ Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) := by
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hxD, hρD_lt, hR_D_pos], ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hw_lt2 : ‖w‖ < 2 := by nlinarith only [hw, norm_nonneg w]
      have h1 : η * ‖w‖ < σ_D * 2 := by nlinarith only [hη_le_σD, hw_lt2, hη_pos, norm_nonneg w]
      linarith only [h1, hσD_rw, hR_D_pos]
    have hsrc : Ξ_str (η • w, x - y_D) ∈ e_D.source := (hHD_ball_sub hxw_in).2
    have htgt : e_D (Ξ_str (η • w, x - y_D)) ∈ e_D.target := e_D.map_source hsrc
    rw [heD_tgt] at htgt
    rcases htgt with ⟨⟨x', w'⟩, ⟨hx', hw'⟩, hEq⟩
    dsimp only [H_D]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heD_inv x' w' (by rwa [Metric.mem_ball, dist_eq_norm] at hx') (mem_ball_zero_iff.mp hw')).1
    rw [← hinv, hEq, e_D.left_inv hsrc]
    have hΦ_eq : Ξ_str (η • w, x - y_D) = Φ_pipe (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := by
      dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    rw [hΦ_eq]
    symm
    have hw_le32 : ‖w‖ ≤ 3 / 2 := by nlinarith only [hw, norm_nonneg w]
    have hw0 : |w 0| ≤ 3 / 2 := (Real.norm_eq_abs (w 0) ▸ (PiLp.norm_apply_le w (0 : Fin 2))).trans hw_le32
    have hw1 : |w 1| ≤ 3 / 2 := (Real.norm_eq_abs (w 1) ▸ (PiLp.norm_apply_le w (1 : Fin 2))).trans hw_le32
    have hηw0 : |η * w 0| ≤ δ_s / 4 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_s, hw0, hη_pos, hδ_s]
    have hηw1 : |η * w 1| ≤ r_t / 4 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_rt, hw1, hη_pos, hr_t]
    refine hpc_id _ ?_ ?_ ?_ ?_
    · change -((δ_s / 2) / 2) ≤ (η • w) 0; simp only [PiLp.smul_apply, smul_eq_mul]; linarith only [(abs_le.mp hηw0).1]
    · change (η • w) 0 ≤ 1 + (δ_s / 2) / 2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith only [(abs_le.mp hηw0).2]
    · change |(η • w) 1| ≤ (r_t / 2) / 2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith only [hηw1]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos,
        inv_mul_eq_div, div_le_iff₀ hρ₀_pos]; linarith only [hx, hρ₀_pos]
  have hmatch_g_bd : ∀ q w' : Euc 2, ‖q‖ < (6 / 5 : ℝ) * ρ₀ → ‖w'‖ ^ 2 ≤ 2 →
      g_al.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), w') =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], ρ₀⁻¹ • q)) := by
    intro q w' hq hw'
    have hqg : ‖q‖ ≤ ρ_g := by linarith only [hq, hρ₀_le_g2, hρ₀_pos]
    rw [hgal_in q w' hqg hw']
    have hqw_in : (q, η • w') ∈ Metric.ball (0 : Euc 2) (2 * R_g) ×ˢ Metric.ball (0 : Euc 2) (2 * R_g) := by
      refine ⟨by rw [mem_ball_zero_iff]; linarith only [hqg, hρg_lt, hR_g_pos], ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hw'_lt2 : ‖w'‖ < 2 := by nlinarith only [hw', norm_nonneg w']
      have h1 : η * ‖w'‖ < σ_g * 2 := by nlinarith only [hη_le_σg, hw'_lt2, hη_pos, norm_nonneg w']
      linarith only [h1, hσg_rw, hR_g_pos]
    have hsrc : Ξ_str (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1], q) ∈ e_g.source := (hHg_ball_sub hqw_in).2
    have htgt : e_g (Ξ_str (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1], q)) ∈ e_g.target := e_g.map_source hsrc
    rw [heg_tgt] at htgt
    rcases htgt with ⟨⟨q', v'⟩, ⟨hq', hv'⟩, hEq⟩
    dsimp only [H_g, f_g]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heg_inv q' v' (mem_ball_zero_iff.mp hq') (mem_ball_zero_iff.mp hv')).1
    have hinv' : g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q')), v') =
        e_g.symm (euc2ProdToEuc4 (q', v')) := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hinv.symm
    rw [hinv', hEq, e_g.left_inv hsrc]
    have hΦ_eq : Ξ_str (WithLp.toLp 2 ![1 + (η • w') 0, ε_g * (η • w') 1], q) =
        Φ_pipe (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], ρ₀⁻¹ • q)) := by
      dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
      congr 1; apply Prod.ext
      · ext i; fin_cases i <;> simp [mul_assoc]
      · rfl
    rw [hΦ_eq]
    symm
    have hw'_le32 : ‖w'‖ ≤ 3 / 2 := by nlinarith only [hw', norm_nonneg w']
    have hw0 : |w' 0| ≤ 3 / 2 := (Real.norm_eq_abs (w' 0) ▸ (PiLp.norm_apply_le w' (0 : Fin 2))).trans hw'_le32
    have hw1 : |w' 1| ≤ 3 / 2 := (Real.norm_eq_abs (w' 1) ▸ (PiLp.norm_apply_le w' (1 : Fin 2))).trans hw'_le32
    have hηw0 : |η * w' 0| ≤ δ_s / 4 := by rw [abs_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_s, hw0, hη_pos, hδ_s]
    have hηw1 : |ε_g * η * w' 1| ≤ r_t / 4 := by
      have hεabs : |ε_g| = 1 := by rcases hε_g with h1 | h1 <;> (rw [h1]; norm_num)
      rw [abs_mul, abs_mul, hεabs, one_mul, abs_of_pos hη_pos]; nlinarith only [hη_le_rt, hw1, hη_pos, hr_t]
    refine hpc_id _ ?_ ?_ ?_ ?_
    · change -((δ_s / 2) / 2) ≤ 1 + η * w' 0; linarith only [(abs_le.mp hηw0).1]
    · change 1 + η * w' 0 ≤ 1 + (δ_s / 2) / 2; linarith only [(abs_le.mp hηw0).2]
    · change |ε_g * η * w' 1| ≤ (r_t / 2) / 2; linarith only [hηw1]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos,
        inv_mul_eq_div, div_le_iff₀ hρ₀_pos]; linarith only [hq, hρ₀_pos]
  obtain ⟨D_m, hDm_fr, hDm_core, _, hDm_bij, hDm_match, hDm_out⟩ :=
    swarmW07_disc_match_all_w D_al hDal_bij pipeChart hpc_tgt hpc_ctr hpc_sc hρ₀_pos hmatch_D_bd
  obtain ⟨g_m, hgm_core, hgm_rng, hgm_pt, hgm_bij, hgm_match, hgm_loc⟩ :=
    swarmW07_sphere_absorb_and_match_all_w g_al hgal_bij pipeChart hpc_tgt hpc_ctr hpc_sc
      u_g flip_b ε_g hε_g hρ₀_pos hρ₀_le_half hmatch_g_bd
  -- Step 11: Assemble literal `SmoothPipeTubingData D_m g_m` and check all range/avoidance bounds!
  have hcl_open : Metric.closedBall y_D ρ₀ ⊆ OpenD2 := fun x hx =>
    h2rD_open (by rw [Metric.mem_ball]; linarith only [Metric.mem_closedBall.mp hx, hρ₀_le_rD, hr_D_pos])
  let T : SmoothPipeTubingData D_m g_m := {
    x₀ := y_D
    ρ₀ := ρ₀
    ρ₀_pos := hρ₀_pos
    ball_in_open := hcl_open
    u₀ := u_g
    latR := ρ₀ / 4
    latR_pos := by positivity
    η := η
    η_pos := hη_pos
    η_small := hη_le_t.trans (swarmW04C_etaTube_le.trans (by norm_num))
    pipeChart := pipeChart
    pipe_scale := by rw [hpc_sc, hpc_rad]; norm_num
    match_disc := fun x w _ hhi => hDm_match x w hhi
    match_dual := fun x w hlo hhi => hgm_match y_D x w hlo hhi
    dual_loc_inj := hgm_loc }
  set r_out : ℝ := (3 / 2) * C_high * ρ₀
  have hr_out_pos : 0 < r_out := by positivity
  have hr_out_lt_sep : r_out < r_sep_all := by
    have h1 : ρ₀ * (2 * C_high) ≤ r_sep_all := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_sep
    dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
  have hr_out_le : r_out ≤ min 1 r_tube_max := by
    refine le_min ?_ (hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 : ρ₀ * (2 * C_high) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_one
    dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
  have hUtube_sub : Φ_pipe '' U_pipe ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hq := hpipe_to_str y hy; have hb := hS_in_box _ hq; have hann := hS_ann _ hq
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    refine ⟨euc2ProdToEuc4 (Φ_fl s.1, flipEuc2 flip_F s.2),
      ⟨(Φ_fl s.1, flipEuc2 flip_F s.2),
        ⟨⟨s.1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_pos]
      dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
    · dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨D_m, g_m, T, 5 * ρ_D, r_out, K_arc,
    rfl, by linarith only [hρ₀_le_D2, hρD_pos], by linarith only [hρD_lt, hRD_le_cap, hR_D_pos], rfl, rfl, hη_le_t,
    hDm_core.trans hDal_core, by rw [hDm_fr]; exact hDal_rng, by rw [hDm_fr]; exact hDal_int,
    ?_, ?_, hDm_bij,
    hgm_core.trans (congrArg (fun f : C(SphereS2, M) => Set.range f) hgal_core),
    fun y => by
      obtain ⟨y', v', hy', hv', hfr⟩ := hgm_pt y ⟨0, mem_closedBall_self zero_le_one⟩
      have hv0 : v' = ⟨0, mem_closedBall_self zero_le_one⟩ := hv' rfl
      refine ⟨y', hy', ?_⟩
      change g_m.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) = g.core y'
      rw [hfr, hv0]
      exact congrArg (fun f : C(SphereS2, M) => f y') hgal_core,
    hgm_rng.subset.trans hgal_rng, hgm_bij,
    hK_arc_cpt, hK_arc_sub,
    ⟨0, ⟨⟨by change -δ_s ≤ (0 : Euc 2) 0; simp only [PiLp.zero_apply]; linarith only [hδ_s],
          by change (0 : Euc 2) 0 ≤ 1 + δ_s; simp only [PiLp.zero_apply]; linarith only [hδ_s]⟩, by simp [hr_t.le]⟩, hΦfl_0⟩,
    ⟨WithLp.toLp 2 ![1, 0], ⟨⟨by change -δ_s ≤ 1; linarith only [hδ_s], by change (1 : ℝ) ≤ 1 + δ_s; linarith only [hδ_s]⟩,
      by change |(0 : ℝ)| ≤ r_t; simpa using hr_t.le⟩, hΦfl_1⟩,
    hr_out_pos, hr_out_le,
    hpc_img.trans hUtube_sub,
    hr_sep_C_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right
      (Metric.ball_subset_ball (hr_out_lt_sep.le.trans ((min_le_right _ _).trans (min_le_left _ _))))))),
    ?_⟩
  · intro x w hx
    rw [hDm_out x w (by linarith only [hx, hρ₀_le_D2, hρD_pos]), hDal_out x (swarmW07SqWide w) hx]
  · intro p hp
    rw [hDm_fr, ← D_al.extMap_eq p, ← D.extMap_eq p]
    exact hDal_out p.1.1 p.2.1 hp
  · -- PlaneA isolation of `F.core`:
    intro hall m ⟨⟨x₂, hx₂⟩, ⟨z, hz, hzm⟩⟩
    obtain ⟨hy_U, hsc_eq, hPA_iff⟩ := hpc_inv z
    rw [hsc_eq] at hzm
    refine ⟨z, ⟨?_, hz⟩, hsc_eq.symm ▸ hzm⟩
    rw [← hPA_iff]
    have hq := hpipe_to_str (hInv z) hy_U; have hb := hS_in_box _ hq; have hann := hS_ann _ hq
    set s := S_str ((euc4ToEuc2Prod (hInv z)).1, ρ₀ • (euc4ToEuc2Prod (hInv z)).2)
    have h1_mem : (Φ_fl s.1, flipEuc2 flip_F s.2) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw := by
      refine ⟨hK_arc_sub_outer ⟨s.1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩
      rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy_U.2.2.2, hρ₀_pos]
      have hs_lt : ‖s.2‖ < r_out := by dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
      exact hs_lt.trans (hr_out_lt_sep.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hx2_in : x₂.1 ∈ U_outer_open := by
      by_contra hnot
      have hm_tube : m ∈ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_Fall)) := by
        have hm1 : m ∈ Φ_pipe '' U_pipe := ⟨hInv z, hy_U, hzm⟩
        exact Set.image_mono (Set.image_mono (Set.prod_mono_right
          (Metric.ball_subset_ball (hr_out_lt_sep.le.trans ((min_le_right _ _).trans (min_le_right _ _)))))) (hUtube_sub hm1)
      exact Set.disjoint_left.mp (hr_sep_Fall_disj hall) hm_tube ⟨x₂, hnot, hx₂⟩
    have h2_mem : (x₂.1, (0 : Euc 2)) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
      ⟨hUouter_sub_Kouter hx2_in, Metric.mem_ball_self hr_v0_raw_pos⟩
    have hEq_F : F.extMap (euc2ProdToEuc4 (Φ_fl s.1, flipEuc2 flip_F s.2)) = F.extMap (euc2ProdToEuc4 (x₂.1, 0)) := by
      have hL : Φ_pipe (hInv z) = F.extMap (euc2ProdToEuc4 (Φ_fl s.1, flipEuc2 flip_F s.2)) := by
        dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hL, hzm, ← hx₂]
      exact (F.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hs2_zero : s.2 = 0 := by
      have hfl := (Prod.mk.inj (hr_v0_outer_inj h1_mem h2_mem hEq_F)).2
      have := congrArg (flipEuc2 flip_F) hfl
      rwa [flipEuc2_involutive, flipEuc2_zero] at this
    have hq2_zero : ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ = 0 := by
      have hle : c_low * ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ ≤ 0 := by simpa [s, hs2_zero] using hann.1
      nlinarith only [hle, hc_low_pos, norm_nonneg (ρ₀ • (euc4ToEuc2Prod (hInv z)).2)]
    have hv_zero : (euc4ToEuc2Prod (hInv z)).2 = 0 :=
      smul_right_injective (Euc 2) hρ₀_pos.ne' ((norm_eq_zero.mp hq2_zero).trans (smul_zero _).symm)
    exact ⟨by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 0) hv_zero,
      by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 1) hv_zero⟩

/-- **Turnkey Single Guiding-Arc `PreparedFramedPipeReplacement` Theorem**:
Combines `swarmW07_exists_pipeData_along_arc` and `swarmW07_exists_preparedFramedPipeReplacement_regular`
to emit a complete regular framed pipe replacement `PreparedFramedPipeReplacement D_m D' g_m` along a
guiding arc on `F`, fixing `D.framing` verbatim outside `ball y_D ρ_cap` and avoiding `C_avoid`! -/
theorem swarmW07_exists_preparedFramedPipeReplacement_along_arc
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D x_start ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid) (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m D' : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_out : ℝ) (K_arc : Set (Euc 2)),
      T.x₀ = y_D ∧ T.ρ₀ < ρ_cap ∧ T.u₀ = u_g ∧ T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range g_m.core = Set.range g.core ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      PreparedFramedPipeReplacement D_m D' g_m ∧
      (∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ → D'.framing p = D_m.framing p) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2) - y_D‖ → D'.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing ∧
      IsCompact K_arc ∧ K_arc ⊆ OpenD2 \ Z ∧ 0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint T.pipeChart.imgBall C_avoid ∧
      ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
        Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
          T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2)) := by
  obtain ⟨D_m, g_m, T, r_supp, r_out, K_arc, hTx, hTρ, hr_cap, hTu, _, hTη,
      hDm_core, hDm_rng, _, _, hDm_out, hDm_bij, hgm_core, _, hgm_rng, hgm_bij,
      hK_cpt, hK_sub, _, _, hro_pos, hro_le, hImg_sub, hC_disj', hPA⟩ :=
    swarmW07_exists_pipeData_along_arc orient F hF_bij D hD_bij g hg_bij
      hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D hDF_eq hDF_transv u_g hgF_eq hgF_transv
      hF_arc_inj hC_cpt hC_disj hr_tube_max hρ_cap
  obtain ⟨D', hPrep, hD'_bij, hD'_rng, hD'_out, _⟩ :=
    swarmW07_exists_preparedFramedPipeReplacement_regular D_m g_m hDm_bij hgm_bij T hTη
  refine ⟨D_m, D', g_m, T, r_out, K_arc, hTx, hTρ.trans hr_cap, hTu, hTη,
    hDm_core, hgm_core, hgm_rng, hPrep, hD'_out, ?_, hD'_bij, ?_,
    hK_cpt, hK_sub, hro_pos, hro_le, hImg_sub, hC_disj'.mono_left hImg_sub, hPA⟩
  · intro p hp
    rw [hD'_out p (by rw [hTx]; linarith), hDm_out p (by linarith)]
  · exact hD'_rng.trans (Set.union_subset_union (Set.union_subset_union_left _ hDm_rng) hgm_rng)

/-- **Turnkey Multi-Arc Sequential `PreparedFramedPipeReplacement` Chain**:
Given `n` pairwise-disjoint hit balls `Metric.closedBall (y j) (ρ_cap j)` on `D₀` with guiding arcs
along `F j` into target spheres `g j` avoiding compact sets `C_avoid j`, produces ONE aligned start disc
`D_all` (`D_all.core = D₀.core`, `D_all.framing p = D₀.framing p` outside `⋃ j, ball (y j) (ρ_cap j)`),
target spheres `g_m j` (`Set.range (g_m j).core = Set.range (g j).core`), AND a COMPLETE sequential
`PreparedFramedPipeReplacement` chain `D 0 = D_all → D 1 → ... → D n` with full `bij_fderiv` at every
step, explicit central-ball `SmoothPipeTubingData`, and tube/obstacle control! -/
theorem swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_D : FramedDiskBoundary M K}
    (D₀ : CInfFramedDisc b_D)
    (hD₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) (handleToEuc4 p)))
    (n : ℕ)
    {b_F : Fin n → FramedDiskBoundary M K}
    (F : ∀ j : Fin n, CInfFramedDisc (b_F j))
    (hF_bij : ∀ j (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F j).extMap (handleToEuc4 p)) ∘ (F j).extMap) (handleToEuc4 p)))
    (g : Fin n → CInfFramedSphere M K)
    (hg_bij : ∀ j (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g j).framing (y, v)) ∘ sphereLocalFramedMap4D (g j) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (x_start x_end : Fin n → Euc 2)
    (hx_start : ∀ j, x_start j ∈ OpenD2) (hx_end : ∀ j, x_end j ∈ OpenD2) (hx_ne : ∀ j, x_start j ≠ x_end j)
    (Z : Fin n → Set (Euc 2)) (hZ_fin : ∀ j, (Z j).Finite)
    (hx_start_Z : ∀ j, x_start j ∉ Z j) (hx_end_Z : ∀ j, x_end j ∉ Z j)
    (y : Fin n → Euc 2) (hy : ∀ j, y j ∈ OpenD2)
    (ρ_cap : Fin n → ℝ) (hρ_pos : ∀ j, 0 < ρ_cap j)
    (hdisj_cap : Pairwise fun j l : Fin n =>
      Disjoint (Metric.closedBall (y j) (ρ_cap j)) (Metric.closedBall (y l) (ρ_cap l)))
    (hDF_eq : ∀ j, discCoreMap4D D₀ (y j) = discCoreMap4D (F j) (x_start j))
    (hDF_transv : ∀ j, manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D (F j)) (y j) (x_start j) ≠ 0)
    (u_g : Fin n → SphereS2)
    (hgF_eq : ∀ j, (g j).core (u_g j) = discCoreMap4D (F j) (x_end j))
    (hgF_transv : ∀ j, manifoldTransverseSign4D orient (discCoreMap4D (F j))
      (sphereLocalCoreMap4D (g j) (u_g j)) (x_end j) (sphereLocalCoord4D (u_g j)) ≠ 0)
    (hF_arc_inj : ∀ j (x₁ x₂ : Euc 2), x₁ ∈ OpenD2 \ Z j → x₂ ∈ OpenD2 \ Z j →
      discCoreMap4D (F j) x₁ = discCoreMap4D (F j) x₂ → x₁ = x₂)
    (C_avoid : Fin n → Set M) (hC_cpt : ∀ j, IsCompact (C_avoid j))
    (hC_disj : ∀ j, Disjoint (discCoreMap4D (F j) '' (OpenD2 \ Z j)) (C_avoid j))
    (r_tube_max : Fin n → ℝ) (hr_tube_max : ∀ j, 0 < r_tube_max j) :
    ∃ (D_all : CInfFramedDisc b_D) (g_m : Fin n → CInfFramedSphere M K)
      (D : ℕ → CInfFramedDisc b_D) (r_out : Fin n → ℝ) (K_arc : Fin n → Set (Euc 2)),
      D 0 = D_all ∧
      D_all.core = D₀.core ∧
      (∀ j, Set.range (g_m j).core = Set.range (g j).core ∧ Set.range (g_m j).framing ⊆ Set.range (g j).framing) ∧
      (∀ m ≤ n, ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((D m).extMap (handleToEuc4 p)) ∘ (D m).extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, (∀ j, ρ_cap j ≤ ‖(p.1 : Euc 2) - y j‖) → (D n).framing p = D₀.framing p) ∧
      (∀ (m : ℕ) (hm : m < n),
        ∃ Tm : SmoothPipeTubingData (D m) (g_m ⟨m, hm⟩),
          Tm.x₀ = y ⟨m, hm⟩ ∧ Tm.ρ₀ < ρ_cap ⟨m, hm⟩ ∧ Tm.u₀ = u_g ⟨m, hm⟩ ∧
          Tm.η ≤ swarmW04CEtaTube ∧
          Tm.pipeChart.imgBall ⊆ (F ⟨m, hm⟩).extMap ''
            (euc2ProdToEuc4 '' (K_arc ⟨m, hm⟩ ×ˢ Metric.ball (0 : Euc 2) (r_out ⟨m, hm⟩))) ∧
          Disjoint Tm.pipeChart.imgBall (C_avoid ⟨m, hm⟩) ∧
          (∀ p : StandardHandle, Tm.ρ₀ ≤ ‖(p.1 : Euc 2) - Tm.x₀‖ →
            (D (m + 1)).framing p = (D m).framing p) ∧
          (∀ p : StandardHandle, 1 / 2 * Tm.ρ₀ < ‖(p.1 : Euc 2) - Tm.x₀‖ →
            ‖(p.1 : Euc 2) - Tm.x₀‖ < Tm.ρ₀ →
            (D (m + 1)).framing p = Tm.pipeChart.scaledEmbed (modelFramedTube4D Tm.η
              (euc2ProdToEuc4 (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀), (p.2 : Euc 2))))) ∧
          (∀ p : StandardHandle, ‖(p.1 : Euc 2) - Tm.x₀‖ ≤ 1 / 2 * Tm.ρ₀ →
            (D (m + 1)).framing p =
              (g_m ⟨m, hm⟩).extMap (sphereReflectTo Tm.u₀ (sphereS2HemisphereMinus
                ((2 * Tm.latR)⁻¹ • (Tm.ρ₀⁻¹ • ((p.1 : Euc 2) - Tm.x₀)))),
                WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))) ∧
      (∀ j, IsCompact (K_arc j) ∧ K_arc j ⊆ OpenD2 \ Z j ∧ 0 < r_out j ∧ r_out j ≤ min 1 (r_tube_max j)) ∧
      Set.range (D n).framing ⊆ Set.range D₀.framing ∪
        ⋃ j : Fin n, ((F j).extMap '' (euc2ProdToEuc4 '' (K_arc j ×ˢ Metric.ball (0 : Euc 2) (r_out j))) ∪
          Set.range (g j).framing) := by
  have hloc (j : Fin n) :=
    swarmW07_exists_pipeData_along_arc orient (F j) (hF_bij j) D₀ hD₀_bij (g j) (hg_bij j)
      (hx_start j) (hx_end j) (hx_ne j) (hZ_fin j) (hx_start_Z j) (hx_end_Z j) (hy j)
      (hDF_eq j) (hDF_transv j) (u_g j) (hgF_eq j) (hgF_transv j) (hF_arc_inj j)
      (hC_cpt j) (hC_disj j) (hr_tube_max j) (hρ_pos j)
  choose D_loc g_m T_loc r_supp r_out K_arc
    hTx hTρ hr_cap hTu _ hTη hDm_core hDm_rng _ hDm_ext _ hDm_bij
    hgm_core _ hgm_rng hgm_bij hK_cpt hK_sub _ _ hro_pos hro_le hImg_sub hC_disj' _ using hloc
  obtain ⟨D_all, T_all, hDall_core, hDall_rng, hDall_out, hDall_bij, hdisj_all, hTall_eq⟩ :=
    swarmW07_glue_disjoint_pipeData D₀ n y ρ_cap hdisj_cap hD₀_bij D_loc g_m T_loc
      hTx (fun j => (hTρ j).trans (hr_cap j)) hDm_core hDm_bij
      (fun j => ⟨r_supp j, hTρ j, hr_cap j, hDm_ext j⟩) hDm_rng
  have hη_all : ∀ j : Fin n, (T_all j).η ≤ swarmW04CEtaTube := fun j => by
    rw [(hTall_eq j).2.2.2.2.1]; exact hTη j
  obtain ⟨D, hD0, _, hD_bij, hSteps, hDn_rng, hDn_out⟩ :=
    swarmW07_iterated_pipe_chain_of_disjoint D_all n g_m hDall_bij hgm_bij T_all hdisj_all hη_all
  refine ⟨D_all, g_m, D, r_out, K_arc, hD0, hDall_core, fun j => ⟨hgm_core j, hgm_rng j⟩, hD_bij, ?_, ?_,
    fun j => ⟨hK_cpt j, hK_sub j, hro_pos j, hro_le j⟩, ?_⟩
  · intro p hp
    rw [hDn_out p (fun j => by rw [(hTall_eq j).1, (hTall_eq j).2.1, hTx j]; linarith [hp j, hTρ j, hr_cap j]),
      hDall_out p hp]
  · intro m hm
    obtain ⟨Tm, hmx, hmρ, hmu, _, hmη, hmpc, h1, h2, h3⟩ := hSteps m hm
    have hEq := hTall_eq ⟨m, hm⟩
    refine ⟨Tm, hmx.trans (hEq.1.trans (hTx ⟨m, hm⟩)),
      by rw [hmρ, hEq.2.1]; exact (hTρ ⟨m, hm⟩).trans (hr_cap ⟨m, hm⟩),
      hmu.trans (hEq.2.2.1.trans (hTu ⟨m, hm⟩)),
      by rw [hmη, hEq.2.2.2.2.1]; exact hTη ⟨m, hm⟩,
      by rw [hmpc, hEq.2.2.2.2.2]; exact hImg_sub ⟨m, hm⟩,
      by rw [hmpc, hEq.2.2.2.2.2]; exact (hC_disj' ⟨m, hm⟩).mono_left (hImg_sub ⟨m, hm⟩),
      h1, h2, h3⟩
  · refine hDn_rng.trans (Set.union_subset_union hDall_rng (Set.iUnion_mono fun j => ?_))
    rw [(hTall_eq j).2.2.2.2.2]
    exact Set.union_subset_union (hImg_sub j) (hgm_rng j)

end GuidingArcPreparedPipe

#print axioms swarmW07_pipeChart_of_openBox
#print axioms swarmW07SqWide_eq_self
#print axioms swarmW07SqWide_norm_sq_le
#print axioms swarmW07SqWide_contDiff
#print axioms swarmW07_thin_disc_radial
#print axioms swarmW07_thin_sphere
#print axioms swarmW07_disc_match_all_w
#print axioms swarmW07_sphere_absorb_and_match_all_w
#print axioms swarmW07_fderiv_swarmW04CSq_of_norm_le_one
#print axioms swarmW07_single_bijective_fderiv
#print axioms swarmW07_exists_preparedFramedPipeReplacement_regular
#print axioms swarmW07_preparedFramedPipeReplacement_of_framing_eq
#print axioms swarmW07_multiExt_bijective_fderiv
#print axioms swarmW07_iterated_pipe_chain_of_disjoint
#print axioms swarmW07_glue_disjoint_pipeData
#print axioms swarmW07_exists_pipeData_along_arc
#print axioms swarmW07_exists_preparedFramedPipeReplacement_along_arc
#print axioms swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs

end Poincare4DModern.Core
