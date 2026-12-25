import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Explicit 3-Stage Nullhomotopy Contraction for `SmoothDoubleTubeNeckData`

Upgrades `D := N.toAnnularCInfFramedSphere` (for ANY `SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂`,
even when `G` is **NON-nullhomotopic** and **IMMERSED**!) into a genuine nullhomotopic
**`CInfFramedSphere M K`** with IDENTICAL `framing`, `core`, `sphereLocalCoreMap4D`,
`sphereLocalFramedMap4D`, and `bijective_fderiv`, using the smooth-across-`r = 1` caps
`smoothSouthCapDisk`, `smoothNorthCapDiskL`, `smoothSouthCapDiskL`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

section SmoothDoubleTubeNullhomotopy

private def clamp01_s3n (s : ℝ) : ℝ := max 0 (min 1 s)
private lemma continuous_clamp01_s3n : Continuous clamp01_s3n :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clamp01_s3n_nonneg (s : ℝ) : 0 ≤ clamp01_s3n s := le_max_left _ _
private lemma clamp01_s3n_le_one (s : ℝ) : clamp01_s3n s ≤ 1 := max_le zero_le_one (min_le_left _ _)
private lemma clamp01_s3n_eq_self {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp01_s3n s = s := by
  unfold clamp01_s3n; rw [min_eq_right h1, max_eq_right h0]
private lemma clamp01_s3n_of_le_zero {s : ℝ} (h0 : s ≤ 0) : clamp01_s3n s = 0 := by
  unfold clamp01_s3n; rw [min_eq_right (by linarith), max_eq_left h0]
private lemma clamp01_s3n_of_one_le {s : ℝ} (h1 : 1 ≤ s) : clamp01_s3n s = 1 := by
  unfold clamp01_s3n; rw [min_eq_left h1, max_eq_right zero_le_one]

private def pinchRad_s3n (z : ℝ) : ℝ := max 0 (16 * |z| - 1)
private def pinchHeight_s3n (z : ℝ) : ℝ := max (-1) (min 1 (-48 * z))
private def pinchNeckModel_s3n (z : ℝ) (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![pinchRad_s3n z * u 0, pinchRad_s3n z * u 1, 0, pinchHeight_s3n z]

private lemma continuous_pinchNeckModel_s3n :
    Continuous (fun p : ℝ × Euc 2 => pinchNeckModel_s3n p.1 p.2) := by
  have hrad : Continuous (fun p : ℝ × Euc 2 => pinchRad_s3n p.1) :=
    continuous_const.max ((continuous_const.mul (continuous_abs.comp continuous_fst)).sub continuous_const)
  have hht : Continuous (fun p : ℝ × Euc 2 => pinchHeight_s3n p.1) :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_fst))
  have hu0 : Continuous (fun p : ℝ × Euc 2 => p.2 0) := (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_snd
  have hu1 : Continuous (fun p : ℝ × Euc 2 => p.2 1) := (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_snd
  have hpi : Continuous (fun p : ℝ × Euc 2 =>
      ![pinchRad_s3n p.1 * p.2 0, pinchRad_s3n p.1 * p.2 1, (0 : ℝ), pinchHeight_s3n p.1]) :=
    continuous_pi fun i => match i with | 0 => hrad.mul hu0 | 1 => hrad.mul hu1 | 2 => continuous_const | 3 => hht
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi

private def azim2_s3n (w : Euc 3) : Euc 2 :=
  let ρ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  WithLp.toLp 2 ![w 0 / ρ, w 1 / ρ]

private lemma azim2_s3n_norm_le {w : Euc 3} : ‖azim2_s3n w‖ ≤ 1 := by
  by_cases hρ : 0 < w 0 ^ 2 + w 1 ^ 2
  · have hsq : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt hρ.le
    have hne : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [azim2_s3n, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsum : (w 0 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (w 1 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ^ 2 = 1 := by
      field_simp [hne]; rw [hsq]
    rw [hsum, Real.sqrt_one]
  · push Not at hρ
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have haz : azim2_s3n w = 0 := PiLp.ext fun i => match i with | 0 => by simp [azim2_s3n, h0] | 1 => by simp [azim2_s3n, h1]
    rw [haz, norm_zero]; exact zero_le_one

private lemma continuousOn_azim2_s3n :
    ContinuousOn (fun w : SphereS2 => azim2_s3n w.1) {w : SphereS2 | |w.1 2| ≤ 9 / 16} := by
  have hw0 : Continuous (fun w : SphereS2 => w.1 0) := (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
  have hw1 : Continuous (fun w : SphereS2 => w.1 1) := (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val
  have hρc : Continuous (fun w : SphereS2 => Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)) :=
    Real.continuous_sqrt.comp ((hw0.pow 2).add (hw1.pow 2))
  have hρne : ∀ w : SphereS2, |w.1 2| ≤ 9 / 16 → Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2) ≠ 0 := fun w hw => by
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    have hab := abs_le.mp hw; exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hpi : ContinuousOn (fun w : SphereS2 =>
      ![w.1 0 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2), w.1 1 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)])
      {w : SphereS2 | |w.1 2| ≤ 9 / 16} :=
    continuousOn_pi.mpr fun i => match i with
      | 0 => hw0.continuousOn.div hρc.continuousOn hρne
      | 1 => hw1.continuousOn.div hρc.continuousOn hρne
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp_continuousOn hpi

private lemma neckModelMapZ_core_at_pos_1_8_s3n {c ε : ℝ} {w : SphereS2} (hz : 2 * (w.1 2 - c) = 1 / 8) :
    neckModelMapZ c ε (w.1, 0) = WithLp.toLp 2 ![(azim2_s3n w.1) 0, (azim2_s3n w.1) 1, 0, -1] := by
  have hR : neckR (8⁻¹ : ℝ) = 1 := by unfold neckR; norm_num
  have hH : neckH (8⁻¹ : ℝ) = -1 := by
    unfold neckH
    rw [show (1 / 8 : ℝ) - 8⁻¹ = 0 by norm_num, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num
  refine PiLp.ext fun i => match i with
    | 0 => by simp [neckModelMapZ, azim2_s3n, hz, hR]
    | 1 => by simp [neckModelMapZ, azim2_s3n, hz, hR]
    | 2 => by simp [neckModelMapZ]
    | 3 => by simp [neckModelMapZ, hz, hH]

private lemma neckModelMapZ_core_at_neg_1_8_s3n {c ε : ℝ} {w : SphereS2} (hz : 2 * (w.1 2 - c) = -1 / 8) :
    neckModelMapZ c ε (w.1, 0) = WithLp.toLp 2 ![(azim2_s3n w.1) 0, (azim2_s3n w.1) 1, 0, 1] := by
  have hR : neckR (-1 / 8) = 1 := by unfold neckR; norm_num
  have hH : neckH (-1 / 8) = 1 := by
    unfold neckH
    rw [show (4 * ((1 / 8 : ℝ) - (-1 / 8))) = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]; norm_num
  refine PiLp.ext fun i => match i with
    | 0 => by simp [neckModelMapZ, azim2_s3n, hz, hR]
    | 1 => by simp [neckModelMapZ, azim2_s3n, hz, hR]
    | 2 => by simp [neckModelMapZ]
    | 3 => by simp [neckModelMapZ, hz, hH]

private lemma doubleCapNorth_at_9_16_s3n {w : SphereS2} (hz : w.1 2 = 9 / 16) :
    doubleCapNorth w.1 = smoothSouthCapDisk (azim2_s3n w.1) := by
  have h := smoothSouthCapDisk_eq_doubleCapNorth (w := w) (by linarith) (by linarith)
  have hr : neckR (2 * (w.1 2 - 1 / 2)) = 1 := by rw [hz]; unfold neckR; norm_num
  rw [hr] at h
  have harg : (WithLp.toLp 2 ![1 * (w.1 0 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)),
      1 * (w.1 1 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2))] : Euc 2) = azim2_s3n w.1 :=
    PiLp.ext fun i => match i with | 0 => by simp [azim2_s3n] | 1 => by simp [azim2_s3n]
  dsimp only at h; rw [harg] at h; exact h.symm

private lemma doubleBeltMid_at_7_16_s3n {w : SphereS2} (hz : w.1 2 = 7 / 16) :
    doubleBeltMid w.1 = smoothNorthCapDiskL (azim2_s3n w.1) := by
  have h := smoothNorthCapDiskL_eq_doubleBeltMid (w := w) (by linarith) (by linarith)
  have hr : neckR (2 * (w.1 2 - 1 / 2)) = 1 := by rw [hz]; unfold neckR; norm_num
  rw [hr] at h
  have harg : (WithLp.toLp 2 ![1 * (w.1 0 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)),
      1 * (w.1 1 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2))] : Euc 2) = azim2_s3n w.1 :=
    PiLp.ext fun i => match i with | 0 => by simp [azim2_s3n] | 1 => by simp [azim2_s3n]
  dsimp only at h; rw [harg] at h; exact h.symm

private lemma doubleBeltMid_at_neg_7_16_s3n {w : SphereS2} (hz : w.1 2 = -7 / 16) :
    doubleBeltMid w.1 = smoothSouthCapDiskL (azim2_s3n w.1) := by
  have h := smoothSouthCapDiskL_eq_doubleBeltMid (w := w) (by linarith) (by linarith)
  have hr : neckR (2 * (w.1 2 + 1 / 2)) = 1 := by rw [hz]; unfold neckR; norm_num
  rw [hr] at h
  have harg : (WithLp.toLp 2 ![1 * (w.1 0 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)),
      1 * (w.1 1 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2))] : Euc 2) = azim2_s3n w.1 :=
    PiLp.ext fun i => match i with | 0 => by simp [azim2_s3n] | 1 => by simp [azim2_s3n]
  dsimp only at h; rw [harg] at h; exact h.symm

private lemma doubleCapSouth_at_neg_9_16_s3n {w : SphereS2} (hz : w.1 2 = -9 / 16) :
    doubleCapSouth w.1 = reflectZEuc3CLE (smoothSouthCapDisk (azim2_s3n w.1)) := by
  have h := reflectZ_smoothSouthCapDisk_eq_doubleCapSouth (w := w) (by linarith) (by linarith)
  have hr : neckR (2 * (w.1 2 + 1 / 2)) = 1 := by rw [hz]; unfold neckR; norm_num
  rw [hr] at h
  have harg : (WithLp.toLp 2 ![1 * (w.1 0 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)),
      1 * (w.1 1 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2))] : Euc 2) = azim2_s3n w.1 :=
    PiLp.ext fun i => match i with | 0 => by simp [azim2_s3n] | 1 => by simp [azim2_s3n]
  dsimp only at h; rw [harg] at h; exact h.symm

private lemma doubleCapNorth_mem_sphere_of_ge_s3n {w : SphereS2} (hw : 9 / 16 ≤ w.1 2) :
    doubleCapNorth w.1 ∈ SphereS2 := by
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact doubleCapNorth_mem_sphere hlt
  · rw [doubleCapNorth_at_9_16_s3n heq.symm]
    exact smoothSouthCapDisk_mem_sphere_closedD2 ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩

private lemma doubleBeltMid_mem_sphere_of_le_s3n {w : SphereS2} (hw : |w.1 2| ≤ 7 / 16) :
    doubleBeltMid w.1 ∈ SphereS2 := by
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact doubleBeltMid_mem_sphere hlt
  · rcases eq_or_eq_neg_of_abs_eq heq with hp | hn
    · rw [doubleBeltMid_at_7_16_s3n hp]
      exact smoothNorthCapDiskL_mem_sphere_closedD2 ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩
    · rw [doubleBeltMid_at_neg_7_16_s3n (by linarith)]
      exact smoothSouthCapDiskL_mem_sphere_closedD2 ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩

private def capGVec_s3n (w : SphereS2) : Euc 3 :=
  if 9 / 16 < w.1 2 then doubleCapNorth w.1
  else smoothSouthCapDisk (clamp01_s3n (32 * w.1 2 - 17) • azim2_s3n w.1)

private lemma capGVec_s3n_mem_sphere {w : SphereS2} (_hw : 17 / 32 ≤ w.1 2) : capGVec_s3n w ∈ SphereS2 := by
  unfold capGVec_s3n; split_ifs with h9
  · exact doubleCapNorth_mem_sphere h9
  · exact smoothSouthCapDisk_mem_sphere_closedD2 ⟨_, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
      have h1 := clamp01_s3n_le_one (32 * w.1 2 - 17); have h2 : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
      nlinarith [norm_nonneg (azim2_s3n w.1)]⟩

private lemma capGVec_s3n_at_17_32 {w : SphereS2} (hw : w.1 2 = 17 / 32) :
    capGVec_s3n w = southPoleS2.1 := by
  unfold capGVec_s3n; rw [ite_eq_right (by linarith), hw]
  rw [show (32 * (17 / 32 : ℝ) - 17) = 0 by norm_num, clamp01_s3n_of_le_zero le_rfl, zero_smul, smoothSouthCapDisk_zero]

private lemma continuousOn_capGVec_s3n : ContinuousOn capGVec_s3n {w : SphereS2 | 17 / 32 ≤ w.1 2} := by
  have hz : Continuous (fun w : SphereS2 => w.1 2) := (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val
  let A : Set SphereS2 := {w | 17 / 32 ≤ w.1 2 ∧ w.1 2 ≤ 9 / 16}
  let B : Set SphereS2 := {w | 9 / 16 ≤ w.1 2}
  have hcov : {w : SphereS2 | 17 / 32 ≤ w.1 2} = A ∪ B := by
    ext w; simp only [A, B, mem_union, mem_ofPred_eq]; constructor
    · intro h; rcases le_total (w.1 2) (9 / 16) with hle | hge
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr hge
    · rintro (⟨h, _⟩ | h); exact h; linarith
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_le continuous_const hz).inter (isClosed_le hz continuous_const)) (isClosed_le continuous_const hz)
  · have hA_sub : A ⊆ {w : SphereS2 | |w.1 2| ≤ 9 / 16} := fun w hw => abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    have hu : ContinuousOn (fun w : SphereS2 => clamp01_s3n (32 * w.1 2 - 17) • azim2_s3n w.1) A :=
      ((continuous_clamp01_s3n.comp ((continuous_const.mul hz).sub continuous_const)).continuousOn).smul
        (continuousOn_azim2_s3n.mono hA_sub)
    have hsc_dom : ContinuousOn smoothSouthCapDisk {u : Euc 2 | ‖u‖ < 3} :=
      fun u hu => (contDiffAt_smoothSouthCapDisk hu).continuousAt.continuousWithinAt
    have hsc : ContinuousOn (fun w : SphereS2 => smoothSouthCapDisk (clamp01_s3n (32 * w.1 2 - 17) • azim2_s3n w.1)) A :=
      hsc_dom.comp hu fun w _ => by
        change ‖clamp01_s3n (32 * w.1 2 - 17) • azim2_s3n w.1‖ < 3
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
        have h1 := clamp01_s3n_le_one (32 * w.1 2 - 17); have h2 : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
        nlinarith [norm_nonneg (azim2_s3n w.1)]
    refine hsc.congr fun w hw => ?_
    unfold capGVec_s3n; rw [ite_eq_right (not_lt.mpr hw.2)]
  · have hB_cd : ContinuousOn (fun w : SphereS2 => doubleCapNorth w.1) B := fun w hw => by
      have hw' : 9 / 16 ≤ w.1 2 := hw
      rcases lt_or_eq_of_le hw' with hlt | heq
      · exact ((contDiffAt_doubleCapNorth hlt).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
      · -- `doubleCapNorth` is smooth even at `9/16` via `doubleCapLatNorth` and `doubleCapScaleNorth`!
        -- Wait: `doubleCapScaleNorth` is `√((1 - doubleCapLatNorth z²) / (1 - z²))`, smooth at `9/16`!
        have h1 : ContinuousAt doubleCapLatNorth (w.1 2) := contDiff_doubleCapLatNorth.continuous.continuousAt
        have hsc_at : ContinuousAt doubleCapScaleNorth (w.1 2) := by
          have hev : doubleCapScaleNorth =ᶠ[𝓝 (w.1 2)] fun t => Real.sqrt ((1 - doubleCapLatNorth t ^ 2) / (1 - t ^ 2)) := by
            filter_upwards [Iio_mem_nhds (show w.1 2 < 7 / 8 by linarith)] with t ht
            unfold doubleCapScaleNorth; exact ite_eq_right (not_le.mpr (mem_Iio.mp ht))
          have h1z : (1 - w.1 2 ^ 2) ≠ 0 := by rw [← heq]; norm_num
          exact (Real.continuous_sqrt.continuousAt.comp
            (((continuousAt_const.sub (h1.pow 2)).div (continuousAt_const.sub (continuousAt_id.pow 2)) h1z))).congr hev.symm
        have h0 : ContinuousAt (fun x : SphereS2 => x.1 0) w := (PiLp.continuous_apply 2 _ 0).continuousAt.comp continuous_subtype_val.continuousAt
        have h1' : ContinuousAt (fun x : SphereS2 => x.1 1) w := (PiLp.continuous_apply 2 _ 1).continuousAt.comp continuous_subtype_val.continuousAt
        have h2 : ContinuousAt (fun x : SphereS2 => x.1 2) w := hz.continuousAt
        have hpi : ContinuousAt (fun x : SphereS2 => ![doubleCapScaleNorth (x.1 2) * x.1 0, doubleCapScaleNorth (x.1 2) * x.1 1, doubleCapLatNorth (x.1 2)]) w :=
          continuousAt_pi.mpr fun i => match i with
            | 0 => (ContinuousAt.comp (f := fun x : SphereS2 => x.1 2) hsc_at h2).mul h0
            | 1 => (ContinuousAt.comp (f := fun x : SphereS2 => x.1 2) hsc_at h2).mul h1'
            | 2 => ContinuousAt.comp (f := fun x : SphereS2 => x.1 2) h1 h2
        exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.continuousAt.comp hpi).continuousWithinAt
    refine hB_cd.congr fun w hw => ?_
    dsimp only; unfold capGVec_s3n; split_ifs with h9
    · rfl
    · have heq : w.1 2 = 9 / 16 := le_antisymm (not_lt.mp h9) hw
      rw [doubleCapNorth_at_9_16_s3n heq, heq, show (32 * (9 / 16 : ℝ) - 17) = 1 by norm_num,
        clamp01_s3n_of_one_le le_rfl, one_smul]

private def capLVec_s3n (w : SphereS2) : Euc 3 :=
  if 7 / 16 ≤ w.1 2 then smoothNorthCapDiskL (clamp01_s3n (15 - 32 * w.1 2) • azim2_s3n w.1)
  else if -7 / 16 ≤ w.1 2 then doubleBeltMid w.1
  else smoothSouthCapDiskL (clamp01_s3n (32 * w.1 2 + 15) • azim2_s3n w.1)

private lemma capLVec_s3n_mem_sphere {w : SphereS2} (hw : |w.1 2| ≤ 15 / 32) : capLVec_s3n w ∈ SphereS2 := by
  unfold capLVec_s3n; split_ifs with h1 h2
  · exact smoothNorthCapDiskL_mem_sphere_closedD2 ⟨_, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
      have ha := clamp01_s3n_le_one (15 - 32 * w.1 2); have hb : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
      nlinarith [norm_nonneg (azim2_s3n w.1)]⟩
  · exact doubleBeltMid_mem_sphere_of_le_s3n (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact smoothSouthCapDiskL_mem_sphere_closedD2 ⟨_, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
      have ha := clamp01_s3n_le_one (32 * w.1 2 + 15); have hb : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
      nlinarith [norm_nonneg (azim2_s3n w.1)]⟩

private lemma capLVec_s3n_at_15_32 {w : SphereS2} (hw : w.1 2 = 15 / 32) : capLVec_s3n w = northPoleS2.1 := by
  unfold capLVec_s3n; rw [ite_eq_left (by linarith), hw, show (15 - 32 * (15 / 32 : ℝ)) = 0 by norm_num,
    clamp01_s3n_of_le_zero le_rfl, zero_smul, smoothNorthCapDiskL_zero]

private lemma capLVec_s3n_at_neg_15_32 {w : SphereS2} (hw : w.1 2 = -15 / 32) : capLVec_s3n w = southPoleS2.1 := by
  unfold capLVec_s3n; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), hw,
    show (32 * (-15 / 32 : ℝ) + 15) = 0 by norm_num, clamp01_s3n_of_le_zero le_rfl, zero_smul, smoothSouthCapDiskL_zero]

private lemma continuousOn_capLVec_s3n : ContinuousOn capLVec_s3n {w : SphereS2 | |w.1 2| ≤ 15 / 32} := by
  have hz : Continuous (fun w : SphereS2 => w.1 2) := (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val
  let A : Set SphereS2 := {w | 7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 15 / 32}
  let B : Set SphereS2 := {w | -7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 7 / 16}
  let C : Set SphereS2 := {w | -15 / 32 ≤ w.1 2 ∧ w.1 2 ≤ -7 / 16}
  have hcov : {w : SphereS2 | |w.1 2| ≤ 15 / 32} = A ∪ (B ∪ C) := by
    ext w; simp only [A, B, C, mem_union, mem_ofPred_eq, abs_le]; constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : 7 / 16 ≤ w.1 2
      · exact Or.inl ⟨ha, h2⟩
      · by_cases hb : -7 / 16 ≤ w.1 2
        · exact Or.inr (Or.inl ⟨hb, (not_le.mp ha).le⟩)
        · exact Or.inr (Or.inr ⟨by linarith, (not_le.mp hb).le⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hA : IsClosed A := (isClosed_le continuous_const hz).inter (isClosed_le hz continuous_const)
  have hB : IsClosed B := (isClosed_le continuous_const hz).inter (isClosed_le hz continuous_const)
  have hC : IsClosed C := (isClosed_le continuous_const hz).inter (isClosed_le hz continuous_const)
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hC) hA (hB.union hC)
  · have hsub : A ⊆ {w : SphereS2 | |w.1 2| ≤ 9 / 16} := fun w hw => by
      change 7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 15 / 32 at hw
      show |w.1 2| ≤ 9 / 16
      exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hu : ContinuousOn (fun w : SphereS2 => clamp01_s3n (15 - 32 * w.1 2) • azim2_s3n w.1) A :=
      ((continuous_clamp01_s3n.comp (continuous_const.sub (continuous_const.mul hz))).continuousOn).smul
        (continuousOn_azim2_s3n.mono hsub)
    have hc_dom : ContinuousOn smoothNorthCapDiskL {u : Euc 2 | ‖u‖ < 3} :=
      fun u hu => (contDiffAt_smoothNorthCapDiskL hu).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun w : SphereS2 => smoothNorthCapDiskL (clamp01_s3n (15 - 32 * w.1 2) • azim2_s3n w.1)) A :=
      hc_dom.comp hu fun w _ => by
        change ‖clamp01_s3n (15 - 32 * w.1 2) • azim2_s3n w.1‖ < 3
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
        have ha := clamp01_s3n_le_one (15 - 32 * w.1 2); have hb : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
        nlinarith [norm_nonneg (azim2_s3n w.1)]
    exact hc.congr fun w hw => by unfold capLVec_s3n; exact ite_eq_left hw.1
  · have hc : ContinuousOn (fun w : SphereS2 => doubleBeltMid w.1) B := fun w hw => by
      change -7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 7 / 16 at hw
      have h1z : (1 - w.1 2 ^ 2) ≠ 0 := by nlinarith [hw.1, hw.2]
      have hsc_at : ContinuousAt doubleBeltScale (w.1 2) :=
        Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).div
          (continuousAt_const.sub (continuousAt_id.pow 2)) h1z)
      have h0 : ContinuousAt (fun x : SphereS2 => x.1 0) w := (PiLp.continuous_apply 2 _ 0).continuousAt.comp continuous_subtype_val.continuousAt
      have h1 : ContinuousAt (fun x : SphereS2 => x.1 1) w := (PiLp.continuous_apply 2 _ 1).continuousAt.comp continuous_subtype_val.continuousAt
      have h2 : ContinuousAt (fun x : SphereS2 => x.1 2) w := hz.continuousAt
      have hpi : ContinuousAt (fun x : SphereS2 => ![doubleBeltScale (x.1 2) * x.1 0, doubleBeltScale (x.1 2) * x.1 1, 2 * x.1 2]) w :=
        continuousAt_pi.mpr fun i => match i with
          | 0 => (ContinuousAt.comp (f := fun x : SphereS2 => x.1 2) hsc_at h2).mul h0
          | 1 => (ContinuousAt.comp (f := fun x : SphereS2 => x.1 2) hsc_at h2).mul h1
          | 2 => continuousAt_const.mul h2
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.continuousAt.comp hpi).continuousWithinAt
    refine hc.congr fun w hw => ?_
    dsimp only; unfold capLVec_s3n; split_ifs with h1 h2
    · have heq : w.1 2 = 7 / 16 := le_antisymm hw.2 h1
      rw [doubleBeltMid_at_7_16_s3n heq, heq, show (15 - 32 * (7 / 16 : ℝ)) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, one_smul]
    · rfl
    · exact False.elim (h2 hw.1)
  · have hsub : C ⊆ {w : SphereS2 | |w.1 2| ≤ 9 / 16} := fun w hw => by
      change -15 / 32 ≤ w.1 2 ∧ w.1 2 ≤ -7 / 16 at hw
      show |w.1 2| ≤ 9 / 16
      exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hu : ContinuousOn (fun w : SphereS2 => clamp01_s3n (32 * w.1 2 + 15) • azim2_s3n w.1) C :=
      ((continuous_clamp01_s3n.comp ((continuous_const.mul hz).add continuous_const)).continuousOn).smul
        (continuousOn_azim2_s3n.mono hsub)
    have hc_dom : ContinuousOn smoothSouthCapDiskL {u : Euc 2 | ‖u‖ < 3} :=
      fun u hu => (contDiffAt_smoothSouthCapDiskL hu).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun w : SphereS2 => smoothSouthCapDiskL (clamp01_s3n (32 * w.1 2 + 15) • azim2_s3n w.1)) C :=
      hc_dom.comp hu fun w _ => by
        change ‖clamp01_s3n (32 * w.1 2 + 15) • azim2_s3n w.1‖ < 3
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
        have ha := clamp01_s3n_le_one (32 * w.1 2 + 15); have hb : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
        nlinarith [norm_nonneg (azim2_s3n w.1)]
    refine hc.congr fun w hw => ?_
    dsimp only; unfold capLVec_s3n; rw [ite_eq_right (by linarith [hw.2])]
    split_ifs with h2
    · have heq : w.1 2 = -7 / 16 := le_antisymm hw.2 h2
      rw [doubleBeltMid_at_neg_7_16_s3n heq, heq, show (32 * (-7 / 16 : ℝ) + 15) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, one_smul]
    · rfl

private def scV_s3n (v : Euc 2) (hv : ‖v‖ ≤ 1) (c : ℝ) : ClosedD2 :=
  ⟨clamp01_s3n c • v, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
    have h1 := clamp01_s3n_le_one c; nlinarith [norm_nonneg v]⟩

private def scB3_s3n (c : ℝ) (s : SphereS2) : Metric.closedBall (0 : Euc 3) 1 :=
  ⟨clamp01_s3n c • s.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _),
      mem_sphere_zero_iff_norm.mp s.2, mul_one]; exact clamp01_s3n_le_one c⟩

private lemma homotopy_trans_s3n {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × X, Y)) (hmatch : ∀ x, H₁ (1, x) = H₂ (0, x)) :
    ∃ H : C(unitInterval × X, Y), (∀ x, H (0, x) = H₁ (0, x)) ∧ (∀ x, H (1, x) = H₂ (1, x)) := by
  let f : unitInterval × X → Y := fun p =>
    if p.1.1 ≤ 1 / 2 then H₁ (⟨clamp01_s3n (2 * p.1.1), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩, p.2)
    else H₂ (⟨clamp01_s3n (2 * p.1.1 - 1), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩, p.2)
  have hf_c : Continuous f := by
    have ht : Continuous (fun p : unitInterval × X => p.1.1) := continuous_subtype_val.comp continuous_fst
    have hc1 : Continuous (fun p : unitInterval × X => H₁ (⟨clamp01_s3n (2 * p.1.1), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩, p.2)) :=
      H₁.continuous.comp ((Continuous.subtype_mk (continuous_clamp01_s3n.comp (continuous_const.mul ht)) _).prodMk continuous_snd)
    have hc2 : Continuous (fun p : unitInterval × X => H₂ (⟨clamp01_s3n (2 * p.1.1 - 1), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩, p.2)) :=
      H₂.continuous.comp ((Continuous.subtype_mk (continuous_clamp01_s3n.comp ((continuous_const.mul ht).sub continuous_const)) _).prodMk continuous_snd)
    refine Continuous.if_le hc1 hc2 ht continuous_const fun p hp => ?_
    have h1 : (⟨clamp01_s3n (2 * p.1.1), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩ : unitInterval) = 1 :=
      Subtype.ext (by rw [hp]; norm_num; exact clamp01_s3n_of_one_le le_rfl)
    have h2 : (⟨clamp01_s3n (2 * p.1.1 - 1), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩ : unitInterval) = 0 :=
      Subtype.ext (by rw [hp]; norm_num; exact clamp01_s3n_of_le_zero le_rfl)
    rw [h1, h2, hmatch]
  refine ⟨⟨f, hf_c⟩, fun x => ?_, fun x => ?_⟩
  · change f (0, x) = H₁ (0, x); dsimp only [f]; rw [ite_eq_left (by norm_num)]
    congr 1; exact Prod.ext (Subtype.ext (by simp [clamp01_s3n_of_le_zero])) rfl
  · change f (1, x) = H₂ (1, x); dsimp only [f]; rw [ite_eq_right (by norm_num)]
    congr 1; exact Prod.ext (Subtype.ext (by norm_num; exact clamp01_s3n_of_one_le le_rfl)) rfl

private lemma nullhomotopy_ball_of_homotopy_const_s3n {M : Type*} [TopologicalSpace M]
    {g : SphereS2 → M} {m₀ : M} (H : C(unitInterval × SphereS2, M))
    (h0 : ∀ w, H (0, w) = g w) (h1 : ∀ w, H (1, w) = m₀) :
    ∃ F : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, F ⟨w.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = g w := by
  let Ffun : Metric.closedBall (0 : Euc 3) 1 → M := fun x =>
    if hx : x.1 = 0 then m₀
    else H (⟨1 - ‖x.1‖, sub_nonneg.mpr (mem_closedBall_zero_iff.mp x.2), sub_le_self 1 (norm_nonneg _)⟩,
      ⟨unitVec3 x.1, unitVec3_mem_sphere hx⟩)
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x.1 = 0
    · rw [ContinuousAt]
      have hFx : Ffun x = m₀ := by dsimp only [Ffun]; exact dite_eq_left hx
      rw [hFx]
      intro U hU
      -- By tube lemma on compact `SphereS2`, there is `ε > 0` with `H ([1 - ε, 1] × SphereS2) ⊆ U`!
      obtain ⟨V, hVU, hV_open, hmV⟩ := mem_nhds_iff.mp hU
      have hpre_open : IsOpen (H ⁻¹' V) := hV_open.preimage H.continuous
      have hslice : ({(1 : unitInterval)} : Set unitInterval) ×ˢ (Set.univ : Set SphereS2) ⊆ H ⁻¹' V := by
        rintro ⟨t, w⟩ ⟨ht, _⟩
        dsimp only at ht
        rw [mem_singleton_iff.mp ht]
        show H (1, w) ∈ V
        rw [h1 w]
        exact hmV
      have hcomp_s2 : IsCompact (Set.univ : Set SphereS2) := isCompact_univ
      obtain ⟨W, V2, hW_open, _hV2_open, h1W, hV2_sub, hWsub⟩ :=
        generalized_tube_lemma isCompact_singleton hcomp_s2 hpre_open hslice
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open 1 (h1W rfl)
      have hnh : {y : Metric.closedBall (0 : Euc 3) 1 | ‖y.1‖ < δ} ∈ 𝓝 x :=
        (isOpen_Iio.preimage (continuous_norm.comp continuous_subtype_val)).mem_nhds (by change ‖x.1‖ < δ; rw [hx, norm_zero]; exact hδ_pos)
      rw [Filter.mem_map]
      filter_upwards [hnh] with y hy
      change Ffun y ∈ U
      dsimp only [Ffun]; split_ifs with hy0
      · exact hVU hmV
      · have hdist : dist (⟨1 - ‖y.1‖, sub_nonneg.mpr (mem_closedBall_zero_iff.mp y.2), sub_le_self 1 (norm_nonneg _)⟩ : unitInterval) 1 < δ := by
          rw [Subtype.dist_eq, Real.dist_eq]; change |(1 - ‖y.1‖) - 1| < δ
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (norm_nonneg _)]; exact hy
        exact hVU (hWsub ⟨hδ_sub hdist, hV2_sub trivial⟩)
    · have hopen : IsOpen {y : Metric.closedBall (0 : Euc 3) 1 | y.1 ≠ 0} :=
        isOpen_ne.preimage continuous_subtype_val
      have hev : Ffun =ᶠ[𝓝 x] fun y =>
          H (⟨clamp01_s3n (1 - ‖y.1‖), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩,
            if hy : y.1 = 0 then northPoleS2 else ⟨unitVec3 y.1, unitVec3_mem_sphere hy⟩) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        have h1 : 0 ≤ 1 - ‖y.1‖ := sub_nonneg.mpr (mem_closedBall_zero_iff.mp y.2)
        have h2 : 1 - ‖y.1‖ ≤ 1 := sub_le_self 1 (norm_nonneg _)
        dsimp only [Ffun]; rw [dite_eq_right hy, dite_eq_right hy]
        congr 1; exact Prod.ext (Subtype.ext (clamp01_s3n_eq_self h1 h2).symm) rfl
      have hc_t : ContinuousAt (fun y : Metric.closedBall (0 : Euc 3) 1 =>
          (⟨clamp01_s3n (1 - ‖y.1‖), clamp01_s3n_nonneg _, clamp01_s3n_le_one _⟩ : unitInterval)) x :=
        (Continuous.subtype_mk (continuous_clamp01_s3n.comp
          (continuous_const.sub (continuous_norm.comp continuous_subtype_val))) _).continuousAt
      have hc_u : ContinuousAt (fun y : Metric.closedBall (0 : Euc 3) 1 =>
          (if hy : y.1 = 0 then northPoleS2 else ⟨unitVec3 y.1, unitVec3_mem_sphere hy⟩ : SphereS2)) x := by
        have h1 : ContinuousAt (fun y : Metric.closedBall (0 : Euc 3) 1 => unitVec3 y.1) x :=
          (contDiffAt_unitVec3 hx).continuousAt.comp continuous_subtype_val.continuousAt
        have hevu : (fun y : Metric.closedBall (0 : Euc 3) 1 =>
            (if hy : y.1 = 0 then northPoleS2 else ⟨unitVec3 y.1, unitVec3_mem_sphere hy⟩ : SphereS2).1) =ᶠ[𝓝 x]
            fun y => unitVec3 y.1 := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          rw [dite_eq_right hy]
        exact Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr (h1.congr hevu.symm)
      exact (H.continuous.continuousAt.comp (hc_t.prodMk hc_u)).congr hev.symm
  refine ⟨⟨Ffun, hF_cont⟩, fun w => ?_⟩
  have hne : w.1 ≠ 0 := fun h0 => by have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; exact zero_ne_one h
  change Ffun _ = g w; dsimp only [Ffun]; rw [dite_eq_right hne]
  have hn : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have h0_eq : (⟨1 - ‖w.1‖, sub_nonneg.mpr (le_of_eq hn), sub_le_self 1 (norm_nonneg _)⟩ : unitInterval) = 0 :=
    Subtype.ext (by simp [hn])
  have hu_eq : (⟨unitVec3 w.1, unitVec3_mem_sphere hne⟩ : SphereS2) = w := Subtype.ext (unitVec3_of_mem_sphere w.2)
  rw [h0_eq, hu_eq, h0 w]

set_option maxHeartbeats 1600000 in
/-- **Explicit 3-Stage Nullhomotopy Contraction (`smoothDoubleTube_nullhomotopic_4d`)**:
Contracts `N.toAnnularCInfFramedSphere.core : SphereS2 → M` to a point even when `G` is
**NON-nullhomotopic** and **IMMERSED**! -/
theorem smoothDoubleTube_nullhomotopic_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    ∃ H : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, H ⟨w.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = N.toAnnularCInfFramedSphere.core w := by
  let D := N.toAnnularCInfFramedSphere
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
  have hv₁_le : ‖v₁‖ ≤ 1 := by linarith
  have hv₂_le : ‖v₂‖ ≤ 1 := by linarith
  have hne_s : ∀ w : SphereS2, w.1 ≠ 0 := fun w h0 => by
    have hn := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  -- Core evaluation across the 5 closed bands
  have h0_le : ‖(0 : Euc 2)‖ ≤ 1 + 1 / 16 := by rw [norm_zero]; norm_num
  have hD_neck1 : ∀ w : SphereS2, 7 / 16 ≤ w.1 2 → w.1 2 ≤ 9 / 16 →
      D.core w = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, 0)) := fun w h1 h2 => by
    change N.extMapRaw (w.1, 0) = _
    rw [N.extMapRaw_eq_neck1 (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; linarith)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith) h0_le, unitVec3_of_mem_sphere w.2]
  have hD_neck2 : ∀ w : SphereS2, -9 / 16 ≤ w.1 2 → w.1 2 ≤ -7 / 16 →
      D.core w = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, 0)) := fun w h1 h2 => by
    change N.extMapRaw (w.1, 0) = _
    rw [N.extMapRaw_eq_neck2 (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; linarith)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith) h0_le, unitVec3_of_mem_sphere w.2]
  have hD_ge9 : ∀ w : SphereS2, (hw : 9 / 16 ≤ w.1 2) →
      D.core w = gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere_of_ge_s3n hw⟩ := fun w hw => by
    rcases lt_or_eq_of_le hw with hlt | heq
    · change N.extMapRaw (w.1, 0) = _
      rw [N.extMapRaw_eq_north (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; exact hlt) h0_le, unitVec3_of_mem_sphere w.2]
      exact gPos.extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere_of_ge_s3n hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    · rw [hD_neck1 w (by linarith) (by linarith), neckModelMapZ_core_at_pos_1_8_s3n (by linarith),
        N.cap_gPos ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩]
      congr 1; exact Subtype.ext (doubleCapNorth_at_9_16_s3n heq.symm).symm
  have hD_mid7 : ∀ w : SphereS2, (hw : |w.1 2| ≤ 7 / 16) →
      D.core w = L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere_of_le_s3n hw⟩ := fun w hw => by
    rcases lt_or_eq_of_le hw with hlt | heq
    · have hab := abs_lt.mp hlt
      change N.extMapRaw (w.1, 0) = _
      rw [N.extMapRaw_eq_mid (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; linarith [hab.1])
        (by rw [unitVec3_of_mem_sphere w.2]; exact hab.2) h0_le, unitVec3_of_mem_sphere w.2]
      exact L.extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere_of_le_s3n hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    · rcases eq_or_eq_neg_of_abs_eq heq with hp | hn
      · rw [hD_neck1 w (by linarith) (by linarith), neckModelMapZ_core_at_neg_1_8_s3n (by linarith),
          N.cap_L_north ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩]
        congr 1; exact Subtype.ext (doubleBeltMid_at_7_16_s3n hp).symm
      · rw [hD_neck2 w (by linarith) (by linarith), neckModelMapZ_core_at_pos_1_8_s3n (by linarith),
          N.cap_L_south ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩]
        congr 1; exact Subtype.ext (doubleBeltMid_at_neg_7_16_s3n (by linarith)).symm
  have hD_le9 : ∀ w : SphereS2, (hw : w.1 2 ≤ -9 / 16) →
      D.core w = gNeg.core ⟨doubleCapSouth w.1,
        (reflectZSphereS2 ⟨doubleCapNorth (reflectZSphereS2 w).1,
          doubleCapNorth_mem_sphere_of_ge_s3n (by change 9 / 16 ≤ -w.1 2; linarith)⟩).2⟩ := fun w hw => by
    rcases lt_or_eq_of_le hw with hlt | heq
    · change N.extMapRaw (w.1, 0) = _
      rw [N.extMapRaw_eq_south (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; exact hlt) h0_le, unitVec3_of_mem_sphere w.2]
      exact gNeg.extMap_eq ⟨doubleCapSouth w.1, _⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    · rw [hD_neck2 w (by linarith) (by linarith), neckModelMapZ_core_at_neg_1_8_s3n (by linarith),
        N.cap_gNeg ⟨azim2_s3n w.1, mem_closedBall_zero_iff.mpr azim2_s3n_norm_le⟩]
      congr 1; exact Subtype.ext (doubleCapSouth_at_neg_9_16_s3n heq).symm
  -- Pole evaluations
  have hψ1_neg1 : N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -1]) = G.framing (southPoleS2, scV_s3n v₁ hv₁_le 1) := by
    have h := N.cap_gPos ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, -1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, -1] := rfl
    rw [h0] at h; rw [h]
    change G.framing (_, ⟨v₁ + r₀ • 0, _⟩) = G.framing (southPoleS2, scV_s3n v₁ hv₁_le 1)
    congr 1; exact Prod.ext (Subtype.ext smoothSouthCapDisk_zero) (Subtype.ext (by simp [scV_s3n, clamp01_s3n_of_one_le le_rfl]))
  have hψ1_pos1 : N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, 1]) = H_L (scB3_s3n 1 northPoleS2) := by
    have h := N.cap_L_north ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, 1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, 1] := rfl
    rw [h0] at h; rw [h]
    have hsc : scB3_s3n 1 northPoleS2 = ⟨northPoleS2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp northPoleS2.2))⟩ :=
      Subtype.ext (by simp [scB3_s3n, clamp01_s3n_of_one_le le_rfl])
    rw [hsc, hHL_bdy northPoleS2]; congr 1; exact Subtype.ext smoothNorthCapDiskL_zero
  have hψ2_neg1 : N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -1]) = H_L (scB3_s3n 1 southPoleS2) := by
    have h := N.cap_L_south ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, -1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, -1] := rfl
    rw [h0] at h; rw [h]
    have hsc : scB3_s3n 1 southPoleS2 = ⟨southPoleS2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp southPoleS2.2))⟩ :=
      Subtype.ext (by simp [scB3_s3n, clamp01_s3n_of_one_le le_rfl])
    rw [hsc, hHL_bdy southPoleS2]; congr 1; exact Subtype.ext smoothSouthCapDiskL_zero
  have hψ2_pos1 : N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, 1]) = G.framing (southPoleS2, scV_s3n v₂ hv₂_le 1) := by
    have h := N.cap_gNeg ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, 1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, 1] := rfl
    rw [h0] at h; rw [h, AnnularCInfFramedSphere.reverseOrientZ4D_core]
    change G.framing (_, ⟨v₂ + r₀ • 0, _⟩) = G.framing (southPoleS2, scV_s3n v₂ hv₂_le 1)
    congr 1; refine Prod.ext (Subtype.ext ?_) (Subtype.ext (by simp [scV_s3n, clamp01_s3n_of_one_le le_rfl]))
    change reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk 0)) = southPoleS2.1
    rw [smoothSouthCapDisk_zero]
    exact PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
  -- Stage 1: linear pinch inside `N.ψ₁, N.ψ₂`
  let st1 : unitInterval × SphereS2 → M := fun p =>
    if 7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 9 / 16 then
      N.ψ₁ ((1 - p.1.1) • neckModelMapZ (1 / 2) N.ε₁ (p.2.1, 0) +
        p.1.1 • pinchNeckModel_s3n (2 * (p.2.1 2 - 1 / 2)) (azim2_s3n p.2.1))
    else if -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16 then
      N.ψ₂ ((1 - p.1.1) • neckModelMapZ (-1 / 2) N.ε₂ (p.2.1, 0) +
        p.1.1 • pinchNeckModel_s3n (2 * (p.2.1 2 + 1 / 2)) (azim2_s3n p.2.1))
    else D.core p.2
  have hst1_cont : Continuous st1 := by
    have hz_c : Continuous (fun p : unitInterval × SphereS2 => p.2.1 2) :=
      (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
    have ht_c : Continuous (fun p : unitInterval × SphereS2 => p.1.1) := continuous_subtype_val.comp continuous_fst
    let B1 : Set (unitInterval × SphereS2) := {p | 9 / 16 ≤ p.2.1 2}
    let B2 : Set (unitInterval × SphereS2) := {p | 7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 9 / 16}
    let B3 : Set (unitInterval × SphereS2) := {p | -7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 7 / 16}
    let B4 : Set (unitInterval × SphereS2) := {p | -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16}
    let B5 : Set (unitInterval × SphereS2) := {p | p.2.1 2 ≤ -9 / 16}
    have hB1 : IsClosed B1 := isClosed_le continuous_const hz_c
    have hB2 : IsClosed B2 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB3 : IsClosed B3 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB4 : IsClosed B4 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB5 : IsClosed B5 := isClosed_le hz_c continuous_const
    have hcov : B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5))) = Set.univ := by
      ext p; simp only [B1, B2, B3, B4, B5, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 9 / 16 ≤ p.2.1 2; · exact Or.inl h1
      by_cases h2 : 7 / 16 ≤ p.2.1 2; · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      by_cases h3 : -7 / 16 ≤ p.2.1 2; · exact Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩))
      by_cases h4 : -9 / 16 ≤ p.2.1 2; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by linarith⟩)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    have hnm_cont : ∀ (c ε : ℝ) (S : Set (unitInterval × SphereS2)), (∀ p ∈ S, |p.2.1 2| ≤ 9 / 16) →
        ContinuousOn (fun p : unitInterval × SphereS2 => neckModelMapZ c ε (p.2.1, 0)) S := fun c ε S hS p hp => by
      have hsq : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 - p.2.1 2 ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.2.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
      have hab := abs_le.mp (hS p hp)
      exact (ContinuousAt.comp (g := neckModelMapZ c ε) (f := fun q : unitInterval × SphereS2 => (q.2.1, (0 : Euc 2)))
        (contDiffAt_neckModelMapZ c ε (by nlinarith)).continuousAt
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).continuousAt).continuousWithinAt
    have hpinch_at : ∀ {c ε : ℝ} {w : SphereS2} (_hpm : 2 * (w.1 2 - c) = 1 / 8 ∨ 2 * (w.1 2 - c) = -1 / 8),
        pinchNeckModel_s3n (2 * (w.1 2 - c)) (azim2_s3n w.1) = neckModelMapZ c ε (w.1, 0) := by
      intro c ε w hpm; rcases hpm with hp | hn
      · rw [neckModelMapZ_core_at_pos_1_8_s3n hp, hp]; refine PiLp.ext fun i => match i with
          | 0 => by simp [pinchNeckModel_s3n, pinchRad_s3n]; norm_num
          | 1 => by simp [pinchNeckModel_s3n, pinchRad_s3n]; norm_num
          | 2 => by simp [pinchNeckModel_s3n]
          | 3 => by simp [pinchNeckModel_s3n, pinchHeight_s3n]; norm_num
      · rw [neckModelMapZ_core_at_neg_1_8_s3n hn, hn]; refine PiLp.ext fun i => match i with
          | 0 => by simp [pinchNeckModel_s3n, pinchRad_s3n]; norm_num
          | 1 => by simp [pinchNeckModel_s3n, pinchRad_s3n]; norm_num
          | 2 => by simp [pinchNeckModel_s3n]
          | 3 => by simp [pinchNeckModel_s3n, pinchHeight_s3n]; norm_num
    have hD_c : Continuous (fun p : unitInterval × SphereS2 => D.core p.2) := D.core.continuous.comp continuous_snd
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_
      (ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB4 hB5) hB3 (hB4.union hB5))
      hB2 (hB3.union (hB4.union hB5))) hB1 (hB2.union (hB3.union (hB4.union hB5)))
    · refine hD_c.continuousOn.congr fun p hp => ?_
      change 9 / 16 ≤ p.2.1 2 at hp
      dsimp only [st1]; split_ifs with h1 h2
      · have heq : p.2.1 2 = 9 / 16 := le_antisymm h1.2 hp
        rw [hD_neck1 p.2 h1.1 h1.2, hpinch_at (Or.inl (by linarith)), ← add_smul, sub_add_cancel, one_smul]
      · linarith [h2.2, hp]
      · rfl
    · have hsub : ∀ p ∈ B2, |p.2.1 2| ≤ 9 / 16 := fun p hp => by
        change 7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 9 / 16 at hp
        exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
      have hpinch1 : ContinuousOn (fun p : unitInterval × SphereS2 =>
          pinchNeckModel_s3n (2 * (p.2.1 2 - 1 / 2)) (azim2_s3n p.2.1)) B2 :=
        continuous_pinchNeckModel_s3n.comp_continuousOn
          ((continuous_const.mul (hz_c.sub continuous_const)).continuousOn.prodMk
            (continuousOn_azim2_s3n.comp continuous_snd.continuousOn hsub))
      exact (N.contMDiff_ψ₁.continuous.comp_continuousOn
        (((continuousOn_const.sub ht_c.continuousOn).smul (hnm_cont (1 / 2) N.ε₁ B2 hsub)).add
          (ht_c.continuousOn.smul hpinch1))).congr fun p hp => ite_eq_left hp
    · refine hD_c.continuousOn.congr fun p hp => ?_
      change -7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 7 / 16 at hp
      dsimp only [st1]; split_ifs with h1 h2
      · have heq : p.2.1 2 = 7 / 16 := le_antisymm hp.2 h1.1
        rw [hD_neck1 p.2 h1.1 h1.2, hpinch_at (c := 1 / 2) (ε := N.ε₁) (Or.inr (by linarith)), ← add_smul, sub_add_cancel, one_smul]
      · have heq : p.2.1 2 = -7 / 16 := le_antisymm h2.2 hp.1
        have hplus : 2 * (p.2.1 2 + 1 / 2) = 2 * (p.2.1 2 - (-1 / 2)) := by ring
        rw [hD_neck2 p.2 h2.1 h2.2, hplus, hpinch_at (c := -1 / 2) (ε := N.ε₂) (Or.inl (by linarith)), ← add_smul, sub_add_cancel, one_smul]
      · rfl
    · have hsub : ∀ p ∈ B4, |p.2.1 2| ≤ 9 / 16 := fun p hp => by
        change -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16 at hp
        exact abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      have hpinch2 : ContinuousOn (fun p : unitInterval × SphereS2 =>
          pinchNeckModel_s3n (2 * (p.2.1 2 + 1 / 2)) (azim2_s3n p.2.1)) B4 :=
        continuous_pinchNeckModel_s3n.comp_continuousOn
          ((continuous_const.mul (hz_c.add continuous_const)).continuousOn.prodMk
            (continuousOn_azim2_s3n.comp continuous_snd.continuousOn hsub))
      exact (N.contMDiff_ψ₂.continuous.comp_continuousOn
        ((((continuousOn_const (c := (1 : ℝ))).sub ht_c.continuousOn).smul (hnm_cont (-1 / 2) N.ε₂ B4 hsub)).add
          (ht_c.continuousOn.smul hpinch2))).congr fun p hp => by
            change -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16 at hp
            dsimp only [st1]; rw [ite_eq_right (fun h1 => by linarith [h1.1, hp.2]), ite_eq_left hp]; rfl
    · refine hD_c.continuousOn.congr fun p hp => ?_
      change p.2.1 2 ≤ -9 / 16 at hp
      dsimp only [st1]; split_ifs with h1 h2
      · linarith [h1.1, hp]
      · have heq : p.2.1 2 = -9 / 16 := le_antisymm hp h2.1
        have hplus : 2 * (p.2.1 2 + 1 / 2) = 2 * (p.2.1 2 - (-1 / 2)) := by ring
        rw [hD_neck2 p.2 h2.1 h2.2, hplus, hpinch_at (c := -1 / 2) (ε := N.ε₂) (Or.inr (by linarith)), ← add_smul, sub_add_cancel, one_smul]
      · rfl
  -- Stage 2: contract `L` via `H_L` and slide `(1 - t) • v₁`, `(1 - t) • v₂` to `0`!
  let n1p : unitInterval × ℝ → M := fun q =>
    let z := 2 * (q.2 - 1 / 2)
    if 1 / 48 ≤ z then G.framing (southPoleS2, scV_s3n v₁ hv₁_le (1 - q.1.1 * clamp01_s3n (24 * z - 1 / 2)))
    else if -1 / 48 ≤ z then N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -48 * z])
    else H_L (scB3_s3n (1 - q.1.1 * clamp01_s3n (-24 * z - 1 / 2)) northPoleS2)
  let n2p : unitInterval × ℝ → M := fun q =>
    let z := 2 * (q.2 + 1 / 2)
    if 1 / 48 ≤ z then H_L (scB3_s3n (1 - q.1.1 * clamp01_s3n (24 * z - 1 / 2)) southPoleS2)
    else if -1 / 48 ≤ z then N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -48 * z])
    else G.framing (southPoleS2, scV_s3n v₂ hv₂_le (1 - q.1.1 * clamp01_s3n (-24 * z - 1 / 2)))
  have hscV_c : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1), Continuous (scV_s3n v hv) := fun v hv =>
    Continuous.subtype_mk (continuous_clamp01_s3n.smul continuous_const) _
  have hscB3_c : Continuous (fun q : ℝ × SphereS2 => scB3_s3n q.1 q.2) :=
    Continuous.subtype_mk ((continuous_clamp01_s3n.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)) _
  have hn1p_c : Continuous n1p := by
    have hz1 : Continuous (fun q : unitInterval × ℝ => 2 * (q.2 - 1 / 2)) := continuous_const.mul (continuous_snd.sub continuous_const)
    have ht1 : Continuous (fun q : unitInterval × ℝ => q.1.1) := continuous_subtype_val.comp continuous_fst
    let A : Set (unitInterval × ℝ) := {q | 1 / 48 ≤ 2 * (q.2 - 1 / 2)}
    let B : Set (unitInterval × ℝ) := {q | -1 / 48 ≤ 2 * (q.2 - 1 / 2) ∧ 2 * (q.2 - 1 / 2) ≤ 1 / 48}
    let C : Set (unitInterval × ℝ) := {q | 2 * (q.2 - 1 / 2) ≤ -1 / 48}
    have hcov : A ∪ (B ∪ C) = Set.univ := by
      ext q; simp only [A, B, C, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 1 / 48 ≤ 2 * (q.2 - 1 / 2); · exact Or.inl h1
      by_cases h2 : -1 / 48 ≤ 2 * (q.2 - 1 / 2); · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosed_le continuous_const hz1).inter (isClosed_le hz1 continuous_const)) (isClosed_le hz1 continuous_const))
      (isClosed_le continuous_const hz1) (((isClosed_le continuous_const hz1).inter (isClosed_le hz1 continuous_const)).union (isClosed_le hz1 continuous_const))
    · exact (G.framing.continuous.comp (continuous_const.prodMk ((hscV_c v₁ hv₁_le).comp (continuous_const.sub
        (ht1.mul (continuous_clamp01_s3n.comp ((continuous_const.mul hz1).sub continuous_const))))))).continuousOn.congr fun q hq => ite_eq_left hq
    · have hpi : Continuous (fun q : unitInterval × ℝ => ![(0 : ℝ), 0, 0, -48 * (2 * (q.2 - 1 / 2))]) :=
        continuous_pi fun i => match i with | 0 => continuous_const | 1 => continuous_const | 2 => continuous_const | 3 => continuous_const.mul hz1
      refine (N.contMDiff_ψ₁.continuous.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi)).continuousOn.congr fun q hq => ?_
      dsimp only [n1p]; split_ifs with h1 h2
      · have heq : 2 * (q.2 - 1 / 2) = 1 / 48 := le_antisymm hq.2 h1
        change G.framing (southPoleS2, scV_s3n v₁ hv₁_le (1 - q.1.1 * clamp01_s3n (24 * (2 * (q.2 - 1 / 2)) - 1 / 2))) =
          N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -48 * (2 * (q.2 - 1 / 2))])
        rw [heq, show (24 * (1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_s3n_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (1 / 48 : ℝ)) = -1 by norm_num, hψ1_neg1]
      · rfl
      · exact False.elim (h2 hq.1)
    · have hneg : Continuous (fun q : unitInterval × ℝ =>
          1 - q.1.1 * clamp01_s3n (-24 * (2 * (q.2 - 1 / 2)) - 1 / 2)) :=
        continuous_const.sub
          (ht1.mul (continuous_clamp01_s3n.comp ((continuous_const.mul hz1).sub continuous_const)))
      refine (H_L.continuous.comp (hscB3_c.comp
        (hneg.prodMk (continuous_const : Continuous (fun _ : unitInterval × ℝ => northPoleS2))))).continuousOn.congr fun q hq => ?_
      change 2 * (q.2 - 1 / 2) ≤ -1 / 48 at hq
      dsimp only [n1p, Function.comp_apply]; split_ifs with h1 h2
      · linarith [hq]
      · have heq : 2 * (q.2 - 1 / 2) = -1 / 48 := le_antisymm hq h2
        rw [heq, show (-24 * (-1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_s3n_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (-1 / 48 : ℝ)) = 1 by norm_num, hψ1_pos1]
      · rfl
  have hn2p_c : Continuous n2p := by
    have hz2 : Continuous (fun q : unitInterval × ℝ => 2 * (q.2 + 1 / 2)) := continuous_const.mul (continuous_snd.add continuous_const)
    have ht1 : Continuous (fun q : unitInterval × ℝ => q.1.1) := continuous_subtype_val.comp continuous_fst
    let A : Set (unitInterval × ℝ) := {q | 1 / 48 ≤ 2 * (q.2 + 1 / 2)}
    let B : Set (unitInterval × ℝ) := {q | -1 / 48 ≤ 2 * (q.2 + 1 / 2) ∧ 2 * (q.2 + 1 / 2) ≤ 1 / 48}
    let C : Set (unitInterval × ℝ) := {q | 2 * (q.2 + 1 / 2) ≤ -1 / 48}
    have hcov : A ∪ (B ∪ C) = Set.univ := by
      ext q; simp only [A, B, C, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 1 / 48 ≤ 2 * (q.2 + 1 / 2); · exact Or.inl h1
      by_cases h2 : -1 / 48 ≤ 2 * (q.2 + 1 / 2); · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosed_le continuous_const hz2).inter (isClosed_le hz2 continuous_const)) (isClosed_le hz2 continuous_const))
      (isClosed_le continuous_const hz2) (((isClosed_le continuous_const hz2).inter (isClosed_le hz2 continuous_const)).union (isClosed_le hz2 continuous_const))
    · exact (H_L.continuous.comp (hscB3_c.comp ((continuous_const.sub
        (ht1.mul (continuous_clamp01_s3n.comp ((continuous_const.mul hz2).sub continuous_const)))).prodMk continuous_const))).continuousOn.congr fun q hq => ite_eq_left hq
    · have hpi : Continuous (fun q : unitInterval × ℝ => ![(0 : ℝ), 0, 0, -48 * (2 * (q.2 + 1 / 2))]) :=
        continuous_pi fun i => match i with | 0 => continuous_const | 1 => continuous_const | 2 => continuous_const | 3 => continuous_const.mul hz2
      refine (N.contMDiff_ψ₂.continuous.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi)).continuousOn.congr fun q hq => ?_
      dsimp only [n2p]; split_ifs with h1 h2
      · have heq : 2 * (q.2 + 1 / 2) = 1 / 48 := le_antisymm hq.2 h1
        change H_L (scB3_s3n (1 - q.1.1 * clamp01_s3n (24 * (2 * (q.2 + 1 / 2)) - 1 / 2)) southPoleS2) =
          N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -48 * (2 * (q.2 + 1 / 2))])
        rw [heq, show (24 * (1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_s3n_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (1 / 48 : ℝ)) = -1 by norm_num, hψ2_neg1]
      · rfl
      · exact False.elim (h2 hq.1)
    · have hneg : Continuous (fun q : unitInterval × ℝ =>
          1 - q.1.1 * clamp01_s3n (-24 * (2 * (q.2 + 1 / 2)) - 1 / 2)) :=
        continuous_const.sub
          (ht1.mul (continuous_clamp01_s3n.comp ((continuous_const.mul hz2).sub continuous_const)))
      refine (G.framing.continuous.comp
        ((continuous_const : Continuous (fun _ : unitInterval × ℝ => southPoleS2)).prodMk
          ((hscV_c v₂ hv₂_le).comp hneg))).continuousOn.congr fun q hq => ?_
      change 2 * (q.2 + 1 / 2) ≤ -1 / 48 at hq
      dsimp only [n2p, Function.comp_apply]; split_ifs with h1 h2
      · linarith [hq]
      · have heq : 2 * (q.2 + 1 / 2) = -1 / 48 := le_antisymm hq h2
        rw [heq, show (-24 * (-1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_s3n_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (-1 / 48 : ℝ)) = 1 by norm_num, hψ2_pos1]
      · rfl
  let st2 : unitInterval × SphereS2 → M := fun p =>
    if h1 : 17 / 32 ≤ p.2.1 2 then
      G.framing (⟨capGVec_s3n p.2, capGVec_s3n_mem_sphere h1⟩, scV_s3n v₁ hv₁_le (1 - p.1.1))
    else if h2 : 15 / 32 ≤ p.2.1 2 then n1p (p.1, p.2.1 2)
    else if h3 : -15 / 32 ≤ p.2.1 2 then
      H_L (scB3_s3n (1 - p.1.1) ⟨capLVec_s3n p.2, capLVec_s3n_mem_sphere (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    else if h4 : -17 / 32 ≤ p.2.1 2 then n2p (p.1, p.2.1 2)
    else G.framing (⟨capGVec_s3n (reflectZSphereS2 p.2),
      capGVec_s3n_mem_sphere (by change 17 / 32 ≤ -p.2.1 2; linarith)⟩, scV_s3n v₂ hv₂_le (1 - p.1.1))
  have hst2_cont : Continuous st2 := by
    have hz_c : Continuous (fun p : unitInterval × SphereS2 => p.2.1 2) :=
      (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
    have ht_c : Continuous (fun p : unitInterval × SphereS2 => p.1.1) := continuous_subtype_val.comp continuous_fst
    let B1 : Set (unitInterval × SphereS2) := {p | 17 / 32 ≤ p.2.1 2}
    let B2 : Set (unitInterval × SphereS2) := {p | 15 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 17 / 32}
    let B3 : Set (unitInterval × SphereS2) := {p | -15 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 15 / 32}
    let B4 : Set (unitInterval × SphereS2) := {p | -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -15 / 32}
    let B5 : Set (unitInterval × SphereS2) := {p | p.2.1 2 ≤ -17 / 32}
    have hB1 : IsClosed B1 := isClosed_le continuous_const hz_c
    have hB2 : IsClosed B2 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB3 : IsClosed B3 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB4 : IsClosed B4 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB5 : IsClosed B5 := isClosed_le hz_c continuous_const
    have hcov : B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5))) = Set.univ := by
      ext p; simp only [B1, B2, B3, B4, B5, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 17 / 32 ≤ p.2.1 2; · exact Or.inl h1
      by_cases h2 : 15 / 32 ≤ p.2.1 2; · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      by_cases h3 : -15 / 32 ≤ p.2.1 2; · exact Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩))
      by_cases h4 : -17 / 32 ≤ p.2.1 2; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by linarith⟩)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_
      (ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB4 hB5) hB3 (hB4.union hB5))
      hB2 (hB3.union (hB4.union hB5))) hB1 (hB2.union (hB3.union (hB4.union hB5)))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B1.domRestrict st2 = fun p : B1 =>
          G.framing (⟨capGVec_s3n p.1.2, capGVec_s3n_mem_sphere p.2⟩, scV_s3n v₁ hv₁_le (1 - p.1.1.1)) := by
        funext p; change st2 p.1 = _; dsimp only [st2]; exact dite_eq_left p.2
      rw [hEq]
      exact G.framing.continuous.comp ((Continuous.subtype_mk (continuousOn_capGVec_s3n.comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun p => p.2) _).prodMk
        ((hscV_c v₁ hv₁_le).comp (continuous_const.sub (ht_c.comp continuous_subtype_val))))
    · refine (hn1p_c.comp (continuous_fst.prodMk hz_c)).continuousOn.congr fun p hp => ?_
      dsimp only [st2, Function.comp_apply]; by_cases h1 : 17 / 32 ≤ p.2.1 2
      · rw [dite_eq_left h1]
        have heq : p.2.1 2 = 17 / 32 := le_antisymm hp.2 h1
        have hcap : (⟨capGVec_s3n p.2, capGVec_s3n_mem_sphere h1⟩ : SphereS2) = southPoleS2 :=
          Subtype.ext (capGVec_s3n_at_17_32 heq)
        rw [hcap]; dsimp only [n1p]; rw [heq, show (2 * ((17 / 32 : ℝ) - 1 / 2)) = 1 / 16 by norm_num,
          ite_eq_left (by norm_num), show (24 * (1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, mul_one]
      · rw [dite_eq_right h1, dite_eq_left hp.1]
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B3.domRestrict st2 = fun p : B3 =>
          H_L (scB3_s3n (1 - p.1.1.1) ⟨capLVec_s3n p.1.2, capLVec_s3n_mem_sphere (abs_le.mpr ⟨by linarith [p.2.1], p.2.2⟩)⟩) := by
        funext p; change st2 p.1 = _; dsimp only [st2]; rw [dite_eq_right (by linarith [p.2.2])]
        by_cases h2 : 15 / 32 ≤ p.1.2.1 2
        · rw [dite_eq_left h2]
          have heq : p.1.2.1 2 = 15 / 32 := le_antisymm p.2.2 h2
          have hcap : (⟨capLVec_s3n p.1.2, capLVec_s3n_mem_sphere (abs_le.mpr ⟨by linarith [p.2.1], p.2.2⟩)⟩ : SphereS2) = northPoleS2 :=
            Subtype.ext (capLVec_s3n_at_15_32 heq)
          rw [hcap]; dsimp only [n1p]; rw [heq, show (2 * ((15 / 32 : ℝ) - 1 / 2)) = -1 / 16 by norm_num,
            ite_eq_right (by norm_num), ite_eq_right (by norm_num),
            show (-24 * (-1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, mul_one]
        · rw [dite_eq_right h2, dite_eq_left p.2.1]
      rw [hEq]
      exact H_L.continuous.comp (hscB3_c.comp ((continuous_const.sub (ht_c.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuousOn_capLVec_s3n.comp_continuous (continuous_snd.comp continuous_subtype_val)
          fun p => abs_le.mpr ⟨by linarith [p.2.1], p.2.2⟩) _)))
    · refine (hn2p_c.comp (continuous_fst.prodMk hz_c)).continuousOn.congr fun p hp => ?_
      change -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -15 / 32 at hp
      dsimp only [st2, Function.comp_apply]
      rw [dite_eq_right (by linarith [hp.2]), dite_eq_right (by linarith [hp.2])]
      by_cases h3 : -15 / 32 ≤ p.2.1 2
      · rw [dite_eq_left h3]
        have heq : p.2.1 2 = -15 / 32 := le_antisymm hp.2 h3
        have hcap : (⟨capLVec_s3n p.2, capLVec_s3n_mem_sphere (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ : SphereS2) = southPoleS2 :=
          Subtype.ext (capLVec_s3n_at_neg_15_32 heq)
        rw [hcap]; dsimp only [n2p]; rw [heq, show (2 * ((-15 / 32 : ℝ) + 1 / 2)) = 1 / 16 by norm_num,
          ite_eq_left (by norm_num), show (24 * (1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, mul_one]
      · rw [dite_eq_right h3, dite_eq_left hp.1]
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B5.domRestrict st2 = fun p : B5 =>
          G.framing (⟨capGVec_s3n (reflectZSphereS2 p.1.2),
            capGVec_s3n_mem_sphere (by have hp2 : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩, scV_s3n v₂ hv₂_le (1 - p.1.1.1)) := by
        funext p
        have hp2 : p.1.2.1 2 ≤ -17 / 32 := p.2
        change st2 p.1 = _; dsimp only [st2]; split_ifs with h1 h2 h3 h4
        · linarith
        · linarith
        · linarith
        · have heq : p.1.2.1 2 = -17 / 32 := le_antisymm hp2 h4
          have hcap : (⟨capGVec_s3n (reflectZSphereS2 p.1.2), capGVec_s3n_mem_sphere (by change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩ : SphereS2) = southPoleS2 :=
            Subtype.ext (capGVec_s3n_at_17_32 (by change -p.1.2.1 2 = 17 / 32; linarith))
          rw [hcap]; dsimp only [n2p]; rw [heq, show (2 * ((-17 / 32 : ℝ) + 1 / 2)) = -1 / 16 by norm_num,
            ite_eq_right (by norm_num), ite_eq_right (by norm_num),
            show (-24 * (-1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, mul_one]
        · rfl
      rw [hEq]
      exact G.framing.continuous.comp ((Continuous.subtype_mk (continuousOn_capGVec_s3n.comp_continuous
        (reflectZSphereS2.continuous.comp (continuous_snd.comp continuous_subtype_val))
        fun p => by have hp2 : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith) _).prodMk
        ((hscV_c v₂ hv₂_le).comp (continuous_const.sub (ht_c.comp continuous_subtype_val))))
  -- Match Stage 1 at `t = 1` with Stage 2 at `t = 0`!
  have h12_match : ∀ w : SphereS2, st1 (1, w) = st2 (0, w) := fun w => by
    have hsc1 : scV_s3n v₁ hv₁_le (1 - (0 : ℝ)) = ⟨v₁ + r₀ • 0, by rw [smul_zero, add_zero]; exact mem_closedBall_zero_iff.mpr hv₁_le⟩ :=
      Subtype.ext (by simp [scV_s3n, clamp01_s3n_of_one_le le_rfl])
    have hsc2 : scV_s3n v₂ hv₂_le (1 - (0 : ℝ)) = ⟨v₂ + r₀ • 0, by rw [smul_zero, add_zero]; exact mem_closedBall_zero_iff.mpr hv₂_le⟩ :=
      Subtype.ext (by simp [scV_s3n, clamp01_s3n_of_one_le le_rfl])
    have hHL1 : ∀ s : SphereS2, H_L (scB3_s3n (1 - ((0 : unitInterval) : ℝ)) s) = L.core s := fun s => by
      have h : scB3_s3n (1 - ((0 : unitInterval) : ℝ)) s = ⟨s.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp s.2))⟩ :=
        Subtype.ext (by simp [scB3_s3n, clamp01_s3n_of_one_le le_rfl])
      rw [h, hHL_bdy s]
    dsimp only [st1, st2]
    change (if 7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 9 / 16 then
        N.ψ₁ ((1 - (1 : ℝ)) • _ + (1 : ℝ) • pinchNeckModel_s3n (2 * (w.1 2 - 1 / 2)) (azim2_s3n w.1))
      else if -9 / 16 ≤ w.1 2 ∧ w.1 2 ≤ -7 / 16 then
        N.ψ₂ ((1 - (1 : ℝ)) • _ + (1 : ℝ) • pinchNeckModel_s3n (2 * (w.1 2 + 1 / 2)) (azim2_s3n w.1))
      else D.core w) = _
    simp only [sub_self, zero_smul, one_smul, zero_add]
    by_cases h9p : 9 / 16 < w.1 2
    · rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.2]),
        dite_eq_left (by linarith), hD_ge9 w h9p.le]
      change G.framing (⟨doubleCapNorth w.1, _⟩, _) = G.framing (_, scV_s3n v₁ hv₁_le (1 - 0))
      rw [hsc1]; congr 1; exact Prod.ext (Subtype.ext (by simp [capGVec_s3n, h9p])) rfl
    · push Not at h9p
      by_cases h17p : 17 / 32 ≤ w.1 2
      · rw [ite_eq_left ⟨by linarith, h9p⟩, dite_eq_left h17p]
        have hrad : pinchRad_s3n (2 * (w.1 2 - 1 / 2)) = clamp01_s3n (32 * w.1 2 - 17) := by
          unfold pinchRad_s3n; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
            clamp01_s3n_eq_self (by linarith) (by linarith)]; ring
        have hht : pinchHeight_s3n (2 * (w.1 2 - 1 / 2)) = -1 := by
          unfold pinchHeight_s3n; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        let u : ClosedD2 := ⟨clamp01_s3n (32 * w.1 2 - 17) • azim2_s3n w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
          have h1 := clamp01_s3n_le_one (32 * w.1 2 - 17); have h2 : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
          nlinarith [norm_nonneg (azim2_s3n w.1)]⟩
        have hpm : pinchNeckModel_s3n (2 * (w.1 2 - 1 / 2)) (azim2_s3n w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, -1] :=
          PiLp.ext fun i => match i with
            | 0 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
            | 1 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
            | 2 => by simp [pinchNeckModel_s3n]
            | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
        rw [hpm, N.cap_gPos u]
        change G.framing (⟨smoothSouthCapDisk u.1, _⟩, _) = G.framing (_, scV_s3n v₁ hv₁_le (1 - 0))
        rw [hsc1]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
        change smoothSouthCapDisk u.1 = capGVec_s3n w
        unfold capGVec_s3n; rw [ite_eq_right (not_lt.mpr h9p)]
      · push Not at h17p
        by_cases h15p : 15 / 32 ≤ w.1 2
        · rw [ite_eq_left ⟨by linarith, h9p⟩, dite_eq_right (not_le.mpr h17p), dite_eq_left h15p]
          have hrad : pinchRad_s3n (2 * (w.1 2 - 1 / 2)) = 0 := by
            unfold pinchRad_s3n; apply max_eq_left
            have : |2 * (w.1 2 - 1 / 2)| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          dsimp only [n1p]; change N.ψ₁ _ = if 1 / 48 ≤ _ then G.framing (_, scV_s3n v₁ hv₁_le (1 - (0 : ℝ) * _))
            else if -1 / 48 ≤ _ then N.ψ₁ _ else H_L (scB3_s3n (1 - (0 : ℝ) * _) _)
          simp only [zero_mul, sub_zero]; split_ifs with ha hb
          · have hht : pinchHeight_s3n (2 * (w.1 2 - 1 / 2)) = -1 := by unfold pinchHeight_s3n; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            rw [← hψ1_neg1]; congr 1
            exact PiLp.ext fun i => match i with
              | 0 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
              | 1 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
              | 2 => by simp [pinchNeckModel_s3n]
              | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
          · have hht : pinchHeight_s3n (2 * (w.1 2 - 1 / 2)) = -48 * (2 * (w.1 2 - 1 / 2)) := by unfold pinchHeight_s3n; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            congr 1
            exact PiLp.ext fun i => match i with
              | 0 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
              | 1 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
              | 2 => by simp [pinchNeckModel_s3n]
              | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
          · have hht : pinchHeight_s3n (2 * (w.1 2 - 1 / 2)) = 1 := by unfold pinchHeight_s3n; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
            rw [← hψ1_pos1]; congr 1
            exact PiLp.ext fun i => match i with
              | 0 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
              | 1 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
              | 2 => by simp [pinchNeckModel_s3n]
              | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
        · push Not at h15p
          by_cases h7p : 7 / 16 ≤ w.1 2
          · rw [ite_eq_left ⟨h7p, h9p⟩, dite_eq_right (not_le.mpr h17p), dite_eq_right (not_le.mpr h15p), dite_eq_left (by linarith), hHL1]
            have hrad : pinchRad_s3n (2 * (w.1 2 - 1 / 2)) = clamp01_s3n (15 - 32 * w.1 2) := by
              unfold pinchRad_s3n; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), clamp01_s3n_eq_self (by linarith) (by linarith)]; ring
            have hht : pinchHeight_s3n (2 * (w.1 2 - 1 / 2)) = 1 := by unfold pinchHeight_s3n; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
            let u : ClosedD2 := ⟨clamp01_s3n (15 - 32 * w.1 2) • azim2_s3n w.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
              have h1 := clamp01_s3n_le_one (15 - 32 * w.1 2); have h2 : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
              nlinarith [norm_nonneg (azim2_s3n w.1)]⟩
            have hpm : pinchNeckModel_s3n (2 * (w.1 2 - 1 / 2)) (azim2_s3n w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, 1] :=
              PiLp.ext fun i => match i with
                | 0 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
                | 1 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
                | 2 => by simp [pinchNeckModel_s3n]
                | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
            rw [hpm, N.cap_L_north u]; congr 1; exact Subtype.ext (by simp [capLVec_s3n, h7p, u])
          · push Not at h7p
            by_cases h7n : -7 / 16 < w.1 2
            · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.2]),
                dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_left (by linarith),
                hHL1, hD_mid7 w (abs_le.mpr ⟨by linarith, by linarith⟩)]
              congr 1; exact Subtype.ext (by simp [capLVec_s3n, not_le.mpr h7p, h7n.le])
            · push Not at h7n
              by_cases h15n : -15 / 32 ≤ w.1 2
              · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨by linarith, h7n⟩,
                  dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_left h15n, hHL1]
                have hrad : pinchRad_s3n (2 * (w.1 2 + 1 / 2)) = clamp01_s3n (32 * w.1 2 + 15) := by
                  unfold pinchRad_s3n; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), clamp01_s3n_eq_self (by linarith) (by linarith)]; ring
                have hht : pinchHeight_s3n (2 * (w.1 2 + 1 / 2)) = -1 := by unfold pinchHeight_s3n; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                let u : ClosedD2 := ⟨clamp01_s3n (32 * w.1 2 + 15) • azim2_s3n w.1, by
                  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
                  have h1 := clamp01_s3n_le_one (32 * w.1 2 + 15); have h2 : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
                  nlinarith [norm_nonneg (azim2_s3n w.1)]⟩
                have hpm : pinchNeckModel_s3n (2 * (w.1 2 + 1 / 2)) (azim2_s3n w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, -1] :=
                  PiLp.ext fun i => match i with
                    | 0 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
                    | 1 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
                    | 2 => by simp [pinchNeckModel_s3n]
                    | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
                rw [hpm, N.cap_L_south u]; congr 1; apply Subtype.ext
                change smoothSouthCapDiskL u.1 = capLVec_s3n w
                unfold capLVec_s3n; rw [ite_eq_right (not_le.mpr h7p)]
                split_ifs with hge
                · have heq : w.1 2 = -7 / 16 := le_antisymm h7n hge
                  rw [doubleBeltMid_at_neg_7_16_s3n heq]; congr 1
                  dsimp only [u]; rw [heq, show (32 * (-7 / 16 : ℝ) + 15) = 1 by norm_num, clamp01_s3n_of_one_le le_rfl, one_smul]
                · rfl
              · push Not at h15n
                by_cases h17n : -17 / 32 ≤ w.1 2
                · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨by linarith, h7n⟩,
                    dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr h15n), dite_eq_left h17n]
                  have hrad : pinchRad_s3n (2 * (w.1 2 + 1 / 2)) = 0 := by
                    unfold pinchRad_s3n; apply max_eq_left
                    have : |2 * (w.1 2 + 1 / 2)| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
                    linarith
                  dsimp only [n2p]; change N.ψ₂ _ = if 1 / 48 ≤ _ then H_L (scB3_s3n (1 - (0 : ℝ) * _) _)
                    else if -1 / 48 ≤ _ then N.ψ₂ _ else G.framing (_, scV_s3n v₂ hv₂_le (1 - (0 : ℝ) * _))
                  simp only [zero_mul, sub_zero]; split_ifs with ha hb
                  · have hht : pinchHeight_s3n (2 * (w.1 2 + 1 / 2)) = -1 := by unfold pinchHeight_s3n; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                    rw [← hψ2_neg1]; congr 1
                    exact PiLp.ext fun i => match i with
                      | 0 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
                      | 1 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
                      | 2 => by simp [pinchNeckModel_s3n]
                      | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
                  · have hht : pinchHeight_s3n (2 * (w.1 2 + 1 / 2)) = -48 * (2 * (w.1 2 + 1 / 2)) := by unfold pinchHeight_s3n; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                    congr 1
                    exact PiLp.ext fun i => match i with
                      | 0 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
                      | 1 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
                      | 2 => by simp [pinchNeckModel_s3n]
                      | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
                  · have hht : pinchHeight_s3n (2 * (w.1 2 + 1 / 2)) = 1 := by unfold pinchHeight_s3n; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
                    rw [← hψ2_pos1]; congr 1
                    exact PiLp.ext fun i => match i with
                      | 0 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
                      | 1 => by dsimp only [pinchNeckModel_s3n]; rw [hrad]; simp
                      | 2 => by simp [pinchNeckModel_s3n]
                      | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
                · push Not at h17n
                  by_cases h9n : -9 / 16 ≤ w.1 2
                  · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨h9n, h7n⟩,
                      dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr h17n)]
                    have hrad : pinchRad_s3n (2 * (w.1 2 + 1 / 2)) = clamp01_s3n (32 * (-w.1 2) - 17) := by
                      unfold pinchRad_s3n; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), clamp01_s3n_eq_self (by linarith) (by linarith)]; ring
                    have hht : pinchHeight_s3n (2 * (w.1 2 + 1 / 2)) = 1 := by unfold pinchHeight_s3n; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
                    let u : ClosedD2 := ⟨clamp01_s3n (32 * (-w.1 2) - 17) • azim2_s3n w.1, by
                      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_s3n_nonneg _)]
                      have h1 := clamp01_s3n_le_one (32 * (-w.1 2) - 17); have h2 : ‖azim2_s3n w.1‖ ≤ 1 := azim2_s3n_norm_le
                      nlinarith [norm_nonneg (azim2_s3n w.1)]⟩
                    have hpm : pinchNeckModel_s3n (2 * (w.1 2 + 1 / 2)) (azim2_s3n w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, 1] :=
                      PiLp.ext fun i => match i with
                        | 0 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
                        | 1 => by dsimp only [pinchNeckModel_s3n, u]; rw [hrad]; simp
                        | 2 => by simp [pinchNeckModel_s3n]
                        | 3 => by dsimp only [pinchNeckModel_s3n]; rw [hht]; simp
                    rw [hpm, N.cap_gNeg u, AnnularCInfFramedSphere.reverseOrientZ4D_core]
                    change G.framing (⟨reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u.1)), _⟩, _) = G.framing (_, scV_s3n v₂ hv₂_le (1 - 0))
                    rw [hsc2]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
                    change reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u.1)) = capGVec_s3n (reflectZSphereS2 w)
                    have hr2 : reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u.1)) = smoothSouthCapDisk u.1 :=
                      PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
                    rw [hr2]
                    unfold capGVec_s3n; rw [ite_eq_right (by change ¬ (9 / 16 < -w.1 2); linarith)]
                    congr 1
                  · push Not at h9n
                    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
                      dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by linarith),
                      hD_le9 w h9n.le, AnnularCInfFramedSphere.reverseOrientZ4D_core]
                    change G.framing (⟨reflectZEuc3CLE (doubleCapSouth w.1), _⟩, _) = G.framing (_, scV_s3n v₂ hv₂_le (1 - 0))
                    rw [hsc2]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
                    change reflectZEuc3CLE (doubleCapSouth w.1) = capGVec_s3n (reflectZSphereS2 w)
                    have hr2 : reflectZEuc3CLE (doubleCapSouth w.1) = doubleCapNorth (reflectZSphereS2 w).1 :=
                      PiLp.ext fun i => match i with | 0 => by simp [doubleCapSouth, reflectZEuc3CLE, reflectZSphereS2] | 1 => by simp [doubleCapSouth, reflectZEuc3CLE, reflectZSphereS2] | 2 => by simp [doubleCapSouth, reflectZEuc3CLE, reflectZSphereS2]
                    rw [hr2]; unfold capGVec_s3n; rw [ite_eq_left (by change 9 / 16 < -w.1 2; linarith)]
  -- Stage 3a: fill the 1D closed loop `β` on `[-17/32, 17/32]` via `hfill_M`!
  let β_path : ℝ → M := fun z =>
    if 15 / 32 ≤ z then n1p (1, z)
    else if -15 / 32 ≤ z then H_L ⟨0, mem_closedBall_self zero_le_one⟩
    else n2p (1, z)
  have hβ_cont : ContinuousOn β_path (Icc (-17 / 32 : ℝ) (17 / 32)) := by
    let A : Set ℝ := Icc (15 / 32) (17 / 32); let B : Set ℝ := Icc (-15 / 32) (15 / 32); let C : Set ℝ := Icc (-17 / 32) (-15 / 32)
    have hcov : Icc (-17 / 32 : ℝ) (17 / 32) = A ∪ (B ∪ C) := by
      ext z; simp only [A, B, C, mem_union, mem_Icc]; constructor
      · rintro ⟨h1, h2⟩
        by_cases ha : 15 / 32 ≤ z; · exact Or.inl ⟨ha, h2⟩
        by_cases hb : -15 / 32 ≤ z; · exact Or.inr (Or.inl ⟨hb, (not_le.mp ha).le⟩)
        exact Or.inr (Or.inr ⟨h1, (not_le.mp hb).le⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc) isClosed_Icc (isClosed_Icc.union isClosed_Icc)
    · exact (hn1p_c.comp (continuous_const.prodMk continuous_id)).continuousOn.congr fun z hz => ite_eq_left hz.1
    · refine (continuousOn_const : ContinuousOn (fun _ : ℝ => H_L ⟨0, mem_closedBall_self zero_le_one⟩) B).congr fun z hz => ?_
      dsimp only [β_path]; split_ifs with h1 h2
      · have heq : z = 15 / 32 := le_antisymm hz.2 h1
        dsimp only [n1p]; rw [heq, show (2 * ((15 / 32 : ℝ) - 1 / 2)) = -1 / 16 by norm_num,
          ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
        congr 1; exact Subtype.ext (by norm_num; simp [scB3_s3n, clamp01_s3n_of_one_le le_rfl, clamp01_s3n_of_le_zero le_rfl])
      · rfl
      · exact False.elim (h2 hz.1)
    · refine (hn2p_c.comp ((continuous_const : Continuous (fun _ : ℝ => (1 : unitInterval))).prodMk continuous_id)).continuousOn.congr fun z hz => ?_
      dsimp only [β_path, Function.comp_apply, id_eq]; rw [ite_eq_right (by linarith [hz.2])]
      split_ifs with h2
      · have heq : z = -15 / 32 := le_antisymm hz.2 h2
        dsimp only [n2p]; rw [heq, show (2 * ((-15 / 32 : ℝ) + 1 / 2)) = 1 / 16 by norm_num, ite_eq_left (by norm_num)]
        congr 1; exact Subtype.ext (by norm_num; simp [scB3_s3n, clamp01_s3n_of_one_le le_rfl, clamp01_s3n_of_le_zero le_rfl])
      · rfl
  have hβ_pos : β_path (17 / 32) = G.core southPoleS2 := by
    dsimp only [β_path, n1p]; rw [ite_eq_left (by norm_num), show (2 * ((17 / 32 : ℝ) - 1 / 2)) = 1 / 16 by norm_num,
      ite_eq_left (by norm_num)]
    change G.framing (southPoleS2, scV_s3n v₁ hv₁_le _) = G.framing (southPoleS2, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by norm_num; simp [scV_s3n, clamp01_s3n_of_one_le le_rfl, clamp01_s3n_of_le_zero le_rfl]))
  have hβ_neg : β_path (-17 / 32) = G.core southPoleS2 := by
    dsimp only [β_path, n2p]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      show (2 * ((-17 / 32 : ℝ) + 1 / 2)) = -1 / 16 by norm_num, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    change G.framing (southPoleS2, scV_s3n v₂ hv₂_le _) = G.framing (southPoleS2, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by norm_num; simp [scV_s3n, clamp01_s3n_of_one_le le_rfl, clamp01_s3n_of_le_zero le_rfl]))
  have hβ_neg' : β_path (-(17 / 32 : ℝ)) = G.core southPoleS2 := by
    simpa only [neg_div] using hβ_neg
  let γ_fun : BoundaryS1 → M := fun z => if 0 ≤ z.1 1 then β_path ((17 / 32 : ℝ) * z.1 0) else G.core southPoleS2
  have hγ_cont : Continuous γ_fun := by
    have hx0 : Continuous (fun z : BoundaryS1 => z.1 0) := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hx1 : Continuous (fun z : BoundaryS1 => z.1 1) := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have hmap : ∀ z : BoundaryS1, (17 / 32 : ℝ) * z.1 0 ∈ Icc (-17 / 32 : ℝ) (17 / 32) := fun z => by
      have hab : |z.1 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z.1 0).trans (mem_sphere_zero_iff_norm.mp z.2).le
      have h := abs_le.mp hab; exact ⟨by linarith, by linarith⟩
    refine Continuous.if_le (hβ_cont.comp_continuous (continuous_const.mul hx0) hmap) continuous_const continuous_const hx1 fun z hz => ?_
    have hsq : z.1 0 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp z.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
      rw [← hz] at h; linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1, hβ_pos, hβ_neg']
  obtain ⟨D_loop, hD_loop⟩ := hfill_M ⟨γ_fun, hγ_cont⟩
  let loopPt : unitInterval × ℝ → ClosedD2 := fun q =>
    let u := max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2))
    ⟨WithLp.toLp 2 ![u, (1 - 2 * q.1.1) * Real.sqrt (1 - u ^ 2)], by
      have hu : u ^ 2 ≤ 1 := by
        have h1 : -1 ≤ u := le_max_left _ _; have h2 : u ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        nlinarith
      have ht : (1 - 2 * q.1.1) ^ 2 ≤ 1 := by nlinarith [q.1.2.1, q.1.2.2]
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_one.mpr ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg u]⟩
  have hloopPt_cont : Continuous loopPt := by
    have hu : Continuous (fun q : unitInterval × ℝ => max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2))) :=
      continuous_const.max (continuous_const.min (continuous_const.mul continuous_snd))
    have ht : Continuous (fun q : unitInterval × ℝ => q.1.1) := continuous_subtype_val.comp continuous_fst
    have hpi : Continuous (fun q : unitInterval × ℝ =>
        ![max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2)),
          (1 - 2 * q.1.1) * Real.sqrt (1 - max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2)) ^ 2)]) :=
      continuous_pi fun i => match i with
        | 0 => hu
        | 1 => (continuous_const.sub (continuous_const.mul ht)).mul (Real.continuous_sqrt.comp (continuous_const.sub (hu.pow 2)))
    exact Continuous.subtype_mk ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp hpi) _
  let st3a : unitInterval × SphereS2 → M := fun p =>
    if h1 : 17 / 32 ≤ p.2.1 2 then G.core ⟨capGVec_s3n p.2, capGVec_s3n_mem_sphere h1⟩
    else if h2 : -17 / 32 ≤ p.2.1 2 then D_loop (loopPt (p.1, p.2.1 2))
    else G.core ⟨capGVec_s3n (reflectZSphereS2 p.2), capGVec_s3n_mem_sphere (by change 17 / 32 ≤ -p.2.1 2; linarith)⟩
  have hD_loop_pm : ∀ (t : unitInterval) (s : ℝ), s = 17 / 32 ∨ s = -17 / 32 → D_loop (loopPt (t, s)) = G.core southPoleS2 := fun t s hs => by
    rcases hs with rfl | rfl
    · let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
      have hpt : loopPt (t, 17 / 32) = boundaryS1ToD2 z1 := Subtype.ext (PiLp.ext fun i => match i with
        | 0 => by simp [loopPt, boundaryS1ToD2, z1] <;> norm_num
        | 1 => by simp [loopPt, boundaryS1ToD2, z1] <;> norm_num)
      rw [hpt, hD_loop z1]; change γ_fun z1 = _; simp [γ_fun, z1, hβ_pos]
    · let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![-1, 0], by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
      have hpt : loopPt (t, -17 / 32) = boundaryS1ToD2 z1 := Subtype.ext (PiLp.ext fun i => match i with
        | 0 => by simp [loopPt, boundaryS1ToD2, z1] <;> norm_num
        | 1 => by simp [loopPt, boundaryS1ToD2, z1] <;> norm_num)
      rw [hpt, hD_loop z1]; change γ_fun z1 = _; simp [γ_fun, z1, hβ_neg']
  have hst3a_cont : Continuous st3a := by
    have hz_c : Continuous (fun p : unitInterval × SphereS2 => p.2.1 2) :=
      (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
    let A : Set (unitInterval × SphereS2) := {p | 17 / 32 ≤ p.2.1 2}
    let B : Set (unitInterval × SphereS2) := {p | -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 17 / 32}
    let C : Set (unitInterval × SphereS2) := {p | p.2.1 2 ≤ -17 / 32}
    have hcov : A ∪ (B ∪ C) = Set.univ := by
      ext p; simp only [A, B, C, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 17 / 32 ≤ p.2.1 2; · exact Or.inl h1
      by_cases h2 : -17 / 32 ≤ p.2.1 2; · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)) (isClosed_le hz_c continuous_const))
      (isClosed_le continuous_const hz_c) (((isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)).union (isClosed_le hz_c continuous_const))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : A.domRestrict st3a = fun p : A => G.core ⟨capGVec_s3n p.1.2, capGVec_s3n_mem_sphere p.2⟩ := by
        funext p; change st3a p.1 = _; dsimp only [st3a]; exact dite_eq_left p.2
      rw [hEq]
      exact G.core.continuous.comp (Continuous.subtype_mk (continuousOn_capGVec_s3n.comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun p => p.2) _)
    · refine (D_loop.continuous.comp (hloopPt_cont.comp (continuous_fst.prodMk hz_c))).continuousOn.congr fun p hp => ?_
      dsimp only [st3a, Function.comp_apply]; by_cases h1 : 17 / 32 ≤ p.2.1 2
      · rw [dite_eq_left h1]
        have heq : p.2.1 2 = 17 / 32 := le_antisymm hp.2 h1
        rw [heq, hD_loop_pm p.1 _ (Or.inl rfl)]; congr 1; exact Subtype.ext (capGVec_s3n_at_17_32 heq)
      · rw [dite_eq_right h1, dite_eq_left hp.1]
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : C.domRestrict st3a = fun p : C => G.core ⟨capGVec_s3n (reflectZSphereS2 p.1.2),
          capGVec_s3n_mem_sphere (by have hp2 : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩ := by
        funext p
        have hp2 : p.1.2.1 2 ≤ -17 / 32 := p.2
        change st3a p.1 = _; dsimp only [st3a]; split_ifs with h1 h2
        · linarith
        · have heq : p.1.2.1 2 = -17 / 32 := le_antisymm hp2 h2
          refine (hD_loop_pm p.1.1 _ (Or.inr heq)).trans ?_
          congr 1
          exact Subtype.ext (capGVec_s3n_at_17_32 (by change -p.1.2.1 2 = 17 / 32; linarith)).symm
        · rfl
      rw [hEq]
      exact G.core.continuous.comp (Continuous.subtype_mk (continuousOn_capGVec_s3n.comp_continuous
        (reflectZSphereS2.continuous.comp (continuous_snd.comp continuous_subtype_val))
        fun p => by have hp2 : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith) _)
  -- Stage 3b: mirror-fold contraction via `ClosedD2`!
  let liftHem : ClosedD2 → SphereS2 := fun q =>
    ⟨WithLp.toLp 2 ![q.1 0, q.1 1, Real.sqrt (1 - (q.1 0 ^ 2 + q.1 1 ^ 2))], by
      have hq : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ 1 := by
        have h := mem_closedBall_zero_iff.mp q.2
        have h2 : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_one]⟩
  have hliftHem_c : Continuous liftHem := by
    have hq0 : Continuous (fun q : ClosedD2 => q.1 0) := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hq1 : Continuous (fun q : ClosedD2 => q.1 1) := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact Continuous.subtype_mk ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => match i with
        | 0 => hq0 | 1 => hq1 | 2 => Real.continuous_sqrt.comp (continuous_const.sub ((hq0.pow 2).add (hq1.pow 2))))) _
  let gHem : ClosedD2 → M := fun q =>
    if h1 : 17 / 32 ≤ (liftHem q).1 2 then G.core ⟨capGVec_s3n (liftHem q), capGVec_s3n_mem_sphere h1⟩
    else G.core southPoleS2
  have hgHem_c : Continuous gHem := by
    have hzL : Continuous (fun q : ClosedD2 => (liftHem q).1 2) := (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp hliftHem_c)
    let A : Set ClosedD2 := {q | 17 / 32 ≤ (liftHem q).1 2}; let B : Set ClosedD2 := {q | (liftHem q).1 2 ≤ 17 / 32}
    have hcov : A ∪ B = Set.univ := by ext q; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hzL) (isClosed_le hzL continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : A.domRestrict gHem = fun q : A => G.core ⟨capGVec_s3n (liftHem q.1), capGVec_s3n_mem_sphere q.2⟩ := by
        funext q; change gHem q.1 = _; dsimp only [gHem]; exact dite_eq_left q.2
      rw [hEq]
      exact G.core.continuous.comp (Continuous.subtype_mk (continuousOn_capGVec_s3n.comp_continuous
        (hliftHem_c.comp continuous_subtype_val) fun q => q.2) _)
    · refine (continuousOn_const : ContinuousOn (fun _ : ClosedD2 => G.core southPoleS2) B).congr fun q hq => ?_
      dsimp only [gHem]; split_ifs with h1
      · congr 1; exact Subtype.ext (capGVec_s3n_at_17_32 (le_antisymm hq h1))
      · rfl
  let projXY : unitInterval × SphereS2 → ClosedD2 := fun p =>
    ⟨(1 - p.1.1) • WithLp.toLp 2 ![p.2.1 0, p.2.1 1], by
      have hsq : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 ≤ 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.2.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
        nlinarith [sq_nonneg (p.2.1 2)]
      have hxy : ‖(WithLp.toLp 2 ![p.2.1 0, p.2.1 1] : Euc 2)‖ ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; exact Real.sqrt_le_one.mpr hsq
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
      nlinarith [p.1.2.1, norm_nonneg (WithLp.toLp 2 ![p.2.1 0, p.2.1 1] : Euc 2)]⟩
  have hprojXY_c : Continuous projXY := by
    have ht_c : Continuous (fun p : unitInterval × SphereS2 => p.1.1) := continuous_subtype_val.comp continuous_fst
    have hw0 : Continuous (fun p : unitInterval × SphereS2 => p.2.1 0) := (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    have hw1 : Continuous (fun p : unitInterval × SphereS2 => p.2.1 1) := (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk ((continuous_const.sub ht_c).smul
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp (continuous_pi fun i => match i with | 0 => hw0 | 1 => hw1))) _
  let H1 : C(unitInterval × SphereS2, M) := ⟨st1, hst1_cont⟩
  let H2 : C(unitInterval × SphereS2, M) := ⟨st2, hst2_cont⟩
  let H3a : C(unitInterval × SphereS2, M) := ⟨st3a, hst3a_cont⟩
  let H3b : C(unitInterval × SphereS2, M) := ⟨fun p => gHem (projXY p), hgHem_c.comp hprojXY_c⟩
  have h23a : ∀ w : SphereS2, H2 (1, w) = H3a (0, w) := fun w => by
    change st2 (1, w) = st3a (0, w); dsimp only [st2, st3a]
    by_cases h1 : 17 / 32 ≤ w.1 2
    · rw [dite_eq_left h1, dite_eq_left h1]
      change G.framing (_, scV_s3n v₁ hv₁_le (1 - 1)) = G.framing (_, ⟨0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp [scV_s3n, clamp01_s3n_of_le_zero le_rfl]))
    · by_cases h2 : -17 / 32 ≤ w.1 2
      · simp only [dite_eq_right h1, dite_eq_left h2]
        have hu_eq : max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * w.1 2)) = (32 / 17 : ℝ) * w.1 2 := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have h1u : 0 ≤ 1 - ((32 / 17 : ℝ) * w.1 2) ^ 2 := by nlinarith
        let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![(32 / 17 : ℝ) * w.1 2, Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          rw [Real.sq_sqrt h1u, add_sub_cancel, Real.sqrt_one]⟩
        have hpt : loopPt (0, w.1 2) = boundaryS1ToD2 z0 := Subtype.ext (PiLp.ext fun i => match i with
          | 0 => by simp [loopPt, boundaryS1ToD2, z0, hu_eq]
          | 1 => by
            change (1 - 2 * (0 : ℝ)) * Real.sqrt (1 - max (-1) (min 1 (32 / 17 * w.1 2)) ^ 2) =
              Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)
            rw [hu_eq]; ring)
        rw [hpt, hD_loop z0]; change _ = γ_fun z0; dsimp only [γ_fun]
        have h0z : 0 ≤ z0.1 1 := by
          change 0 ≤ Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)
          exact Real.sqrt_nonneg _
        rw [ite_eq_left h0z, show (17 / 32 : ℝ) * z0.1 0 = w.1 2 by change (17 / 32 : ℝ) * ((32 / 17 : ℝ) * w.1 2) = _; ring]
        dsimp only [β_path]; split_ifs with ha hb
        · rfl
        · congr 1; exact Subtype.ext (by simp [scB3_s3n, clamp01_s3n_of_le_zero le_rfl])
        · rfl
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right (by linarith), dite_eq_right (by linarith),
          dite_eq_right h2, dite_eq_right h2]
        change G.framing (_, scV_s3n v₂ hv₂_le (1 - 1)) = G.framing (_, ⟨0, _⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [scV_s3n, clamp01_s3n_of_le_zero le_rfl]))
  have h3a3b : ∀ w : SphereS2, H3a (1, w) = H3b (0, w) := fun w => by
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    have hlift_val : (liftHem (projXY (0, w))).1 = WithLp.toLp 2 ![w.1 0, w.1 1, |w.1 2|] :=
      PiLp.ext fun i => match i with
        | 0 => by change ((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 0 = w.1 0; simp
        | 1 => by change ((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 1 = w.1 1; simp
        | 2 => by
          change Real.sqrt (1 - (((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 0 ^ 2 +
            ((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 1 ^ 2)) = |w.1 2|
          simp only [sub_zero, one_smul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hsq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
    change st3a (1, w) = gHem (projXY (0, w)); dsimp only [st3a, gHem]
    by_cases h1 : 17 / 32 ≤ w.1 2
    · have hlw : liftHem (projXY (0, w)) = w := Subtype.ext (by
        rw [hlift_val, abs_of_nonneg (by linarith)]; exact PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl)
      rw [hlw, dite_eq_left h1, dite_eq_left h1]
    · by_cases h2 : -17 / 32 ≤ w.1 2
      · rw [dite_eq_right h1, dite_eq_left h2]
        have hD_val : D_loop (loopPt (1, w.1 2)) = G.core southPoleS2 := by
          have hu_eq : max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * w.1 2)) = (32 / 17 : ℝ) * w.1 2 := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have h1u : 0 ≤ 1 - ((32 / 17 : ℝ) * w.1 2) ^ 2 := by nlinarith
          let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(32 / 17 : ℝ) * w.1 2, -Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
            rw [Real.sq_sqrt h1u, add_sub_cancel, Real.sqrt_one]⟩
          have hpt : loopPt (1, w.1 2) = boundaryS1ToD2 z1 := Subtype.ext (PiLp.ext fun i => match i with
            | 0 => by simp [loopPt, boundaryS1ToD2, z1, hu_eq]
            | 1 => by
              change (1 - 2 * (1 : ℝ)) * Real.sqrt (1 - max (-1) (min 1 (32 / 17 * w.1 2)) ^ 2) =
                -Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)
              rw [hu_eq]; ring)
          rw [hpt, hD_loop z1]; change γ_fun z1 = _; dsimp only [γ_fun]
          by_cases hrt : 0 ≤ z1.1 1
          · rw [ite_eq_left hrt]
            change 0 ≤ -Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2) at hrt
            have hsr : Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2) = 0 := by linarith [Real.sqrt_nonneg (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)]
            have hsq1 : ((32 / 17 : ℝ) * w.1 2) ^ 2 = 1 := by have h0 := (Real.sqrt_eq_zero h1u).mp hsr; linarith
            rcases sq_eq_one_iff.mp hsq1 with hp | hn
            · exact False.elim (h1 (by linarith))
            · rw [show (17 / 32 : ℝ) * z1.1 0 = -17 / 32 by change (17 / 32 : ℝ) * ((32 / 17 : ℝ) * w.1 2) = _; linarith, hβ_neg]
          · rw [ite_eq_right hrt]
        rw [hD_val]
        by_cases heq : w.1 2 = -17 / 32
        · have hz_eq : (liftHem (projXY (0, w))).1 2 = 17 / 32 := by rw [hlift_val]; change |w.1 2| = 17 / 32; rw [heq]; norm_num
          rw [dite_eq_left (le_of_eq hz_eq.symm)]; congr 1; exact (Subtype.ext (capGVec_s3n_at_17_32 hz_eq)).symm
        · have hnot : ¬ (17 / 32 ≤ (liftHem (projXY (0, w))).1 2) := by
            rw [hlift_val]; change ¬ (17 / 32 ≤ |w.1 2|); push Not
            exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne h2 (Ne.symm heq)], not_le.mp h1⟩
          rw [dite_eq_right hnot]
      · push Not at h1 h2
        have hlw : liftHem (projXY (0, w)) = reflectZSphereS2 w := Subtype.ext (by
          rw [hlift_val, abs_of_neg (by linarith)]; exact PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl)
        rw [hlw, dite_eq_right (not_le.mpr h1), dite_eq_right (not_le.mpr h2), dite_eq_left (by change 17 / 32 ≤ -w.1 2; linarith)]
  obtain ⟨H12, h12_0, h12_1⟩ := homotopy_trans_s3n H1 H2 h12_match
  obtain ⟨H123a, h123a_0, h123a_1⟩ := homotopy_trans_s3n H12 H3a fun w => (h12_1 w).trans (h23a w)
  obtain ⟨Hall, hall_0, hall_1⟩ := homotopy_trans_s3n H123a H3b fun w => (h123a_1 w).trans (h3a3b w)
  exact nullhomotopy_ball_of_homotopy_const_s3n Hall
    (fun w => by
      rw [hall_0, h123a_0, h12_0]
      change st1 (0, w) = D.core w; dsimp only [st1]; split_ifs with ha hb
      · change N.ψ₁ ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = D.core w
        rw [sub_zero, one_smul, zero_smul, add_zero, hD_neck1 w ha.1 ha.2]
      · change N.ψ₂ ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = D.core w
        rw [sub_zero, one_smul, zero_smul, add_zero, hD_neck2 w hb.1 hb.2]
      · rfl)
    (fun w => by
      rw [hall_1]; change gHem (projXY (1, w)) = gHem ⟨0, mem_closedBall_self zero_le_one⟩
      congr 1; exact Subtype.ext (by change (1 - (1 : ℝ)) • _ = 0; rw [sub_self, zero_smul]))

/-- **Unconditional Upgrade of `SmoothDoubleTubeNeckData` to a Genuine `CInfFramedSphere M K`
(`smoothDoubleTube_to_cinfFramedSphere_4d`)**! -/
theorem smoothDoubleTube_to_cinfFramedSphere_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    let D := N.toAnnularCInfFramedSphere
    ∃ g : CInfFramedSphere M K,
      g.framing = D.framing ∧ g.core = D.core ∧
      (∀ y : SphereS2, sphereLocalCoreMap4D g y = annularSphereLocalCoreMap4D D y) ∧
      (∀ y : SphereS2, sphereLocalFramedMap4D g y = annularSphereLocalFramedMap4D D y) := by
  intro D
  obtain ⟨H_ball, hH_bdy⟩ := smoothDoubleTube_nullhomotopic_4d N H_L hHL_bdy hfill_M
  obtain ⟨g, hfr, hExt⟩ := D.toCInfFramedSphere_of_nullhomotopic H_ball hH_bdy
  refine ⟨g, hfr, ?_, fun y => ?_, fun y => ?_⟩
  · exact DFunLike.ext _ _ fun y => congrArg (fun f : C(SphereS2 × ClosedD2, M) => f (y, ⟨0, mem_closedBall_self zero_le_one⟩)) hfr
  · funext u; exact hExt y u 0
  · funext z; exact hExt y (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2

end SmoothDoubleTubeNullhomotopy

end Poincare4DModern.Outer
