/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C3_ParTorusRealWallInversion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B_NeckSafeV3BCenteredTorPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C4A1: Shared Cartesian Neck Curves, `smoothTransition` Derivative & `z₂/w₃` Bounds
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4A1_SmoothAndZ2W3Deriv4D`)

Defines the shared `#570`/`#575` Cartesian neck functions (`swFinalA0C4RhoS`, `swFinalA0C4DFade`,
`swFinalA0C4PhiY`, `swFinalA0C4Z2`, `swFinalA0C4W3`, `swFinalA0C4V`), proves exact even/odd
symmetries, `ContDiff ℝ ∞`, exact `Real.smoothTransition` derivative, strict `z₂' / w₃' / r_v'`
estimates (`swFinalA0C4_z2_w3_deriv`), and the exact wall equivalence (`swFinalA0C4_wall_equiv`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CartesianNeckCurves

/-- Shared `GroupA0B` puncture scale `ρ_s = 1 / 4096`. -/
def swFinalA0C4RhoS : ℝ := 1 / 4096

/-- Shared `GroupA0B` `z₃`-fade denominator `d_fade z₂`. -/
def swFinalA0C4DFade (z₂ : ℝ) : ℝ :=
  1 - (1 - 9 * swFinalA0C4RhoS) * swV3BGlue04Bump1D (143 / 128) (147 / 128) (1 / 128) z₂

/-- Shared `#570`/`#575` Cartesian `u₁`-plateau `φ_y`. -/
def swFinalA0C4PhiY (u₁ : ℝ) : ℝ :=
  swV3BGlue04Bump1D (-(1 / 256)) (1 / 256) (1 / 128) u₁

/-- Shared Cartesian neck height `z₂(u₁) = 5/4 - (1/8) * φ_y(u₁)`. -/
def swFinalA0C4Z2 (u₁ : ℝ) : ℝ :=
  5 / 4 - (1 / 8) * swFinalA0C4PhiY u₁

/-- Shared Cartesian neck `w₃(u₁) = u₁ / d_fade (z₂(u₁))`. -/
def swFinalA0C4W3 (u₁ : ℝ) : ℝ :=
  u₁ / swFinalA0C4DFade (swFinalA0C4Z2 u₁)

/-- Stage-1 `.parallelTorus` normal-fiber vector `v(c_tot, u₁)` for a B-partner Cartesian neck point. -/
def swFinalA0C4V (c_tot u₁ : ℝ) : Euc 2 :=
  let z₂ := swFinalA0C4Z2 u₁
  let w₃ := swFinalA0C4W3 u₁
  let rv := Real.sqrt (z₂ ^ 2 + w₃ ^ 2)
  let fac := 1 + c_tot * (rv - 1)
  WithLp.toLp 2 ![-(fac * (z₂ / rv)), fac * (w₃ / rv)]

lemma swFinalA0C4PhiY_neg (u₁ : ℝ) : swFinalA0C4PhiY (-u₁) = swFinalA0C4PhiY u₁ := by
  unfold swFinalA0C4PhiY swV3BGlue04Bump1D
  rw [mul_comm]; congr 2 <;> ring

lemma swFinalA0C4Z2_neg (u₁ : ℝ) : swFinalA0C4Z2 (-u₁) = swFinalA0C4Z2 u₁ := by
  unfold swFinalA0C4Z2; rw [swFinalA0C4PhiY_neg]

lemma swFinalA0C4W3_neg (u₁ : ℝ) : swFinalA0C4W3 (-u₁) = -swFinalA0C4W3 u₁ := by
  unfold swFinalA0C4W3; rw [swFinalA0C4Z2_neg, neg_div]

lemma swFinalA0C4V_neg (c_tot u₁ : ℝ) :
    swFinalA0C4V c_tot (-u₁) = WithLp.toLp 2 ![(swFinalA0C4V c_tot u₁) 0, -(swFinalA0C4V c_tot u₁) 1] := by
  ext i; fin_cases i
  · simp [swFinalA0C4V, swFinalA0C4Z2_neg, swFinalA0C4W3_neg]
  · simp [swFinalA0C4V, swFinalA0C4Z2_neg, swFinalA0C4W3_neg]; ring

lemma swFinalA0C4_flipV_neg (sgn : Bool) (c_tot u₁ : ℝ) :
    swarmParFlipV1 sgn (swFinalA0C4V c_tot (-u₁)) = swarmParFlipV1 (!sgn) (swFinalA0C4V c_tot u₁) := by
  ext i; fin_cases i <;> cases sgn <;> simp [swarmParFlipV1, swFinalA0C4V_neg]

lemma swFinalA0C4DFade_pos (z₂ : ℝ) : 9 * swFinalA0C4RhoS ≤ swFinalA0C4DFade z₂ := by
  unfold swFinalA0C4DFade swFinalA0C4RhoS
  have hb := swV3BGlue04Bump1D_bounds (143 / 128) (147 / 128) (1 / 128) z₂
  nlinarith

lemma swFinalA0C4DFade_contDiff : ContDiff ℝ ∞ swFinalA0C4DFade :=
  contDiff_const.sub (contDiff_const.mul (swV3BGlue04Bump1D_contDiff (143 / 128) (147 / 128) (1 / 128)))

lemma swFinalA0C4Z2_contDiff : ContDiff ℝ ∞ swFinalA0C4Z2 :=
  contDiff_const.sub (contDiff_const.mul (swV3BGlue04Bump1D_contDiff (-(1 / 256)) (1 / 256) (1 / 128)))

lemma swFinalA0C4W3_contDiff : ContDiff ℝ ∞ swFinalA0C4W3 :=
  contDiff_id.div (swFinalA0C4DFade_contDiff.comp swFinalA0C4Z2_contDiff)
    fun u => by linarith [swFinalA0C4DFade_pos (swFinalA0C4Z2 u), show (0 : ℝ) < 9 * swFinalA0C4RhoS by unfold swFinalA0C4RhoS; norm_num]

lemma swFinalA0C4Z2_bounds (u₁ : ℝ) : 9 / 8 ≤ swFinalA0C4Z2 u₁ ∧ swFinalA0C4Z2 u₁ ≤ 5 / 4 := by
  unfold swFinalA0C4Z2 swFinalA0C4PhiY
  have hb := swV3BGlue04Bump1D_bounds (-(1 / 256)) (1 / 256) (1 / 128) u₁
  exact ⟨by linarith, by linarith⟩

lemma swFinalA0C4V_contDiff (c_tot : ℝ) : ContDiff ℝ ∞ (swFinalA0C4V c_tot) := by
  have hsq_pos : ∀ u : ℝ, 0 < swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2 := fun u => by
    have hz := (swFinalA0C4Z2_bounds u).1; nlinarith [sq_nonneg (swFinalA0C4W3 u)]
  have hrv : ContDiff ℝ ∞ (fun u => Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2)) :=
    ((swFinalA0C4Z2_contDiff.pow 2).add (swFinalA0C4W3_contDiff.pow 2)).sqrt fun u => (hsq_pos u).ne'
  have hrv_ne : ∀ u : ℝ, Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) ≠ 0 := fun u =>
    (Real.sqrt_pos.mpr (hsq_pos u)).ne'
  have hfac : ContDiff ℝ ∞ (fun u => 1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) - 1)) :=
    contDiff_const.add (contDiff_const.mul (hrv.sub contDiff_const))
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hfac.mul (swFinalA0C4Z2_contDiff.div hrv hrv_ne)).neg
  · exact hfac.mul (swFinalA0C4W3_contDiff.div hrv hrv_ne)

lemma swFinalA0C4_inv_sq_sum_ge_eight {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (8 : ℝ) ≤ 1 / t ^ 2 + 1 / (1 - t) ^ 2 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hmul : 0 < t ^ 2 * (1 - t) ^ 2 := mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos h1t)
  have hadd : 1 / t ^ 2 + 1 / (1 - t) ^ 2 = ((1 - t) ^ 2 + t ^ 2) / (t ^ 2 * (1 - t) ^ 2) := by
    field_simp [ht0.ne', h1t.ne']
  rw [hadd, le_div_iff₀ hmul]
  have hp : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hq : t ^ 2 * (1 - t) ^ 2 ≤ 1 / 16 := by
    have : t ^ 2 * (1 - t) ^ 2 = (t * (1 - t)) ^ 2 := by ring
    rw [this]; nlinarith [mul_pos ht0 h1t]
  nlinarith [sq_nonneg (t - 1 / 2)]

lemma swFinalA0C4_smoothTransition_one_sub (t : ℝ) :
    1 - Real.smoothTransition t = Real.smoothTransition (1 - t) := by
  unfold Real.smoothTransition
  have hden : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
    rcases le_or_gt t 0 with h | h
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg t) (expNegInvGlue.pos_of_pos (by linarith))
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos h) (expNegInvGlue.nonneg (1 - t))
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - t))]; field_simp [hden.ne']; ring

lemma swFinalA0C4_smoothTransition_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt Real.smoothTransition
      (Real.smoothTransition t * (1 - Real.smoothTransition t) * (1 / t ^ 2 + 1 / (1 - t) ^ 2)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hhd (x : ℝ) (hx : 0 < x) : HasDerivAt expNegInvGlue (expNegInvGlue x * (1 / x ^ 2)) x := by
    have hev : expNegInvGlue =ᶠ[𝓝 x] fun s => Real.exp (-s⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx] with s hs
      have hs' : 0 < s := hs
      unfold expNegInvGlue; simp [not_le.mpr hs']
    have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (1 / x ^ 2) x := by
      convert (hasDerivAt_inv hx.ne').fun_neg using 1; rw [neg_neg, one_div]
    have hEq : expNegInvGlue x = Real.exp (-x⁻¹) := by
      unfold expNegInvGlue; simp [not_le.mpr hx]
    rw [hEq]; exact (h1.exp).congr_of_eventuallyEq hev
  have hA := hhd t ht0
  have hB0 := hhd (1 - t) h1t
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hB : HasDerivAt (fun s : ℝ => expNegInvGlue (1 - s)) (expNegInvGlue (1 - t) * (1 / (1 - t) ^ 2) * (-1)) t :=
    hB0.comp t hsub
  have hden_pos : 0 < expNegInvGlue t + expNegInvGlue (1 - t) :=
    add_pos (expNegInvGlue.pos_of_pos ht0) (expNegInvGlue.pos_of_pos h1t)
  have hq : HasDerivAt Real.smoothTransition _ t := hA.div (hA.add hB) hden_pos.ne'
  refine hq.congr_deriv ?_
  unfold Real.smoothTransition; field_simp [hden_pos.ne']; ring

lemma swFinalA0C4_smoothTransition_strictMonoOn :
    StrictMonoOn Real.smoothTransition (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => by
    rw [interior_Icc] at ht
    rw [(swFinalA0C4_smoothTransition_hasDerivAt ht.1 ht.2).deriv]
    have h1 : 0 < Real.smoothTransition t := Real.smoothTransition.pos_of_pos ht.1
    have h2 : 0 < 1 - Real.smoothTransition t := by
      rw [swFinalA0C4_smoothTransition_one_sub]; exact Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.2)
    have h3 : (0 : ℝ) < 1 / t ^ 2 + 1 / (1 - t) ^ 2 :=
      add_pos (div_pos zero_lt_one (sq_pos_of_pos ht.1)) (div_pos zero_lt_one (sq_pos_of_pos (sub_pos.mpr ht.2)))
    exact mul_pos (mul_pos h1 h2) h3

lemma swFinalA0C4Z2_eq_on_band {u₁ : ℝ} (hu0 : 1 / 256 ≤ u₁) (_hu1 : u₁ ≤ 3 / 256) :
    swFinalA0C4Z2 u₁ = 5 / 4 - (1 / 8) * Real.smoothTransition (128 * (3 / 256 - u₁)) := by
  unfold swFinalA0C4Z2 swFinalA0C4PhiY swV3BGlue04Bump1D
  have hL : Real.smoothTransition ((u₁ - (-(1 / 256) - 1 / 128)) / (1 / 128)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hL, one_mul]; congr 3; ring

lemma swFinalA0C4DFade_eq_on_band {z₂ : ℝ} (hz0 : 147 / 128 ≤ z₂) (_hz1 : z₂ ≤ 148 / 128) :
    swFinalA0C4DFade z₂ = 1 - (1 - 9 * swFinalA0C4RhoS) * Real.smoothTransition (128 * (148 / 128 - z₂)) := by
  unfold swFinalA0C4DFade swV3BGlue04Bump1D
  have hL : Real.smoothTransition ((z₂ - (143 / 128 - 1 / 128)) / (1 / 128)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hL, one_mul]; congr 3; ring

/-- Strict `z₂'`, `w₃'`, and `r_v'` estimates on the B-partner fade window. -/
lemma swFinalA0C4_z2_w3_deriv {u₁ : ℝ} (hu : u₁ ∈ Ioo (1 / 256 : ℝ) (3 / 256))
    (hz : swFinalA0C4Z2 u₁ ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hwlo : 1 / 2 < swFinalA0C4W3 u₁) (hwhi : swFinalA0C4W3 u₁ ≤ swFinalA0C4Z2 u₁) :
    ∃ dz₂ dw₃ : ℝ,
      HasDerivAt swFinalA0C4Z2 dz₂ u₁ ∧ HasDerivAt swFinalA0C4W3 dw₃ u₁ ∧
      16 < dz₂ ∧ dw₃ < swFinalA0C4W3 u₁ * (256 - 290 * dz₂) ∧ dw₃ < 0 ∧
      swFinalA0C4Z2 u₁ * dz₂ + swFinalA0C4W3 u₁ * dw₃ < 0 := by
  set z₂ := swFinalA0C4Z2 u₁
  set w₃ := swFinalA0C4W3 u₁
  set τ : ℝ := 128 * (3 / 256 - u₁)
  set s : ℝ := 128 * (148 / 128 - z₂)
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [τ]; linarith [hu.2], by dsimp [τ]; linarith [hu.1]⟩
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [hz.2], by dsimp [s]; linarith [hz.1]⟩
  have hz_eq : z₂ = 5 / 4 - (1 / 8) * Real.smoothTransition τ := swFinalA0C4Z2_eq_on_band hu.1.le hu.2.le
  have hχτ_lo : 3 / 4 < Real.smoothTransition τ := by linarith [hz.2, hz_eq]
  have hχτ_hi : Real.smoothTransition τ < 13 / 16 := by linarith [hz.1, hz_eq]
  have hev_z : swFinalA0C4Z2 =ᶠ[𝓝 u₁] fun u => 5 / 4 - (1 / 8) * Real.smoothTransition (128 * (3 / 256 - u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with u hmem using swFinalA0C4Z2_eq_on_band hmem.1.le hmem.2.le
  have hτ_d : HasDerivAt (fun u : ℝ => 128 * (3 / 256 - u)) (-128) u₁ := by
    convert ((hasDerivAt_const u₁ (3 / 256 : ℝ)).sub (hasDerivAt_id u₁)).const_mul 128 using 1
    · funext u; simp
    · norm_num
  have hz_d0 : HasDerivAt (fun u => (1 / 8 : ℝ) * Real.smoothTransition (128 * (3 / 256 - u)))
      ((1 / 8 : ℝ) * (Real.smoothTransition τ * (1 - Real.smoothTransition τ) * (1 / τ ^ 2 + 1 / (1 - τ) ^ 2) * (-128))) u₁ :=
    ((swFinalA0C4_smoothTransition_hasDerivAt hτ.1 hτ.2).comp u₁ hτ_d).const_mul (1 / 8 : ℝ)
  have hz_d : HasDerivAt swFinalA0C4Z2
      (16 * (Real.smoothTransition τ * (1 - Real.smoothTransition τ) * (1 / τ ^ 2 + 1 / (1 - τ) ^ 2))) u₁ := by
    have h1 := ((hasDerivAt_const u₁ (5 / 4 : ℝ)).sub hz_d0).congr_of_eventuallyEq hev_z
    refine h1.congr_deriv ?_; ring
  set dz₂ := 16 * (Real.smoothTransition τ * (1 - Real.smoothTransition τ) * (1 / τ ^ 2 + 1 / (1 - τ) ^ 2))
  have hdz2_gt : 16 < dz₂ := by
    have h8 := swFinalA0C4_inv_sq_sum_ge_eight hτ.1 hτ.2
    have hp : (9 / 64 : ℝ) < Real.smoothTransition τ * (1 - Real.smoothTransition τ) := by nlinarith
    dsimp [dz₂]; nlinarith
  have hev_d : swFinalA0C4DFade =ᶠ[𝓝 z₂] fun z =>
      1 - (1 - 9 * swFinalA0C4RhoS) * Real.smoothTransition (128 * (148 / 128 - z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with z hmem using swFinalA0C4DFade_eq_on_band hmem.1.le hmem.2.le
  have hs_d : HasDerivAt (fun z : ℝ => 128 * (148 / 128 - z)) (-128) z₂ := by
    convert ((hasDerivAt_const z₂ (148 / 128 : ℝ)).sub (hasDerivAt_id z₂)).const_mul 128 using 1
    · funext z; simp
    · norm_num
  have hdf_d0 : HasDerivAt (fun z => (1 - 9 * swFinalA0C4RhoS) * Real.smoothTransition (128 * (148 / 128 - z)))
      ((1 - 9 * swFinalA0C4RhoS) * (Real.smoothTransition s * (1 - Real.smoothTransition s) *
        (1 / s ^ 2 + 1 / (1 - s) ^ 2) * (-128))) z₂ :=
    ((swFinalA0C4_smoothTransition_hasDerivAt hs.1 hs.2).comp z₂ hs_d).const_mul (1 - 9 * swFinalA0C4RhoS)
  have hdf_d : HasDerivAt swFinalA0C4DFade
      (128 * (1 - 9 * swFinalA0C4RhoS) * (Real.smoothTransition s * (1 - Real.smoothTransition s) *
        (1 / s ^ 2 + 1 / (1 - s) ^ 2))) z₂ := by
    have h1 := ((hasDerivAt_const z₂ (1 : ℝ)).sub hdf_d0).congr_of_eventuallyEq hev_d
    refine h1.congr_deriv ?_; ring
  set dd := 128 * (1 - 9 * swFinalA0C4RhoS) * (Real.smoothTransition s * (1 - Real.smoothTransition s) *
    (1 / s ^ 2 + 1 / (1 - s) ^ 2))
  set df := swFinalA0C4DFade z₂
  have hdf_pos : 0 < df := lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos z₂)
  have hcomp_df : HasDerivAt (fun u => swFinalA0C4DFade (swFinalA0C4Z2 u)) (dd * dz₂) u₁ :=
    (hdf_d.comp u₁ hz_d : HasDerivAt (swFinalA0C4DFade ∘ swFinalA0C4Z2) (dd * dz₂) u₁)
  have hw3_d0 : HasDerivAt swFinalA0C4W3 ((1 * df - u₁ * (dd * dz₂)) / df ^ 2) u₁ :=
    (hasDerivAt_id u₁).div hcomp_df hdf_pos.ne'
  set dw₃ := (1 * df - u₁ * (dd * dz₂)) / df ^ 2
  have hdf_eq : df = 1 - (1 - 9 * swFinalA0C4RhoS) * Real.smoothTransition s :=
    swFinalA0C4DFade_eq_on_band hz.1.le hz.2.le
  have hdf_lo : 1 / 296 < df := by
    have hmul : w₃ * df = u₁ := div_mul_cancel₀ u₁ hdf_pos.ne'
    have hw_lt : w₃ < 37 / 32 := lt_of_le_of_lt hwhi (by linarith [hz.2])
    nlinarith [hu.1]
  have hdf_hi : df < 3 / 128 := by
    have hmul : w₃ * df = u₁ := div_mul_cancel₀ u₁ hdf_pos.ne'
    nlinarith [hu.2, hwlo]
  have hrem_eq : (1 - 9 * swFinalA0C4RhoS) * (1 - Real.smoothTransition s) = df - 9 * swFinalA0C4RhoS := by
    rw [hdf_eq]; ring
  have hrem_ge : (1 / 3 : ℝ) * df < (1 - 9 * swFinalA0C4RhoS) * (1 - Real.smoothTransition s) := by
    rw [hrem_eq]; unfold swFinalA0C4RhoS at *; linarith
  have hχs_gt : 31 / 32 < Real.smoothTransition s := by
    have h1 := hrem_eq; unfold swFinalA0C4RhoS at h1; linarith [hdf_hi]
  have hdd_gt : 290 * df < dd := by
    have h8 := swFinalA0C4_inv_sq_sum_ge_eight hs.1 hs.2
    have h1 : 0 < (1 - 9 * swFinalA0C4RhoS) * (1 - Real.smoothTransition s) := by linarith
    have h2 : dd = 128 * ((1 - 9 * swFinalA0C4RhoS) * (1 - Real.smoothTransition s)) *
        (Real.smoothTransition s * (1 / s ^ 2 + 1 / (1 - s) ^ 2)) := by dsimp [dd]; ring
    have hprod : (31 / 4 : ℝ) < Real.smoothTransition s * (1 / s ^ 2 + 1 / (1 - s) ^ 2) := by nlinarith
    rw [h2]; nlinarith
  have hdw3_lt : dw₃ < w₃ * (256 - 290 * dz₂) := by
    have hu0 : (0 : ℝ) < u₁ := by linarith [hu.1]
    have hEq : dw₃ = w₃ * (1 / u₁ - (dd / df) * dz₂) := by
      have hw_eq : w₃ = u₁ / df := rfl
      rw [hw_eq]; dsimp [dw₃]; field_simp [hdf_pos.ne', hu0.ne']
    rw [hEq]
    have h1u : 1 / u₁ < 256 := by rw [div_lt_iff₀ hu0]; linarith [hu.1]
    have hdd_df : 290 < dd / df := (lt_div_iff₀ hdf_pos).mpr hdd_gt
    have hinner : 1 / u₁ - (dd / df) * dz₂ < 256 - 290 * dz₂ := by nlinarith [hdz2_gt, h1u, hdd_df]
    nlinarith [hwlo, hinner]
  have hdw3_neg : dw₃ < 0 := by nlinarith [hwlo, hdz2_gt, hdw3_lt]
  have hrv_neg : z₂ * dz₂ + w₃ * dw₃ < 0 := by
    have hwsq : (1 / 4 : ℝ) < w₃ ^ 2 := by nlinarith [hwlo]
    have hmul : w₃ * dw₃ < w₃ ^ 2 * (256 - 290 * dz₂) := by nlinarith [hwlo, hdw3_lt]
    have h2 : w₃ ^ 2 * (256 - 290 * dz₂) < (1 / 4) * (256 - 290 * dz₂) := by nlinarith [hdz2_gt]
    nlinarith [hz.2, hdz2_gt]
  exact ⟨dz₂, dw₃, hz_d, hw3_d0, hdz2_gt, hdw3_lt, hdw3_neg, hrv_neg⟩

lemma swFinalA0C4_wall_equiv {c_tot u₁ : ℝ} (hc0 : 0 < c_tot) :
    let v := swFinalA0C4V c_tot u₁
    let z₂ := swFinalA0C4Z2 u₁
    let w₃ := swFinalA0C4W3 u₁
    let rv := Real.sqrt (z₂ ^ 2 + w₃ ^ 2)
    let fac := 1 + c_tot * (rv - 1)
    let q := (v 1) ^ 2
    (v 0 = s31cParTorusStripG (v 1) ↔ q * Real.smoothTransition (4 * q - 1) = fac ^ 2 - 1) ∧
    (v 0 * stripDeriv (v 1) = -1 ↔ v 0 = s31cParTorusStripG (v 1)) := by
  intro v z₂ w₃ rv fac q
  have hz_pos : 0 < z₂ := by linarith [(swFinalA0C4Z2_bounds u₁).1]
  have hrv_gt1 : 1 < rv := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ z₂ ^ 2 + w₃ ^ 2)
    nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), sq_nonneg w₃, (swFinalA0C4Z2_bounds u₁).1]
  have hrv_ne : rv ≠ 0 := by linarith
  have hfac_gt1 : 1 < fac := by nlinarith
  have hv0_neg : v 0 < 0 := by
    change -(fac * (z₂ / rv)) < 0
    have : 0 < fac * (z₂ / rv) := mul_pos (by linarith) (div_pos hz_pos (by linarith))
    linarith
  have hsd_pos : 0 < stripDeriv (v 1) := lt_of_lt_of_le zero_lt_one (stripDeriv_bounds (v 1)).1
  have h2 : v 0 * stripDeriv (v 1) = -1 ↔ v 0 = s31cParTorusStripG (v 1) := by
    unfold s31cParTorusStripG
    constructor
    · intro h; field_simp [hsd_pos.ne'] at h ⊢; linarith
    · intro h; rw [h]; field_simp [hsd_pos.ne']
  have hv_sq : (v 0) ^ 2 + q = fac ^ 2 := by
    have hsq : rv ^ 2 = z₂ ^ 2 + w₃ ^ 2 := Real.sq_sqrt (by positivity)
    change (-(fac * (z₂ / rv))) ^ 2 + (fac * (w₃ / rv)) ^ 2 = fac ^ 2
    field_simp [hrv_ne]
    nlinarith [hsq]
  have hden_pos : 0 < 1 - q * (1 - Real.smoothTransition (4 * q - 1)) := by
    have hb := Real.smoothTransition.le_one (4 * q - 1)
    have hnn := Real.smoothTransition.nonneg (4 * q - 1)
    by_cases hq1 : q ≤ 1 / 2
    · nlinarith [sq_nonneg (v 1)]
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
  have hsd_sq : (stripDeriv (v 1)) ^ 2 = (1 - q * (1 - Real.smoothTransition (4 * q - 1)))⁻¹ := by
    unfold stripDeriv q; rw [one_div, inv_pow, Real.sq_sqrt hden_pos.le]
  refine ⟨?_, h2⟩
  rw [← h2]
  constructor
  · intro h
    have hsq1 : (v 0) ^ 2 * (stripDeriv (v 1)) ^ 2 = 1 := by
      have : (v 0 * stripDeriv (v 1)) ^ 2 = (-1) ^ 2 := by rw [h]
      linarith
    rw [hsd_sq, mul_inv_eq_one₀ hden_pos.ne'] at hsq1; linarith
  · intro h
    have hsq1 : (v 0 * stripDeriv (v 1)) ^ 2 = 1 := by
      rw [mul_pow, hsd_sq, mul_inv_eq_one₀ hden_pos.ne']; linarith
    have hneg : v 0 * stripDeriv (v 1) < 0 := mul_neg_of_neg_of_pos hv0_neg hsd_pos
    nlinarith

/-- Pure algebraic `dH < 0` inequality (isolated so `nlinarith` runs in `< 50ms`). -/
lemma swFinalA0C4_dH_neg_alg {c_tot z₂ w₃ rv fac v1 q χt dχt dz₂ dw₃ drv dv1 dq : ℝ}
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hz1 : 147 / 128 < z₂) (hw0 : 1 / 2 < w₃) (hrv54 : 5 / 4 < rv) (hrv32 : rv < 3 / 2)
    (hfac1 : 1 < fac) (hfac_def : fac = 1 + c_tot * (rv - 1))
    (hv1_eq : v1 = fac * (w₃ / rv)) (hq0 : 0 < q) (hq_lt : q < 3 / 8) (hweq : q * χt = fac ^ 2 - 1)
    (hχt0 : 0 < χt) (hdχ : 4 * χt < dχt) (hdz2 : 16 < dz₂) (hdw3 : dw₃ < 0)
    (hdrv_def : drv = (z₂ * dz₂ + w₃ * dw₃) / rv) (hdrv_neg : drv < 0)
    (hdv1_le : dv1 < (1 - c_tot) * (dw₃ * z₂ ^ 2 / rv ^ 3)) (hdq_def : dq = 2 * v1 * dv1) :
    dq * χt + q * (dχt * (4 * dq)) - 2 * fac * (c_tot * drv) < 0 := by
  have hrv0 : 0 < rv := by linarith
  have hpos_f : 0 < fac ^ 2 - 1 := by nlinarith
  have hdv1_neg : dv1 < 0 :=
    lt_trans hdv1_le (mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hdw3 (sq_pos_of_pos (by linarith))) (pow_pos hrv0 3)))
  have hv1_gt : w₃ / rv < v1 := by rw [hv1_eq]; nlinarith [div_pos (by linarith : 0 < w₃) hrv0]
  have hdq_neg : dq < 0 := by rw [hdq_def]; nlinarith [div_pos (by linarith : 0 < w₃) hrv0]
  have hterm1 : (56 / 3 : ℝ) * (-dq) * (fac ^ 2 - 1) < -(dq * χt + q * (dχt * (4 * dq))) := by
    have h1 : -(dq * χt + q * (dχt * (4 * dq))) = (-dq) * (χt + 4 * q * dχt) := by ring
    rw [h1, ← hweq]
    have h2a : 4 * q * (4 * χt) < 4 * q * dχt := by nlinarith
    have h2b : (56 / 3 : ℝ) * q < 1 + 16 * q := by linarith
    have h2 : (56 / 3 : ℝ) * (q * χt) < χt + 4 * q * dχt := by nlinarith
    nlinarith
  have hndv1 : (1 - c_tot) * ((-dw₃) * z₂ ^ 2 / rv ^ 3) < -dv1 := by
    linarith [show (1 - c_tot) * ((-dw₃) * z₂ ^ 2 / rv ^ 3) = -((1 - c_tot) * (dw₃ * z₂ ^ 2 / rv ^ 3)) by ring]
  have hdrv_lt : -drv < w₃ * (-dw₃) / rv := by
    rw [hdrv_def, ← neg_div, div_lt_div_iff_of_pos_right hrv0]; nlinarith
  have hneg_dq : 2 * (1 - c_tot) * (z₂ ^ 2 / rv ^ 3) * (-drv) < -dq := by
    have hposA : 0 < (1 - c_tot) * ((-dw₃) * z₂ ^ 2 / rv ^ 3) :=
      mul_pos (by linarith) (div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (pow_pos hrv0 3))
    have hstep1 : 2 * (w₃ / rv) * ((1 - c_tot) * ((-dw₃) * z₂ ^ 2 / rv ^ 3)) < -dq := by
      rw [hdq_def]; nlinarith [div_pos (by linarith : 0 < w₃) hrv0]
    have hEq : 2 * (w₃ / rv) * ((1 - c_tot) * ((-dw₃) * z₂ ^ 2 / rv ^ 3)) =
        2 * (1 - c_tot) * (z₂ ^ 2 / rv ^ 3) * (w₃ * (-dw₃) / rv) := by ring
    rw [hEq] at hstep1
    have hcpos : 0 < 2 * (1 - c_tot) * (z₂ ^ 2 / rv ^ 3) :=
      mul_pos (by linarith) (div_pos (sq_pos_of_pos (by linarith)) (pow_pos hrv0 3))
    nlinarith
  have hcoeff_gt : (13 : ℝ) < (56 / 3 : ℝ) * (2 * (1 - c_tot) * (z₂ ^ 2 / rv ^ 3)) := by
    have hz2_lo : (147 / 128 : ℝ) ^ 2 < z₂ ^ 2 := by nlinarith
    have hrv3_hi : rv ^ 3 < (3 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hrv32 hrv0.le (by norm_num)
    have hdiv_gt : (147 / 128 : ℝ) ^ 2 / (3 / 2 : ℝ) ^ 3 < z₂ ^ 2 / rv ^ 3 := by
      rw [div_lt_div_iff₀ (by norm_num) (pow_pos hrv0 3)]; nlinarith
    have h1c : (15 / 16 : ℝ) ≤ 1 - c_tot := by linarith
    have hprod : (15 / 16 : ℝ) * ((147 / 128 : ℝ) ^ 2 / (3 / 2 : ℝ) ^ 3) < (1 - c_tot) * (z₂ ^ 2 / rv ^ 3) := by
      nlinarith [show (0 : ℝ) < (147 / 128 : ℝ) ^ 2 / (3 / 2 : ℝ) ^ 3 by norm_num]
    linarith
  have hfac_term : -(2 * fac * (c_tot * drv)) < 5 * (-drv) * (fac ^ 2 - 1) := by
    have hfac_eq : fac ^ 2 - 1 = (fac + 1) * c_tot * (rv - 1) := by rw [hfac_def]; ring
    rw [hfac_eq]
    have : 2 * fac < 5 * (fac + 1) * (rv - 1) := by nlinarith
    have hc_drv : 0 < c_tot * (-drv) := mul_pos hc0 (by linarith)
    nlinarith
  have hbig : 13 * (-drv) * (fac ^ 2 - 1) < -(dq * χt + q * (dχt * (4 * dq))) := by
    have h1 : 13 * (-drv) < (56 / 3 : ℝ) * (-dq) := by nlinarith
    nlinarith
  linarith [show (0 : ℝ) < (-drv) * (fac ^ 2 - 1) by nlinarith]

end CartesianNeckCurves

#print axioms Poincare4DModern.Core.swFinalA0C4_z2_w3_deriv
#print axioms Poincare4DModern.Core.swFinalA0C4_wall_equiv

end Poincare4DModern.Core
