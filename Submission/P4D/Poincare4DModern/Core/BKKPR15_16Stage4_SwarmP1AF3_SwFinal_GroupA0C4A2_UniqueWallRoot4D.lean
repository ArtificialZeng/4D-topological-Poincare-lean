/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4A1_SmoothAndZ2W3Deriv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0C4A2: Unique Wall Root `u_star` & `H'/P'` Negativity -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section UniqueWallRoot

/-- At every wall root `u₁ ∈ Ioo (1/256) (3/256)`, `1/2 < w₃ < z₂` is automatic and `H'(u₁) < 0`, `P'(u₁) < 0`. -/
lemma swFinalA0C4_wallRoot_deriv_neg {c_tot u₁ : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hu : u₁ ∈ Ioo (1 / 256 : ℝ) (3 / 256))
    (hz : swFinalA0C4Z2 u₁ ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hroot : (swFinalA0C4V c_tot u₁) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot u₁) 1)) :
    1 / 2 < swFinalA0C4W3 u₁ ∧ swFinalA0C4W3 u₁ < swFinalA0C4Z2 u₁ ∧
    ∃ dH dP : ℝ,
      HasDerivAt (fun u =>
        let v := swFinalA0C4V c_tot u
        let rv := Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2)
        (v 1) ^ 2 * Real.smoothTransition (4 * (v 1) ^ 2 - 1) - ((1 + c_tot * (rv - 1)) ^ 2 - 1)) dH u₁ ∧
      HasDerivAt (fun u => (swFinalA0C4V c_tot u) 0 * stripDeriv ((swFinalA0C4V c_tot u) 1)) dP u₁ ∧
      dH < 0 ∧ dP < 0 := by
  set z₂ := swFinalA0C4Z2 u₁
  set w₃ := swFinalA0C4W3 u₁
  set rv := Real.sqrt (z₂ ^ 2 + w₃ ^ 2)
  set fac := 1 + c_tot * (rv - 1)
  set v := swFinalA0C4V c_tot u₁
  set q := (v 1) ^ 2
  have hu0 : 0 < u₁ := by linarith [hu.1]
  have hweq := (swFinalA0C4_wall_equiv (u₁ := u₁) hc0).1.mp hroot
  have hrv_sq : rv ^ 2 = z₂ ^ 2 + w₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hrv_gt1 : 1 < rv := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, sq_nonneg w₃]
  have hrv_ne : rv ≠ 0 := by linarith
  have hfac_gt1 : 1 < fac := by nlinarith
  have hq_gt : 1 / 4 < q := by
    by_contra hle; push Not at hle
    have h0 : Real.smoothTransition (4 * q - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h0, mul_zero] at hweq; nlinarith
  have hw3_pos : 0 < w₃ := div_pos hu0 (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos z₂))
  have hq_eq : q = fac ^ 2 * (w₃ ^ 2 / rv ^ 2) := by
    change (fac * (w₃ / rv)) ^ 2 = fac ^ 2 * (w₃ ^ 2 / rv ^ 2); rw [mul_pow, div_pow]
  have hw3_lt_z2 : w₃ < z₂ := by
    by_contra hge; push Not at hge
    have h2 : 1 / 2 ≤ w₃ ^ 2 / (z₂ ^ 2 + w₃ ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith [hz.1]
    have hq_ge : fac ^ 2 / 2 ≤ q := by rw [hq_eq, hrv_sq]; nlinarith [sq_nonneg fac]
    have h1st : Real.smoothTransition (4 * q - 1) = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    rw [h1st, mul_one] at hweq
    have hw_ub : w₃ < 16 / 3 := by
      dsimp [w₃, swFinalA0C4W3]
      have hd := swFinalA0C4DFade_pos z₂
      have hd0 : 0 < swFinalA0C4DFade z₂ := lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) hd
      rw [div_lt_iff₀ hd0]; unfold swFinalA0C4RhoS at hd; linarith [hu.2]
    have hrv6 : rv < 6 := by nlinarith [hrv_sq, Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, hz.2, hw3_pos, hw_ub]
    have hfac_lt : fac < 21 / 16 := by nlinarith
    nlinarith
  have hrv_lt2 : rv < 2 := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.2, hw3_lt_z2]
  have hfac_le : fac ≤ 17 / 16 := by nlinarith
  have hw3_gt_half : 1 / 2 < w₃ := by
    by_contra hle; push Not at hle
    have hrv_sq_gt : (147 / 128 : ℝ) ^ 2 < rv ^ 2 := by nlinarith [hz.1, sq_nonneg w₃]
    have hw2 : w₃ ^ 2 ≤ 1 / 4 := by nlinarith
    have hq_lt : q < 1 / 4 := by
      rw [hq_eq, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hfac_le, hfac_gt1, hrv_sq_gt]
    linarith
  have hq_lt : q < 3 / 8 := by
    by_contra hge; push Not at hge
    have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
      have h := swFinalA0C4_smoothTransition_one_sub (1 / 2 : ℝ)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; linarith
    have hχ_ge : 1 / 2 ≤ Real.smoothTransition (4 * q - 1) := by
      rcases le_or_gt (4 * q - 1) 1 with h1 | h1
      · rw [← hhalf]; exact swFinalA0C4_smoothTransition_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ (by linarith)
      · rw [Real.smoothTransition.one_of_one_le h1.le]; norm_num
    nlinarith [hfac_le, hfac_gt1]
  have hrv_gt54 : 5 / 4 < rv := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, hw3_gt_half]
  have hrv_lt32 : rv < 3 / 2 := by
    have hq_mul : q * rv ^ 2 = fac ^ 2 * w₃ ^ 2 := by rw [hq_eq]; field_simp [hrv_ne]
    have hrv2 : 0 < rv ^ 2 := by positivity
    have hf2 : 1 < fac ^ 2 := by nlinarith
    have hw2_lt : w₃ ^ 2 < (3 / 8) * rv ^ 2 := by nlinarith [hq_lt, hq_mul, hrv2, hf2]
    nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.2, hrv_sq]
  obtain ⟨dz₂, dw₃, hz_d, hw_d, hdz2_gt, _, hdw3_neg, hrv_num_neg⟩ :=
    swFinalA0C4_z2_w3_deriv hu hz hw3_gt_half hw3_lt_z2.le
  have hsq_pos : 0 < z₂ ^ 2 + w₃ ^ 2 := by positivity
  have hrv_d : HasDerivAt (fun u => Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2))
      ((z₂ * dz₂ + w₃ * dw₃) / rv) u₁ := by
    have h1 := (Real.hasDerivAt_sqrt hsq_pos.ne').comp u₁ ((hz_d.pow 2).add (hw_d.pow 2))
    refine h1.congr_deriv ?_; dsimp [rv]; field_simp [hrv_ne]; ring
  set drv := (z₂ * dz₂ + w₃ * dw₃) / rv
  have hdrv_neg : drv < 0 := div_neg_of_neg_of_pos hrv_num_neg (by linarith)
  have hfac_d : HasDerivAt (fun u => 1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) - 1))
      (c_tot * drv) u₁ := by
    simpa using ((hrv_d.sub_const 1).const_mul c_tot).const_add 1
  have hv1_d : HasDerivAt (fun u => (swFinalA0C4V c_tot u) 1)
      ((c_tot * drv) * (w₃ / rv) + fac * ((dw₃ * rv - w₃ * drv) / rv ^ 2)) u₁ :=
    hfac_d.mul (hw_d.div hrv_d hrv_ne)
  set dv1 := (c_tot * drv) * (w₃ / rv) + fac * ((dw₃ * rv - w₃ * drv) / rv ^ 2)
  have hdv1_eq : dv1 = (1 - c_tot) * ((dw₃ * z₂ ^ 2 - w₃ * z₂ * dz₂) / rv ^ 3) + c_tot * dw₃ := by
    dsimp [dv1, drv, fac]; field_simp [hrv_ne]; linear_combination (1 - c_tot) * dw₃ * hrv_sq
  have hdv1_le : dv1 < (1 - c_tot) * (dw₃ * z₂ ^ 2 / rv ^ 3) := by
    rw [hdv1_eq]
    have h1 : 0 < (1 - c_tot) * (w₃ * z₂ * dz₂ / rv ^ 3) :=
      mul_pos (by linarith) (div_pos (mul_pos (mul_pos hw3_pos (by linarith [hz.1])) (by linarith)) (pow_pos (by linarith) 3))
    have h2 : c_tot * dw₃ < 0 := mul_neg_of_pos_of_neg hc0 hdw3_neg
    linarith [show (1 - c_tot) * ((dw₃ * z₂ ^ 2 - w₃ * z₂ * dz₂) / rv ^ 3) =
      (1 - c_tot) * (dw₃ * z₂ ^ 2 / rv ^ 3) - (1 - c_tot) * (w₃ * z₂ * dz₂ / rv ^ 3) by ring]
  have hq_d : HasDerivAt (fun u => (swFinalA0C4V c_tot u 1) ^ 2) (2 * v 1 * dv1) u₁ := by
    convert hv1_d.pow 2 using 1; ring
  set dq := 2 * v 1 * dv1
  have ht : 4 * q - 1 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have h4q_d : HasDerivAt (fun u => 4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1) (4 * dq) u₁ := by
    convert (hq_d.const_mul 4).sub_const 1 using 1
  have hχt_d : HasDerivAt (fun u => Real.smoothTransition (4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1))
      (Real.smoothTransition (4 * q - 1) * (1 - Real.smoothTransition (4 * q - 1)) *
        (1 / (4 * q - 1) ^ 2 + 1 / (1 - (4 * q - 1)) ^ 2) * (4 * dq)) u₁ :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun u => 4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1)
      u₁ (swFinalA0C4_smoothTransition_hasDerivAt ht.1 (by linarith [ht.2])) h4q_d
  set χt := Real.smoothTransition (4 * q - 1)
  set dχt := χt * (1 - χt) * (1 / (4 * q - 1) ^ 2 + 1 / (1 - (4 * q - 1)) ^ 2)
  have hH_d : HasDerivAt (fun u =>
      (swFinalA0C4V c_tot u 1) ^ 2 * Real.smoothTransition (4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1) -
        ((1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) - 1)) ^ 2 - 1))
      (dq * χt + q * (dχt * (4 * dq)) - 2 * fac * (c_tot * drv)) u₁ := by
    have h1 := hq_d.mul hχt_d
    have h2 := (hfac_d.pow 2).sub_const 1
    refine (h1.sub h2).congr_deriv ?_; ring
  set dH := dq * χt + q * (dχt * (4 * dq)) - 2 * fac * (c_tot * drv)
  have hχt_lt_half : χt < 1 / 2 := by
    have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
      have h := swFinalA0C4_smoothTransition_one_sub (1 / 2 : ℝ)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; linarith
    rw [← hhalf]; exact swFinalA0C4_smoothTransition_strictMonoOn ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2
  have hχt_pos : 0 < χt := Real.smoothTransition.pos_of_pos ht.1
  have hdχ_gt : 4 * χt < dχt := by
    have h8 := swFinalA0C4_inv_sq_sum_ge_eight ht.1 (by linarith [ht.2])
    have h4 : (4 : ℝ) < (1 - χt) * (1 / (4 * q - 1) ^ 2 + 1 / (1 - (4 * q - 1)) ^ 2) := by nlinarith [hχt_lt_half]
    dsimp [dχt]; nlinarith
  have hdH_neg : dH < 0 :=
    swFinalA0C4_dH_neg_alg hc0 hc16 hz.1 hw3_gt_half hrv_gt54 hrv_lt32 hfac_gt1 rfl rfl
      (by linarith) hq_lt hweq hχt_pos hdχ_gt hdz2_gt hdw3_neg rfl hdrv_neg hdv1_le rfl
  -- Deduce `dP < 0` from `(1 - P(u)^2) * den(u) = H(u)`!
  have hP_cd : ContDiff ℝ ∞ (fun u => (swFinalA0C4V c_tot u) 0 * stripDeriv ((swFinalA0C4V c_tot u) 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (swFinalA0C4V_contDiff c_tot)).mul
      (contDiff_stripDeriv.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (swFinalA0C4V_contDiff c_tot)))
  have hP_d := (hP_cd.differentiable (by simp) u₁).hasDerivAt
  set dP := deriv (fun u => (swFinalA0C4V c_tot u) 0 * stripDeriv ((swFinalA0C4V c_tot u) 1)) u₁
  have hden_cd : ContDiff ℝ ∞ (fun u => 1 - (swFinalA0C4V c_tot u 1) ^ 2 * (1 - Real.smoothTransition (4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1))) :=
    contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (swFinalA0C4V_contDiff c_tot)).pow 2 |>.mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (swFinalA0C4V_contDiff c_tot)).pow 2)).sub contDiff_const))))
  have hden_d := (hden_cd.differentiable (by simp) u₁).hasDerivAt
  have hId_eq : (fun u => (1 - ((swFinalA0C4V c_tot u) 0 * stripDeriv ((swFinalA0C4V c_tot u) 1)) ^ 2) *
      (1 - (swFinalA0C4V c_tot u 1) ^ 2 * (1 - Real.smoothTransition (4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1)))) =ᶠ[𝓝 u₁]
      (fun u => (swFinalA0C4V c_tot u 1) ^ 2 * Real.smoothTransition (4 * (swFinalA0C4V c_tot u 1) ^ 2 - 1) -
        ((1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) - 1)) ^ 2 - 1)) := by
    have hq_open : IsOpen {u : ℝ | (swFinalA0C4V c_tot u 1) ^ 2 < 1 / 2} :=
      isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (swFinalA0C4V_contDiff c_tot).continuous).pow 2) continuous_const
    filter_upwards [hq_open.mem_nhds (by change q < 1 / 2; linarith)] with u huq
    set vu := swFinalA0C4V c_tot u
    set qu := (vu 1) ^ 2
    have hdu_pos : 0 < 1 - qu * (1 - Real.smoothTransition (4 * qu - 1)) := by
      have h1 := Real.smoothTransition.nonneg (4 * qu - 1)
      have h2 := Real.smoothTransition.le_one (4 * qu - 1)
      nlinarith [sq_nonneg (vu 1), show qu < 1 / 2 from huq]
    have hsd_sq_u : stripDeriv (vu 1) ^ 2 = (1 - qu * (1 - Real.smoothTransition (4 * qu - 1)))⁻¹ := by
      unfold stripDeriv qu; rw [one_div, inv_pow, Real.sq_sqrt hdu_pos.le]
    have hrvu_pos : 0 < Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(swFinalA0C4Z2_bounds u).1, sq_nonneg (swFinalA0C4W3 u)])
    have hvsq_u : (vu 0) ^ 2 + qu = (1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2) - 1)) ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2)
      set rvu := Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2)
      set facu := 1 + c_tot * (rvu - 1)
      change (-(facu * (swFinalA0C4Z2 u / rvu))) ^ 2 + (facu * (swFinalA0C4W3 u / rvu)) ^ 2 = facu ^ 2
      field_simp [hrvu_pos.ne']; linear_combination -(facu ^ 2) * hsq
    have hmul : (vu 0 * stripDeriv (vu 1)) ^ 2 * (1 - qu * (1 - Real.smoothTransition (4 * qu - 1))) = (vu 0) ^ 2 := by
      rw [mul_pow, hsd_sq_u, mul_assoc, inv_mul_cancel₀ hdu_pos.ne', mul_one]
    linear_combination -hmul - hvsq_u
  have hP_val : v 0 * stripDeriv (v 1) = -1 := (swFinalA0C4_wall_equiv (u₁ := u₁) hc0).2.mpr hroot
  have hLHS_d := ((hasDerivAt_const u₁ (1 : ℝ)).sub (hP_d.pow 2)).mul hden_d
  have hd_eq := (hLHS_d.congr_of_eventuallyEq hId_eq.symm).unique hH_d
  simp only [Pi.sub_apply, Pi.pow_apply] at hd_eq
  rw [show (swFinalA0C4V c_tot u₁).ofLp 0 * stripDeriv ((swFinalA0C4V c_tot u₁).ofLp 1) = -1 from hP_val] at hd_eq
  have hden0 : 0 < 1 - q * (1 - χt) := by nlinarith [hq_lt, hχt_pos, Real.smoothTransition.le_one (4 * q - 1)]
  have hdP_neg : dP < 0 := by
    have : 2 * dP * (1 - q * (1 - χt)) = dH := by norm_num at hd_eq; change _ = _ at hd_eq; linarith
    nlinarith
  exact ⟨hw3_gt_half, hw3_lt_z2, dH, dP, hH_d, hP_d, hdH_neg, hdP_neg⟩

/-- Existence and uniqueness of the B-partner wall root `u₁_star ∈ Ioo (1/256) (3/256)` for ANY `0 < c_tot ≤ 1/16`. -/
theorem swFinalA0C4_unique_wallRoot {c_tot : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) :
    ∃! u_star : ℝ, u_star ∈ Ioo (1 / 256 : ℝ) (3 / 256) ∧
      swFinalA0C4Z2 u_star ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
      (swFinalA0C4V c_tot u_star) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot u_star) 1) := by
  let H : ℝ → ℝ := fun u =>
    let v := swFinalA0C4V c_tot u
    let rv := Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2)
    (v 1) ^ 2 * Real.smoothTransition (4 * (v 1) ^ 2 - 1) - ((1 + c_tot * (rv - 1)) ^ 2 - 1)
  have hH_cont : Continuous H := by
    have hv1 : Continuous (fun u => swFinalA0C4V c_tot u 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (swFinalA0C4V_contDiff c_tot).continuous
    have hrv : Continuous (fun u => Real.sqrt (swFinalA0C4Z2 u ^ 2 + swFinalA0C4W3 u ^ 2)) :=
      ((swFinalA0C4Z2_contDiff.continuous.pow 2).add (swFinalA0C4W3_contDiff.continuous.pow 2)).sqrt
    exact ((hv1.pow 2).mul ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      ((continuous_const.mul (hv1.pow 2)).sub continuous_const))).sub
      (((continuous_const.add (continuous_const.mul (hrv.sub continuous_const))).pow 2).sub continuous_const)
  have hz_lo : swFinalA0C4Z2 (1 / 256) = 9 / 8 := by
    rw [swFinalA0C4Z2_eq_on_band le_rfl (by norm_num),
      show (128 : ℝ) * (3 / 256 - 1 / 256) = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]; norm_num
  have hz_hi : swFinalA0C4Z2 (3 / 256) = 5 / 4 := by
    rw [swFinalA0C4Z2_eq_on_band (by norm_num) le_rfl,
      show (128 : ℝ) * (3 / 256 - 3 / 256) = 0 by norm_num, Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num
  have h147_mem : (147 / 128 : ℝ) ∈ Icc (swFinalA0C4Z2 (1 / 256)) (swFinalA0C4Z2 (3 / 256)) := by
    rw [hz_lo, hz_hi]; norm_num
  obtain ⟨u_lo, ⟨hulo_lo, hulo_hi⟩, hulo_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 256 : ℝ) ≤ 3 / 256)
    swFinalA0C4Z2_contDiff.continuous.continuousOn h147_mem
  have h148_mem : (148 / 128 : ℝ) ∈ Icc (swFinalA0C4Z2 (1 / 256)) (swFinalA0C4Z2 (3 / 256)) := by
    rw [hz_lo, hz_hi]; norm_num
  obtain ⟨u_hi, ⟨huhi_lo, huhi_hi⟩, huhi_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 256 : ℝ) ≤ 3 / 256)
    swFinalA0C4Z2_contDiff.continuous.continuousOn h148_mem
  have hz_mono : StrictMonoOn swFinalA0C4Z2 (Icc (1 / 256 : ℝ) (3 / 256)) := fun a ha b hb hab => by
    rw [swFinalA0C4Z2_eq_on_band ha.1 ha.2, swFinalA0C4Z2_eq_on_band hb.1 hb.2]
    have hlt := swFinalA0C4_smoothTransition_strictMonoOn
      (show (128 * (3 / 256 - b) : ℝ) ∈ Icc 0 1 from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (show (128 * (3 / 256 - a) : ℝ) ∈ Icc 0 1 from ⟨by linarith [ha.2], by linarith [ha.1]⟩) (by linarith)
    linarith
  have hulo_gt : 1 / 256 < u_lo := lt_of_le_of_ne hulo_lo (fun h => by rw [← h, hz_lo] at hulo_eq; norm_num at hulo_eq)
  have huhi_lt : u_hi < 3 / 256 := lt_of_le_of_ne huhi_hi (fun h => by rw [h, hz_hi] at huhi_eq; norm_num at huhi_eq)
  have hulo_lt_hi : u_lo < u_hi := by
    by_contra hge; push Not at hge
    have := hz_mono.monotoneOn ⟨huhi_lo, huhi_hi⟩ ⟨hulo_lo, hulo_hi⟩ hge; linarith
  have hw_lo_gt : swFinalA0C4Z2 u_lo < swFinalA0C4W3 u_lo := by
    unfold swFinalA0C4W3 swFinalA0C4DFade
    rw [hulo_eq, swV3BGlue04Bump1D_eq_one (by norm_num) (by norm_num) le_rfl]
    unfold swFinalA0C4RhoS; norm_num; linarith
  have hw_hi_lt : swFinalA0C4W3 u_hi < 1 / 2 := by
    unfold swFinalA0C4W3 swFinalA0C4DFade
    rw [huhi_eq, swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by norm_num))]
    norm_num; linarith
  have hH_lo_pos : 0 < H u_lo := by
    have hrv_sq := Real.sq_sqrt (by positivity : 0 ≤ swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2)
    have hrv_gt1 : 1 < Real.sqrt (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2) := by
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2), hulo_eq, sq_nonneg (swFinalA0C4W3 u_lo)]
    have hw_ub : swFinalA0C4W3 u_lo < 16 / 3 := by
      unfold swFinalA0C4W3; have hd := swFinalA0C4DFade_pos (swFinalA0C4Z2 u_lo)
      rw [div_lt_iff₀ (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) hd)]
      unfold swFinalA0C4RhoS at hd; linarith [hulo_hi]
    have hrv_lt6 : Real.sqrt (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2) < 6 := by
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2), hulo_eq, hw_ub]
    set fac := 1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2) - 1)
    have hfac_gt1 : 1 < fac := by nlinarith
    have hfac_lt : fac < 21 / 16 := by nlinarith
    have hq_ge : fac ^ 2 / 2 < (swFinalA0C4V c_tot u_lo 1) ^ 2 := by
      change fac ^ 2 / 2 < (fac * (swFinalA0C4W3 u_lo / Real.sqrt (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2))) ^ 2
      have h1 : (1 / 2 : ℝ) < swFinalA0C4W3 u_lo ^ 2 / (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hw_lo_gt, hulo_eq]
      have h2 : (fac * (swFinalA0C4W3 u_lo / Real.sqrt (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2))) ^ 2 =
          fac ^ 2 * (swFinalA0C4W3 u_lo ^ 2 / (swFinalA0C4Z2 u_lo ^ 2 + swFinalA0C4W3 u_lo ^ 2)) := by
        rw [mul_pow, div_pow, hrv_sq]
      rw [h2]; nlinarith [show (0 : ℝ) < fac ^ 2 by positivity]
    dsimp [H]; rw [Real.smoothTransition.one_of_one_le (by nlinarith)]; nlinarith
  have hH_hi_neg : H u_hi < 0 := by
    have hrv_sq := Real.sq_sqrt (by positivity : 0 ≤ swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2)
    have hrv_gt1 : 1 < Real.sqrt (swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2) := by
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2), huhi_eq, sq_nonneg (swFinalA0C4W3 u_hi)]
    have hw_pos : 0 < swFinalA0C4W3 u_hi := div_pos (by linarith) (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos _))
    have hrv_lt2 : Real.sqrt (swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2) < 2 := by
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2), huhi_eq, hw_hi_lt]
    set fac := 1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2) - 1)
    have hfac_gt1 : 1 < fac := by nlinarith
    have hfac_le : fac ≤ 17 / 16 := by nlinarith
    have hq_lt : (swFinalA0C4V c_tot u_hi 1) ^ 2 < 1 / 4 := by
      have hEq : (swFinalA0C4V c_tot u_hi 1) ^ 2 = fac ^ 2 * (swFinalA0C4W3 u_hi ^ 2 / (swFinalA0C4Z2 u_hi ^ 2 + swFinalA0C4W3 u_hi ^ 2)) := by
        change (fac * (swFinalA0C4W3 u_hi / Real.sqrt _)) ^ 2 = _; rw [mul_pow, div_pow, hrv_sq]
      rw [hEq, mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hw2 : swFinalA0C4W3 u_hi ^ 2 < 1 / 4 := by nlinarith
      nlinarith [huhi_eq]
    dsimp [H]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]; nlinarith
  obtain ⟨u_star, ⟨hus_lo, hus_hi⟩, hus_eq⟩ := intermediate_value_Icc' hulo_lt_hi.le hH_cont.continuousOn
    ⟨hH_hi_neg.le, hH_lo_pos.le⟩
  have hus_gt : u_lo < u_star := lt_of_le_of_ne hus_lo (fun h => by rw [← h] at hus_eq; linarith)
  have hus_lt : u_star < u_hi := lt_of_le_of_ne hus_hi (fun h => by rw [h] at hus_eq; linarith)
  have hus_band : u_star ∈ Ioo (1 / 256 : ℝ) (3 / 256) := ⟨by linarith, by linarith⟩
  have hus_z : swFinalA0C4Z2 u_star ∈ Ioo (147 / 128 : ℝ) (148 / 128) :=
    ⟨lt_of_eq_of_lt hulo_eq.symm (hz_mono ⟨hulo_lo, hulo_hi⟩ ⟨hus_band.1.le, hus_band.2.le⟩ hus_gt),
     lt_of_lt_of_eq (hz_mono ⟨hus_band.1.le, hus_band.2.le⟩ ⟨huhi_lo, huhi_hi⟩ hus_lt) huhi_eq⟩
  have hus_root : (swFinalA0C4V c_tot u_star) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot u_star) 1) :=
    (swFinalA0C4_wall_equiv (u₁ := u_star) hc0).1.mpr (sub_eq_zero.mp hus_eq)
  refine ⟨u_star, ⟨hus_band, hus_z, hus_root⟩, fun u₂ ⟨hu2_band, hu2_z, hu2_root⟩ => ?_⟩
  by_contra hne
  have htwo : ∀ a b : ℝ, a < b → a ∈ Ioo (1 / 256 : ℝ) (3 / 256) → b ∈ Ioo (1 / 256 : ℝ) (3 / 256) →
      swFinalA0C4Z2 a ∈ Ioo (147 / 128 : ℝ) (148 / 128) → swFinalA0C4Z2 b ∈ Ioo (147 / 128 : ℝ) (148 / 128) →
      (swFinalA0C4V c_tot a) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot a) 1) →
      (swFinalA0C4V c_tot b) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot b) 1) → False := by
    intro a b hab ha hb hza hzb hra hrb
    obtain ⟨_, _, dHa, _, hHa_d, _, hdHa_neg, _⟩ := swFinalA0C4_wallRoot_deriv_neg hc0 hc16 ha hza hra
    obtain ⟨_, _, dHb, _, hHb_d, _, hdHb_neg, _⟩ := swFinalA0C4_wallRoot_deriv_neg hc0 hc16 hb hzb hrb
    have hHa0 : H a = 0 := sub_eq_zero.mpr ((swFinalA0C4_wall_equiv (u₁ := a) hc0).1.mp hra)
    have hHb0 : H b = 0 := sub_eq_zero.mpr ((swFinalA0C4_wall_equiv (u₁ := b) hc0).1.mp hrb)
    have hneg_a : ∃ δa > 0, ∀ t, t ∈ Ioo a (a + δa) → H t < 0 := by
      have hmem : {s : ℝ | s⁻¹ • (H (a + s) - H a) < 0} ∈ 𝓝[>] (0 : ℝ) :=
        hHa_d.tendsto_slope_zero_right (Iio_mem_nhds hdHa_neg)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
      refine ⟨δ, hδ0, fun t ht => ?_⟩
      have hs0 : 0 < t - a := sub_pos.mpr ht.1
      have h1 : (t - a)⁻¹ • (H (a + (t - a)) - H a) < 0 :=
        hδ ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs0]; linarith [ht.2], hs0⟩
      rw [smul_eq_mul, add_sub_cancel, hHa0, sub_zero] at h1
      nlinarith [inv_pos.mpr hs0]
    have hpos_b : ∃ δb > 0, ∀ t, t ∈ Ioo (b - δb) b → 0 < H t := by
      have hmem : {s : ℝ | s⁻¹ • (H (b + s) - H b) < 0} ∈ 𝓝[<] (0 : ℝ) :=
        hHb_d.tendsto_slope_zero_left (Iio_mem_nhds hdHb_neg)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
      refine ⟨δ, hδ0, fun t ht => ?_⟩
      have hs0 : t - b < 0 := sub_neg.mpr ht.2
      have h1 : (t - b)⁻¹ • (H (b + (t - b)) - H b) < 0 :=
        hδ ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hs0]; linarith [ht.1], hs0⟩
      rw [smul_eq_mul, add_sub_cancel, hHb0, sub_zero] at h1
      nlinarith [inv_neg''.mpr hs0]
    obtain ⟨δa, hδa0, hδa⟩ := hneg_a
    obtain ⟨δb, hδb0, hδb⟩ := hpos_b
    let a' : ℝ := a + min (δa / 2) ((b - a) / 4)
    let b' : ℝ := b - min (δb / 2) ((b - a) / 4)
    have ha'_lt_b' : a' < b' := by
      dsimp [a', b']; linarith [min_le_right (δa / 2) ((b - a) / 4), min_le_right (δb / 2) ((b - a) / 4)]
    have hHa'_neg : H a' < 0 := hδa a' ⟨by dsimp [a']; linarith [lt_min (half_pos hδa0) (by linarith : 0 < (b - a) / 4)],
      by dsimp [a']; linarith [min_le_left (δa / 2) ((b - a) / 4)]⟩
    have hHb'_pos : 0 < H b' := hδb b' ⟨by dsimp [b']; linarith [min_le_left (δb / 2) ((b - a) / 4)],
      by dsimp [b']; linarith [lt_min (half_pos hδb0) (by linarith : 0 < (b - a) / 4)]⟩
    let S : Set ℝ := {t ∈ Icc a' b' | 0 ≤ H t}
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hH_cont)
    have hS_ne : S.Nonempty := ⟨b', ⟨ha'_lt_b'.le, le_rfl⟩, hHb'_pos.le⟩
    let c : ℝ := sInf S
    have hc_mem : c ∈ S := hS_cl.csInf_mem hS_ne ⟨a', fun t ht => ht.1.1⟩
    have hc_gt : a' < c := lt_of_le_of_ne hc_mem.1.1 (fun h => by rw [← h] at hc_mem; linarith [hc_mem.2, hHa'_neg])
    have hc_lt : c < b := lt_of_le_of_lt hc_mem.1.2 (by dsimp [b']; linarith [lt_min (half_pos hδb0) (by linarith : 0 < (b - a) / 4)])
    have hc_lt_a : a < c := lt_trans (by dsimp [a']; linarith [lt_min (half_pos hδa0) (by linarith : 0 < (b - a) / 4)]) hc_gt
    have hc_neg_left : ∀ t ∈ Ico a' c, H t < 0 := fun t ht => by
      by_contra hge; push Not at hge
      have hle : c ≤ t := csInf_le ⟨a', fun x hx => hx.1.1⟩ ⟨⟨ht.1, ht.2.le.trans hc_mem.1.2⟩, hge⟩
      linarith [ht.2]
    have hHc0 : H c = 0 := le_antisymm (by
      by_contra hpos; push Not at hpos
      obtain ⟨δc, hδc0, hδc⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hH_cont) c hpos
      let t := max a' (c - δc / 2)
      have ht_mem : t ∈ Ico a' c := ⟨le_max_left _ _, max_lt hc_gt (by linarith)⟩
      have ht_pos : 0 < H t := hδc (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht_mem.2])]
        linarith [le_max_right a' (c - δc / 2)])
      linarith [hc_neg_left t ht_mem]) hc_mem.2
    have hc_band : c ∈ Ioo (1 / 256 : ℝ) (3 / 256) := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hzc : swFinalA0C4Z2 c ∈ Ioo (147 / 128 : ℝ) (148 / 128) :=
      ⟨lt_trans hza.1 (hz_mono ⟨ha.1.le, ha.2.le⟩ ⟨hc_band.1.le, hc_band.2.le⟩ hc_lt_a),
       lt_trans (hz_mono ⟨hc_band.1.le, hc_band.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hc_lt) hzb.2⟩
    have hrc : (swFinalA0C4V c_tot c) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot c) 1) :=
      (swFinalA0C4_wall_equiv (u₁ := c) hc0).1.mpr (sub_eq_zero.mp hHc0)
    obtain ⟨_, _, dHc, _, hHc_d, _, hdHc_neg, _⟩ := swFinalA0C4_wallRoot_deriv_neg hc0 hc16 hc_band hzc hrc
    have hmem : {s : ℝ | s⁻¹ • (H (c + s) - H c) < 0} ∈ 𝓝[<] (0 : ℝ) :=
      hHc_d.tendsto_slope_zero_left (Iio_mem_nhds hdHc_neg)
    obtain ⟨δc, hδc0, hδc⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    let s : ℝ := -min (δc / 2) ((c - a') / 2)
    have hs_neg : s < 0 := neg_lt_zero.mpr (lt_min (half_pos hδc0) (half_pos (sub_pos.mpr hc_gt)))
    have h1 : s⁻¹ • (H (c + s) - H c) < 0 :=
      hδc ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hs_neg]; dsimp [s]; linarith [min_le_left (δc / 2) ((c - a') / 2)], hs_neg⟩
    rw [smul_eq_mul, hHc0, sub_zero] at h1
    have hcs_neg : H (c + s) < 0 := hc_neg_left (c + s) ⟨by dsimp [s]; linarith [min_le_right (δc / 2) ((c - a') / 2)], by linarith⟩
    have hpos : 0 < s⁻¹ * H (c + s) := mul_pos_of_neg_of_neg (inv_neg''.mpr hs_neg) hcs_neg
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact htwo u₂ u_star hlt hu2_band hus_band hu2_z hus_z hu2_root hus_root
  · exact htwo u_star u₂ hgt hus_band hu2_band hus_z hu2_z hus_root hu2_root

end UniqueWallRoot

#print axioms Poincare4DModern.Core.swFinalA0C4_wallRoot_deriv_neg
#print axioms Poincare4DModern.Core.swFinalA0C4_unique_wallRoot

end Poincare4DModern.Core
