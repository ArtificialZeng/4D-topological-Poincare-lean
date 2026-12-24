/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4B2_BijInjAndConv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0C4: Concrete Single-Crossing & Multi-Crossing B-Partner Neck Wall Patches -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerNeckWallPatch

private lemma a0c4_fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · omega

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}

/-- Core agreement and full strip-exterior `v6StepDKbB Qv` clearance for any matching odd `h_y`. -/
lemma swFinalA0C4_core_and_clear
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ c_tot t_p : ℝ} {q_p : Euc 2} {k_exp : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (hk0 : 0 < k_exp)
    (C : SwFinalA0C4PatchCtx Qv.Q.S.κ l sgn α ρ c_tot t_p q_p k_exp)
    (h_y : ℝ → ℝ)
    (hy_odd : ∀ y, h_y (-y) = -h_y y)
    (hy_maps : ∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y ∈ Ioo (1 / 256 : ℝ) (3 / 256))
    (hy_aff : ∀ y ∈ Icc (1 / 128 - C.R_bad_u) (1 / 128 + C.R_bad_u), h_y y = C.u_star + C.ε_y * (y - 1 / 128))
    (hy_uniq : ∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y = C.u_star → y = 1 / 128) :
    (∀ i (u' : Euc 2), ‖u' - C.D_two.w i‖ < C.D_two.R_out i →
      let u : Euc 2 := k_exp⁻¹ • (u' - q_p)
      swFinalA0C4Z2 (h_y (u 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
      |h_y (u 1)| ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 (h_y (u 1))) ∧
      swFinalA0CShiftedRealWallChart Qv (C.D_two.l_of i) (C.D_two.θ_of i) (C.D_two.θ₀_of i) (C.D_two.e_of i) (C.D_two.ε_n i)
        (C.D_two.ru_of i) (C.D_two.ww_of i) (C.D_two.g₀_of i) (C.D_two.g₁_of i) (euc2ProdToEuc4 (u', 0)) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
          (rotAngle2D t_p torusBaseE0) (swFinalA0C4V c_tot (h_y (u 1)))))) ∧
    (∀ (u : Euc 2), |u 0| < 9 * swFinalA0C4RhoS * (3 / 8) →
      |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) →
      swFinalA0C4Z2 (h_y (u 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) →
      1 / 2 < |swFinalA0C4W3 (h_y (u 1))| →
      |swFinalA0C4W3 (h_y (u 1))| ≤ swFinalA0C4Z2 (h_y (u 1)) →
      (∀ i : Fin C.D_two.m, q_p + k_exp • u ∉ ball (C.D_two.w i) (C.D_two.r_bad i)) →
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
        (rotAngle2D t_p torusBaseE0) (swFinalA0C4V c_tot (h_y (u 1))))) ∉ v6StepDKbB Qv) := by
  have hR := C.hR_ord
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  refine ⟨?_, ?_⟩
  · intro (i : Fin 2) u' hu'
    set u : Euc 2 := k_exp⁻¹ • (u' - q_p)
    have hu'_le : ‖u' - C.w_pt i‖ ≤ k_exp * C.R_out_u := hu'.le
    have hy_Ioo := (C.hBall_coords hk0 i u' hu'_le).2.2.2
    have hprop := C.hProp_i i (C.y_lin i u') ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
    have hu1_eq : (if i = 0 then h_y (u 1) else -h_y (u 1)) = C.y_lin i u' := by
      have h1 : |u' 1 - C.w_pt i 1| ≤ k_exp * C.R_out_u :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - C.w_pt i) 1).trans hu'_le
      rcases a0c4_fin2 i with rfl | rfl
      · have hu1_mem : u 1 ∈ Icc (1 / 128 - C.R_bad_u) (1 / 128 + C.R_bad_u) := by
          have hEq : u 1 - 1 / 128 = (u' 1 - C.w_pt 0 1) / k_exp := by
            dsimp [u, SwFinalA0C4PatchCtx.w_pt, SwFinalA0C4PatchCtx.w_u]; simp; field_simp [hk0.ne']; ring
          have hab : |u 1 - 1 / 128| ≤ C.R_out_u := by rw [hEq, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]; linarith
          exact ⟨by linarith [(abs_le.mp hab).1, hR.2.2.2], by linarith [(abs_le.mp hab).2, hR.2.2.2]⟩
        simp only [↓reduceIte]; rw [hy_aff (u 1) hu1_mem]
        simp only [SwFinalA0C4PatchCtx.y_lin, ↓reduceIte, u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · have hu1_mem : -(u 1) ∈ Icc (1 / 128 - C.R_bad_u) (1 / 128 + C.R_bad_u) := by
          have hEq : -(u 1) - 1 / 128 = -((u' 1 - C.w_pt 1 1) / k_exp) := by
            dsimp [u, SwFinalA0C4PatchCtx.w_pt, SwFinalA0C4PatchCtx.w_u]; simp; field_simp [hk0.ne']; ring
          have hab : |-(u 1) - 1 / 128| ≤ C.R_out_u := by rw [hEq, abs_neg, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]; linarith
          exact ⟨by linarith [(abs_le.mp hab).1, hR.2.2.2], by linarith [(abs_le.mp hab).2, hR.2.2.2]⟩
        have hneg : -h_y (u 1) = h_y (-(u 1)) := (hy_odd (u 1)).symm
        simp only [one_ne_zero, ↓reduceIte]; rw [hneg, hy_aff (-(u 1)) hu1_mem]
        simp only [SwFinalA0C4PatchCtx.y_lin, one_ne_zero, ↓reduceIte, u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hz2_eq : swFinalA0C4Z2 (h_y (u 1)) = swFinalA0C4Z2 (C.y_lin i u') := by
      rcases a0c4_fin2 i with rfl | rfl
      · simp only [↓reduceIte] at hu1_eq; rw [hu1_eq]
      · simp only [one_ne_zero, ↓reduceIte] at hu1_eq
        rw [← swFinalA0C4Z2_neg, hu1_eq]
    have habs_eq : |h_y (u 1)| = C.y_lin i u' := by
      have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
      have hy_pos : 0 < C.y_lin i u' := by
        have hmem_Ioo : C.y_lin i u' ∈ Ioo (1 / 256 : ℝ) (3 / 256) :=
          C.hδp_sub ⟨by linarith [hy_Ioo.1, h1], by linarith [hy_Ioo.2, h1]⟩
        linarith [hmem_Ioo.1]
      rcases a0c4_fin2 i with rfl | rfl
      · simp only [↓reduceIte] at hu1_eq; rw [hu1_eq, abs_of_pos hy_pos]
      · simp only [one_ne_zero, ↓reduceIte] at hu1_eq
        rw [← abs_neg, hu1_eq, abs_of_pos hy_pos]
    refine ⟨hz2_eq.symm ▸ hprop.1, by rw [habs_eq, hz2_eq]; exact hprop.2.1, ?_⟩
    have hmod := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i u' hu'_le).2.2.2.2.2.2
    have hpar_eq : swarmParTorusMap sgn α ρ (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
        (rotAngle2D t_p torusBaseE0) (swFinalA0C4V c_tot (h_y (u 1)))) =
        swarmParTorusMap (C.sgn_i i) α ρ (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng (C.w1_lin u')) torusAntiE0)
          C.φ₀_vec (swFinalA0C4V c_tot (C.y_lin i u'))) := by
      have hw1_u : u 0 / (9 * swFinalA0C4RhoS) = C.w1_lin u' := by simp [u, SwFinalA0C4PatchCtx.w1_lin]
      rw [hw1_u]
      rcases a0c4_fin2 i with rfl | rfl
      · simp only [↓reduceIte] at hu1_eq; rw [hu1_eq]; rfl
      · simp only [one_ne_zero, ↓reduceIte] at hu1_eq
        have hhy : h_y (u 1) = -C.y_lin 1 u' := by linarith
        rw [hhy]
        obtain ⟨_, hv0_a, hv1_a⟩ := swFinalA0C4_V_box hc0 hc16 hprop.1 hprop.2.2.1 hprop.2.2.2.1.le
        have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
        have hθn : ‖rotAngle2D (swV3BGlue06ThetaAng (C.w1_lin u')) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusAntiE0]
        have hL := (r2b_swarmParTorusMap_apply_open sgn hα16 hρ0 hρ32 hθn C.hφ0_norm
          (v := swFinalA0C4V c_tot (-C.y_lin 1 u'))
          (by rw [swFinalA0C4V_neg]; simpa using hv0_a) (by rw [swFinalA0C4V_neg]; simpa using hv1_a)).1
        have hR := (r2b_swarmParTorusMap_apply_open (!sgn) hα16 hρ0 hρ32 hθn C.hφ0_norm hv0_a hv1_a).1
        change swarmParTorusMap sgn α ρ (torusThickMap _ C.φ₀_vec _) = swarmParTorusMap (!sgn) α ρ (torusThickMap _ C.φ₀_vec _)
        rw [hL, hR, swFinalA0C4_flipV_neg]
    rw [hpar_eq, hmod]
    unfold swFinalA0CShiftedRealWallChart swCaseAAltRealWallChart
    apply congrArg (Qv.Q.cornerChart l).chart.scaledEmbed
    have h1 : euc4FstCLM (euc2ProdToEuc4 (u', (0 : Euc 2))) = u' := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', 0))).1 = u'; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc4SndCLM (euc2ProdToEuc4 (u', (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, h2]
    apply congrArg (swCaseAAltRealWallModel (C.D_two.θ_of i) (C.D_two.θ₀_of i) (C.D_two.e_of i))
    ext k; fin_cases k <;> simp [SwFinalA0C4PatchCtx.D_two]
  · intro u hu0 hu1 hz_band hw_lo hw_hi hout hmem
    set w₁ := u 0 / (9 * swFinalA0C4RhoS)
    have hw1_38 : w₁ ∈ Icc (-(3 / 8 : ℝ)) (3 / 8) := by
      have hab : |w₁| < 3 / 8 := by dsimp [w₁]; rw [abs_div, abs_of_pos C.hρs0, div_lt_iff₀ C.hρs0]; linarith
      exact ⟨(abs_lt.mp hab).1.le, (abs_lt.mp hab).2.le⟩
    have hhy_abs_band : |h_y (u 1)| ∈ Ioo (1 / 256 : ℝ) (3 / 256) := by
      rcases le_or_gt 0 (u 1) with hp | hn
      · rw [abs_of_nonneg hp] at hu1
        have hm := hy_maps (u 1) hu1
        rw [abs_of_pos (by linarith [hm.1])]; exact hm
      · rw [abs_of_neg hn] at hu1
        have hm := hy_maps (-u 1) hu1
        have hneg : h_y (u 1) = -h_y (-u 1) := by rw [hy_odd, neg_neg]
        rw [hneg, abs_neg, abs_of_pos (by linarith [hm.1])]; exact hm
    have hv_box := swFinalA0C4_V_box hc0 hc16 (y := |h_y (u 1)|)
      (by rcases le_or_gt 0 (h_y (u 1)) with hp | hn
          · rwa [abs_of_nonneg hp]
          · rw [abs_of_neg hn, swFinalA0C4Z2_neg]; exact hz_band)
      (by rcases le_or_gt 0 (h_y (u 1)) with hp | hn
          · rw [abs_of_nonneg hp]
            have hpos_w : 0 < swFinalA0C4W3 (h_y (u 1)) := div_pos (by linarith [hhy_abs_band.1, abs_of_nonneg hp])
              (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos _))
            rwa [abs_of_pos hpos_w] at hw_lo
          · rw [abs_of_neg hn, swFinalA0C4W3_neg]
            have hneg_w : swFinalA0C4W3 (h_y (u 1)) < 0 := div_neg_of_neg_of_pos hn
              (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos _))
            rwa [abs_of_neg hneg_w] at hw_lo)
      (by rcases le_or_gt 0 (h_y (u 1)) with hp | hn
          · rw [abs_of_nonneg hp]
            have hpos_w : 0 < swFinalA0C4W3 (h_y (u 1)) := div_pos (by linarith [hhy_abs_band.1, abs_of_nonneg hp])
              (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos _))
            rwa [abs_of_pos hpos_w] at hw_hi
          · rw [abs_of_neg hn, swFinalA0C4W3_neg, swFinalA0C4Z2_neg]
            have hneg_w : swFinalA0C4W3 (h_y (u 1)) < 0 := div_neg_of_neg_of_pos hn
              (lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos _))
            rwa [abs_of_neg hneg_w] at hw_hi)
    have hv0_a : |(swFinalA0C4V c_tot (h_y (u 1))) 0| < 5 / 4 := by
      rcases le_or_gt 0 (h_y (u 1)) with hp | hn
      · rw [abs_of_nonneg hp] at hv_box; exact hv_box.2.1
      · rw [abs_of_neg hn] at hv_box
        have h1 := swFinalA0C4V_neg c_tot (-h_y (u 1)); rw [neg_neg] at h1
        rw [h1]; exact hv_box.2.1
    have hv1_a : |(swFinalA0C4V c_tot (h_y (u 1))) 1| < 5 / 4 := by
      rcases le_or_gt 0 (h_y (u 1)) with hp | hn
      · rw [abs_of_nonneg hp] at hv_box; exact hv_box.2.2
      · rw [abs_of_neg hn] at hv_box
        have h1 := swFinalA0C4V_neg c_tot (-h_y (u 1)); rw [neg_neg] at h1
        rw [h1]; simpa using hv_box.2.2
    obtain ⟨s, hs_le, hθs, hv_root⟩ := swFinalA0C4_scaledEmbed_parTorus_hit_imp_s_and_stripG hLift
      hCorner_pw l sgn hα0 hα hρ0 hρ
      ⟨rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      ⟨C.φ₀_vec, mem_sphere_zero_iff_norm.mpr C.hφ0_norm⟩ hv0_a hv1_a hmem
    have hhy_eq_us : |h_y (u 1)| = C.u_star := by
      refine C.hus_uniq |h_y (u 1)| ⟨hhy_abs_band, ?_, ?_⟩
      · rcases le_or_gt 0 (h_y (u 1)) with hp | hn
        · rwa [abs_of_nonneg hp]
        · rw [abs_of_neg hn, swFinalA0C4Z2_neg]; exact hz_band
      · rcases le_or_gt 0 (h_y (u 1)) with hp | hn
        · rwa [abs_of_nonneg hp]
        · rw [abs_of_neg hn]
          have h1 := swFinalA0C4V_neg c_tot (-h_y (u 1)); rw [neg_neg] at h1
          rw [h1] at hv_root
          have hGe : s31cParTorusStripG (-(swFinalA0C4V c_tot (-h_y (u 1)) 1)) = s31cParTorusStripG (swFinalA0C4V c_tot (-h_y (u 1)) 1) := by
            unfold s31cParTorusStripG stripDeriv; simp
          simpa [hGe] using hv_root
    have hu1_eq_128 : |u 1| = 1 / 128 := by
      apply hy_uniq |u 1| hu1
      rcases le_or_gt 0 (u 1) with hp | hn
      · rw [abs_of_nonneg hp]
        have hm := hy_maps (u 1) (by rwa [abs_of_nonneg hp] at hu1)
        rwa [abs_of_pos (by linarith [hm.1])] at hhy_eq_us
      · rw [abs_of_neg hn]
        have hm := hy_maps (-u 1) (by rwa [abs_of_neg hn] at hu1)
        have hneg : h_y (u 1) = -h_y (-u 1) := by rw [hy_odd, neg_neg]
        rw [hneg, abs_neg, abs_of_pos (by linarith [hm.1])] at hhy_eq_us; exact hhy_eq_us
    have hw1_out : C.Δ_hit < |w₁ - C.s_mid| := by
      by_contra hle; push Not at hle
      have hmem_ball : (0 < u 1 → q_p + k_exp • u ∈ ball (C.D_two.w (0 : Fin 2)) (C.D_two.r_bad (0 : Fin 2))) ∧
          (u 1 < 0 → q_p + k_exp • u ∈ ball (C.D_two.w (1 : Fin 2)) (C.D_two.r_bad (1 : Fin 2))) := by
        refine ⟨fun hp => ?_, fun hn => ?_⟩
        · rw [abs_of_pos hp] at hu1_eq_128
          rw [mem_ball, dist_eq_norm,
            show q_p + k_exp • u - C.D_two.w (0 : Fin 2) = k_exp • (u - C.w_u 0) by dsimp [SwFinalA0C4PatchCtx.D_two, SwFinalA0C4PatchCtx.w_pt]; rw [smul_sub]; abel,
            norm_smul, Real.norm_of_nonneg hk0.le]
          have hnu : ‖u - C.w_u 0‖ = |u 0 - 9 * swFinalA0C4RhoS * C.s_mid| := by
            have hsq : ‖u - C.w_u 0‖ ^ 2 = |u 0 - 9 * swFinalA0C4RhoS * C.s_mid| ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [SwFinalA0C4PatchCtx.w_u, hu1_eq_128, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (u - C.w_u 0), abs_nonneg (u 0 - 9 * swFinalA0C4RhoS * C.s_mid)]
          rw [hnu]; dsimp [SwFinalA0C4PatchCtx.D_two, SwFinalA0C4PatchCtx.r_bad_u]
          have h0 : |u 0 - 9 * swFinalA0C4RhoS * C.s_mid| ≤ 9 * swFinalA0C4RhoS * C.Δ_hit := by
            have : u 0 - 9 * swFinalA0C4RhoS * C.s_mid = (9 * swFinalA0C4RhoS) * (w₁ - C.s_mid) := by
              dsimp [w₁]; unfold swFinalA0C4RhoS; field_simp
            rw [this, abs_mul, abs_of_pos C.hρs0]; exact mul_le_mul_of_nonneg_left hle C.hρs0.le
          exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h0 (mul_lt_mul_of_pos_left (by linarith [C.hΔho]) C.hρs0)) hk0
        · rw [abs_of_neg hn] at hu1_eq_128
          rw [mem_ball, dist_eq_norm,
            show q_p + k_exp • u - C.D_two.w (1 : Fin 2) = k_exp • (u - C.w_u 1) by dsimp [SwFinalA0C4PatchCtx.D_two, SwFinalA0C4PatchCtx.w_pt]; rw [smul_sub]; abel,
            norm_smul, Real.norm_of_nonneg hk0.le]
          have hnu : ‖u - C.w_u 1‖ = |u 0 - 9 * swFinalA0C4RhoS * C.s_mid| := by
            have hsq : ‖u - C.w_u 1‖ ^ 2 = |u 0 - 9 * swFinalA0C4RhoS * C.s_mid| ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [SwFinalA0C4PatchCtx.w_u, show u 1 = -(1 / 128) by linarith, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (u - C.w_u 1), abs_nonneg (u 0 - 9 * swFinalA0C4RhoS * C.s_mid)]
          rw [hnu]; dsimp [SwFinalA0C4PatchCtx.D_two, SwFinalA0C4PatchCtx.r_bad_u]
          have h0 : |u 0 - 9 * swFinalA0C4RhoS * C.s_mid| ≤ 9 * swFinalA0C4RhoS * C.Δ_hit := by
            have : u 0 - 9 * swFinalA0C4RhoS * C.s_mid = (9 * swFinalA0C4RhoS) * (w₁ - C.s_mid) := by
              dsimp [w₁]; unfold swFinalA0C4RhoS; field_simp
            rw [this, abs_mul, abs_of_pos C.hρs0]; exact mul_le_mul_of_nonneg_left hle C.hρs0.le
          exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h0 (mul_lt_mul_of_pos_left (by linarith [C.hΔho]) C.hρs0)) hk0
      rcases lt_or_gt_of_ne (abs_pos.mp (by linarith [hu1_eq_128] : 0 < |u 1|)) with hn | hp
      · exact hout (1 : Fin 2) (hmem_ball.2 hn)
      · exact hout (0 : Fin 2) (hmem_ball.1 hp)
    rcases C.hOut_bd w₁ hw1_38 hw1_out with hnot_bad | hs_gt
    · obtain ⟨hu0_b, hu1_b⟩ := s31c_narrowPinch_hit_imp_badTheta hρ0 (by linarith : ρ ≤ 1) hs_le hθs
      exact hnot_bad ⟨hu0_b.le, hu1_b.le⟩
    · exact absurd (hs_gt s hθs) (not_lt.mpr hs_le)

/-- **Single B-Partner Crossing Concrete 2-Patch Theorem (`swFinalA0C4_singleBPartner_twoPatches_and_spec`)**. -/
theorem swFinalA0C4_singleBPartner_twoPatches_and_spec
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ c_tot t_p : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (q_p : Euc 2) {k_exp : ℝ} (hk0 : 0 < k_exp) :
    ∃ (u_star R_bad_u ε_y : ℝ) (D_two : SwFinalA0CWallPatchData Qv.Q.S.κ),
      D_two.m = 2 ∧
      u_star ∈ Ioo (1 / 256 : ℝ) (3 / 256) ∧
      0 < R_bad_u ∧ R_bad_u < 1 / 1024 ∧
      0 < ε_y ∧ ε_y ≤ 1 / 2 ∧
      ε_y * R_bad_u < min (u_star - 1 / 256) (3 / 256 - u_star) / 2 ∧
      (∀ i, 0 < D_two.r_bad i ∧ D_two.r_bad i < D_two.R_mid i ∧
        D_two.R_mid i < D_two.R_out i ∧ D_two.R_out i < D_two.R_bad i) ∧
      (∀ i, ‖D_two.w i - q_p‖ + D_two.R_bad i < k_exp * (1 / 64)) ∧
      (Pairwise fun i₁ i₂ : Fin D_two.m => D_two.R_bad i₁ + D_two.R_bad i₂ < ‖D_two.w i₁ - D_two.w i₂‖) ∧
      (∀ i (c_pm : Euc 2), c_pm 1 = 0 →
        D_two.R_bad i + k_exp * ((1 + 1 / 512) * (17 / 16) * swFinalA0C4RhoS) <
          ‖D_two.w i - (q_p + k_exp • c_pm)‖) ∧
      (∀ i, |D_two.θ_of i| ≤ 3 / 4 ∧ D_two.e_of i ≠ 0 ∧ |D_two.e_of i| ≤ 1 / 4 ∧
        0 < D_two.ε_n i ∧ 0 < D_two.r_n i) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun u' : Euc 2 => (WithLp.toLp 2 ![D_two.ru_of i u', D_two.ww_of i u'] : Euc 2))
        (Metric.ball (D_two.w i) (D_two.R_out i))) ∧
      (∀ i, ∀ u' ∈ Metric.ball (D_two.w i) (D_two.R_out i),
        Function.Bijective (fderiv ℝ (fun u' : Euc 2 => (WithLp.toLp 2 ![D_two.ru_of i u', D_two.ww_of i u'] : Euc 2)) u')) ∧
      (∀ i, Set.InjOn (fun u' : Euc 2 => (WithLp.toLp 2 ![D_two.ru_of i u', D_two.ww_of i u'] : Euc 2))
        (Metric.ball (D_two.w i) (D_two.R_out i))) ∧
      (∀ i, ContDiffOn ℝ ∞ (D_two.g₀_of i) (Metric.ball (D_two.w i) (D_two.R_out i))) ∧
      (∀ i, ContDiffOn ℝ ∞ (D_two.g₁_of i) (Metric.ball (D_two.w i) (D_two.R_out i))) ∧
      (∀ i, ∀ u' ∈ Metric.ball (D_two.w i) (D_two.R_out i),
        0 < D_two.ru_of i u' ∧ D_two.ru_of i u' < 3 / 2 ∧ |D_two.ww_of i u'| < 2 ∧
        |D_two.g₀_of i u'| + D_two.ε_n i * D_two.r_n i < 3 / 2 ∧
        |D_two.g₁_of i u'| + D_two.ε_n i * D_two.r_n i < 3 / 2) ∧
      (∀ i, ∀ u' ∈ Metric.closedBall (D_two.w i) (D_two.r_bad i),
        ‖(WithLp.toLp 2 ![D_two.g₀_of i u', D_two.g₁_of i u'] : Euc 2)‖ + D_two.ε_n i ≤ 1) ∧
      (∀ i : Fin D_two.m, Convex ℝ
        {u' : Euc 2 | u' ∈ closedBall (D_two.w i) (D_two.r_bad i) ∧ D_two.ru_of i u' = 1 ∧
          D_two.ww_of i u' ^ 2 + Real.sin (D_two.θ_of i) ^ 2 ≤ 1}) ∧
      (∀ (h_y : ℝ → ℝ),
        (∀ y, h_y (-y) = -h_y y) →
        (∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y ∈ Ioo (1 / 256 : ℝ) (3 / 256)) →
        (∀ y ∈ Icc (1 / 128 - R_bad_u) (1 / 128 + R_bad_u), h_y y = u_star + ε_y * (y - 1 / 128)) →
        (∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y = u_star → y = 1 / 128) →
        (∀ i (u' : Euc 2), ‖u' - D_two.w i‖ < D_two.R_out i →
          let u : Euc 2 := k_exp⁻¹ • (u' - q_p)
          swFinalA0C4Z2 (h_y (u 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
          |h_y (u 1)| ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 (h_y (u 1))) ∧
          swFinalA0CShiftedRealWallChart Qv (D_two.l_of i) (D_two.θ_of i) (D_two.θ₀_of i) (D_two.e_of i) (D_two.ε_n i)
            (D_two.ru_of i) (D_two.ww_of i) (D_two.g₀_of i) (D_two.g₁_of i) (euc2ProdToEuc4 (u', 0)) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
              (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
              (rotAngle2D t_p torusBaseE0) (swFinalA0C4V c_tot (h_y (u 1)))))) ∧
        (∀ (u : Euc 2), |u 0| < 9 * swFinalA0C4RhoS * (3 / 8) →
          |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) →
          swFinalA0C4Z2 (h_y (u 1)) ∈ Ioo (147 / 128 : ℝ) (148 / 128) →
          1 / 2 < |swFinalA0C4W3 (h_y (u 1))| →
          |swFinalA0C4W3 (h_y (u 1))| ≤ swFinalA0C4Z2 (h_y (u 1)) →
          (∀ i : Fin D_two.m, q_p + k_exp • u ∉ ball (D_two.w i) (D_two.r_bad i)) →
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng (u 0 / (9 * swFinalA0C4RhoS))) torusAntiE0)
            (rotAngle2D t_p torusBaseE0) (swFinalA0C4V c_tot (h_y (u 1))))) ∉ v6StepDKbB Qv)) := by
  obtain ⟨C⟩ := swFinalA0C4B1_exists_ctx l sgn (t_p := t_p) hα0 hα hρ0 hρ hc0 hc16 q_p k_exp
  have hG := C.hGeom_and_box hα0 hα hρ0 hρ hc0 hc16 hk0
  exact ⟨C.u_star, C.R_bad_u, C.ε_y, C.D_two, rfl, C.hus_band,
    by linarith [C.hR_ord.1, C.hR_ord.2.1, C.hR_ord.2.2.1, C.hR_ord.2.2.2], C.hRbad_lt, C.hεy0, C.hεy_le, C.hεy_band,
    hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1,
    C.hΦ2_bij hα0 hα hρ0 hρ hc0 hc16 hk0, C.hΦ2_inj hα0 hα hρ0 hρ hc0 hc16 hk0,
    fun _ => contDiffOn_const, C.hg1_cd_i hk0, hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2,
    C.hBad_conv hα0 hα hρ0 hρ hc0 hc16 hk0,
    fun h_y ho hm ha hu => swFinalA0C4_core_and_clear hLift hCorner_pw hα0 hα hρ0 hρ hc0 hc16 hk0 C h_y ho hm ha hu⟩

/-- Helper: combine a finite `ι_b`-indexed family of `SwFinalA0CWallPatchData` into a single `SwFinalA0CWallPatchData`
via `e : (Σ b : ι_b, Fin (D b).m) ≃ Fin m_tot`. -/
def swFinalA0C4_sigma_patchData {κ ι_b : Type} (D : ι_b → SwFinalA0CWallPatchData κ)
    {m_tot : ℕ} (e : (Σ b : ι_b, Fin (D b).m) ≃ Fin m_tot) : SwFinalA0CWallPatchData κ where
  m := m_tot
  w := fun i => (D (e.symm i).1).w (e.symm i).2
  r_bad := fun i => (D (e.symm i).1).r_bad (e.symm i).2
  R_mid := fun i => (D (e.symm i).1).R_mid (e.symm i).2
  R_out := fun i => (D (e.symm i).1).R_out (e.symm i).2
  R_bad := fun i => (D (e.symm i).1).R_bad (e.symm i).2
  l_of := fun i => (D (e.symm i).1).l_of (e.symm i).2
  θ_of := fun i => (D (e.symm i).1).θ_of (e.symm i).2
  θ₀_of := fun i => (D (e.symm i).1).θ₀_of (e.symm i).2
  e_of := fun i => (D (e.symm i).1).e_of (e.symm i).2
  ε_n := fun i => (D (e.symm i).1).ε_n (e.symm i).2
  r_n := fun i => (D (e.symm i).1).r_n (e.symm i).2
  ru_of := fun i => (D (e.symm i).1).ru_of (e.symm i).2
  ww_of := fun i => (D (e.symm i).1).ww_of (e.symm i).2
  g₀_of := fun i => (D (e.symm i).1).g₀_of (e.symm i).2
  g₁_of := fun i => (D (e.symm i).1).g₁_of (e.symm i).2

omit [SecondCountableTopology M] in
/-- Helper: deduce `∀ y ∈ Ioo (1/256) (3/256), h_y y = u_star → y = 1/128` directly from `GroupA0B4` `Φ_push` injectivity! -/
lemma swFinalA0C4_hy_uniq_of_push {c₁ u_star R_bad_u ε_y : ℝ}
    (hc1 : |c₁| ≤ 3 / 8)
    (hus : u_star ∈ Ioo (1 / 256 : ℝ) (3 / 256))
    (hus_z : swFinalA0C4Z2 u_star ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hus_fade : u_star ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 u_star))
    (hRb0 : 0 < R_bad_u)
    {Φ_sub : Euc4 → M} (hΦ_inj : Set.InjOn Φ_sub swFinalGroupA4Usub)
    {Φ_push : SmoothDiffeo4D M} {h_y : ℝ → ℝ}
    (hhy_aff : ∀ y ∈ Icc (1 / 128 - R_bad_u) (1 / 128 + R_bad_u), h_y y = u_star + ε_y * (y - 1 / 128))
    (hpush_eval : ∀ (s₁ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → |u 0| ≤ 9 * swFinalA0C4RhoS * (5 / 8) →
      |u 1| ∈ Ioo (1 / 256 : ℝ) (3 / 256) →
      swFinalA0C4Z2 (h_y (u 1)) ∈ Icc (147 / 128 : ℝ) (149 / 128) →
      |h_y (u 1)| ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 (h_y (u 1))) →
      Φ_push (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1])) =
        Φ_sub (WithLp.toLp 2 ![s₁, u 0 / (9 * swFinalA0C4RhoS), swFinalA0C4Z2 (h_y (u 1)),
          h_y (u 1) / swFinalA0C4DFade (swFinalA0C4Z2 (h_y (u 1)))])) :
    ∀ y ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y y = u_star → y = 1 / 128 := by
  intro y hy hy_eq
  have h128 : h_y (1 / 128) = u_star := by
    have := hhy_aff (1 / 128) ⟨by linarith, by linarith⟩; linarith
  have hρs0 : (0 : ℝ) < 9 * swFinalA0C4RhoS * (5 / 8) := by unfold swFinalA0C4RhoS; norm_num
  have hInU : ∀ t ∈ Ioo (1 / 256 : ℝ) (3 / 256), WithLp.toLp 2 ![(0 : ℝ), c₁, 5 / 4, t] ∈ swFinalGroupA4Usub := fun t ht => by
    refine ⟨by simp, by simp; linarith [(abs_le.mp hc1).1, (abs_le.mp hc1).2], ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), c₁, 5 / 4, t])
    simp at hsq; nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), c₁, 5 / 4, t])), ht.1, ht.2]
  have hev : ∀ t ∈ Ioo (1 / 256 : ℝ) (3 / 256), h_y t = u_star →
      Φ_push (Φ_sub (WithLp.toLp 2 ![(0 : ℝ), c₁, 5 / 4, t])) =
        Φ_sub (WithLp.toLp 2 ![(0 : ℝ), 0, swFinalA0C4Z2 u_star, u_star / swFinalA0C4DFade (swFinalA0C4Z2 u_star)]) := fun t ht hte => by
    have h := hpush_eval 0 (WithLp.toLp 2 ![0, t]) (by norm_num) (by simp; linarith)
      (by simp [abs_of_pos (by linarith [ht.1] : 0 < t)]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by simp [hte]; exact ⟨hus_z.1.le, by linarith [hus_z.2]⟩)
      (by simp [hte, abs_of_pos (by linarith [hus.1] : 0 < u_star)]; exact hus_fade)
    simpa [hte] using h
  have hEq := (hev y hy hy_eq).trans (hev (1 / 128) ⟨by norm_num, by norm_num⟩ h128).symm
  have hEq2 := hΦ_inj (hInU y hy) (hInU (1 / 128) ⟨by norm_num, by norm_num⟩) (Φ_push.toHomeomorph.injective hEq)
  have h3 := congrArg (fun z : Euc4 => z 3) hEq2
  simpa using h3

end BPartnerNeckWallPatch

#print axioms Poincare4DModern.Core.swFinalA0C4_singleBPartner_twoPatches_and_spec
#print axioms Poincare4DModern.Core.swFinalA0C4_hy_uniq_of_push

end Poincare4DModern.Core
