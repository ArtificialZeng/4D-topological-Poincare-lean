/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4B1_TwoPatchSetup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0C4B2: Patch Bijective Jacobian, Global Injectivity & Horizontal-Segment Convexity -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerPatchBijConv

namespace SwFinalA0C4PatchCtx

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · omega

variable {κ : Type} {l : κ} {sgn : Bool} {α ρ c_tot t_p : ℝ} {q_p : Euc 2} {k_exp : ℝ}
  (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp)

lemma hGeom_and_box (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (hk0 : 0 < k_exp) :
    (∀ i, 0 < C.D_two.r_bad i ∧ C.D_two.r_bad i < C.D_two.R_mid i ∧
      C.D_two.R_mid i < C.D_two.R_out i ∧ C.D_two.R_out i < C.D_two.R_bad i) ∧
    (∀ i, ‖C.D_two.w i - q_p‖ + C.D_two.R_bad i < k_exp * (1 / 64)) ∧
    (Pairwise fun i₁ i₂ : Fin C.D_two.m => C.D_two.R_bad i₁ + C.D_two.R_bad i₂ < ‖C.D_two.w i₁ - C.D_two.w i₂‖) ∧
    (∀ i (c_pm : Euc 2), c_pm 1 = 0 →
      C.D_two.R_bad i + k_exp * ((1 + 1 / 512) * (17 / 16) * swFinalA0C4RhoS) <
        ‖C.D_two.w i - (q_p + k_exp • c_pm)‖) ∧
    (∀ i, |C.D_two.θ_of i| ≤ 3 / 4 ∧ C.D_two.e_of i ≠ 0 ∧ |C.D_two.e_of i| ≤ 1 / 4 ∧
      0 < C.D_two.ε_n i ∧ 0 < C.D_two.r_n i) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun u' : Euc 2 => (WithLp.toLp 2 ![C.D_two.ru_of i u', C.D_two.ww_of i u'] : Euc 2))
      (Metric.ball (C.D_two.w i) (C.D_two.R_out i))) ∧
    (∀ i, ∀ u' ∈ Metric.ball (C.D_two.w i) (C.D_two.R_out i),
      0 < C.D_two.ru_of i u' ∧ C.D_two.ru_of i u' < 3 / 2 ∧ |C.D_two.ww_of i u'| < 2 ∧
      |C.D_two.g₀_of i u'| + C.D_two.ε_n i * C.D_two.r_n i < 3 / 2 ∧
      |C.D_two.g₁_of i u'| + C.D_two.ε_n i * C.D_two.r_n i < 3 / 2) ∧
    (∀ i, ∀ u' ∈ Metric.closedBall (C.D_two.w i) (C.D_two.r_bad i),
      ‖(WithLp.toLp 2 ![C.D_two.g₀_of i u', C.D_two.g₁_of i u'] : Euc 2)‖ + C.D_two.ε_n i ≤ 1) := by
  have hR := C.hR_ord
  have hRb_lt := C.hRbad_lt
  refine ⟨fun _ => ⟨mul_pos hk0 hR.1, mul_lt_mul_of_pos_left hR.2.1 hk0,
      mul_lt_mul_of_pos_left hR.2.2.1 hk0, mul_lt_mul_of_pos_left hR.2.2.2 hk0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (i : Fin 2)
    have hdiff : C.D_two.w i - q_p = k_exp • C.w_u i := by dsimp [D_two, w_pt]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hk0.le]
    have hwn : ‖C.w_u i‖ < 1 / 64 - C.R_bad_u := by
      have hsmid : |C.s_mid| < 3 / 8 := abs_lt.mpr ⟨by linarith [C.hlo_38, C.hΔh0, C.hΔho], by linarith [C.hhi_38, C.hΔh0, C.hΔho]⟩
      have hx : |9 * swFinalA0C4RhoS * C.s_mid| < 1 / 1024 := by
        rw [abs_mul, abs_of_pos C.hρs0]; unfold swFinalA0C4RhoS; nlinarith
      have hsq : ‖C.w_u i‖ ^ 2 = (9 * swFinalA0C4RhoS * C.s_mid) ^ 2 + (1 / 128 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rcases fin2_cases i with rfl | rfl <;> (simp only [w_u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; try ring)
      have hx2 : (9 * swFinalA0C4RhoS * C.s_mid) ^ 2 < (1 / 1024 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (9 * swFinalA0C4RhoS * C.s_mid)]
      nlinarith [norm_nonneg (C.w_u i), hRb_lt]
    dsimp [D_two]; nlinarith
  · intro (i₁ : Fin 2) (i₂ : Fin 2) hne
    have hdiff : ‖C.D_two.w i₁ - C.D_two.w i₂‖ = k_exp * (1 / 64) := by
      have h1 : C.D_two.w i₁ - C.D_two.w i₂ = k_exp • (C.w_u i₁ - C.w_u i₂) := by dsimp [D_two, w_pt]; rw [smul_sub]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg hk0.le]
      have h2 : ‖C.w_u i₁ - C.w_u i₂‖ = 1 / 64 := by
        have hsq : ‖C.w_u i₁ - C.w_u i₂‖ ^ 2 = (1 / 64 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
          · exact (hne rfl).elim
          · simp [w_u, Real.norm_eq_abs, sq_abs]; norm_num
          · simp [w_u, Real.norm_eq_abs, sq_abs]; norm_num
          · exact (hne rfl).elim
        nlinarith [norm_nonneg (C.w_u i₁ - C.w_u i₂)]
      rw [h2]
    rw [hdiff]; dsimp [D_two]; nlinarith [hRb_lt]
  · intro (i : Fin 2) c_pm hc1
    have hge : k_exp * (1 / 128) ≤ ‖C.D_two.w i - (q_p + k_exp • c_pm)‖ := by
      have h1 := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (C.D_two.w i - (q_p + k_exp • c_pm)) 1
      have h2 : |((C.D_two.w i - (q_p + k_exp • c_pm)) 1)| = k_exp * (1 / 128) := by
        rcases fin2_cases i with rfl | rfl
        · have hsub : (C.D_two.w (0 : Fin 2) - (q_p + k_exp • c_pm)) 1 = k_exp * (1 / 128 : ℝ) := by
            simp [D_two, w_pt, w_u, hc1]
          rw [hsub, abs_mul, abs_of_pos hk0]; norm_num
        · have hsub : (C.D_two.w (1 : Fin 2) - (q_p + k_exp • c_pm)) 1 = k_exp * (-(1 / 128 : ℝ)) := by
            simp [D_two, w_pt, w_u, hc1]
          rw [hsub, abs_mul, abs_of_pos hk0]; norm_num
      linarith
    dsimp [D_two] at hge ⊢; unfold swFinalA0C4RhoS at *; nlinarith [hRb_lt, hge, hk0]
  · intro i
    have hθ := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i (C.w_pt i)
      (by simp; exact (mul_pos hk0 (by linarith [hR.1, hR.2.1, hR.2.2.1])).le)).1
    dsimp [D_two] at hθ ⊢
    exact ⟨hθ, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro i
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k; exact C.hru_cd_i hk0 i; exact C.hww_cd_i hk0 i)
  · intro i u' hu'
    have h := C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i u'
      (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu' : ‖u' - C.w_pt i‖ < k_exp * C.R_out_u).le
    refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, by dsimp [D_two]; norm_num, ?_⟩
    change |C.D_two.g₁_of i u'| + (1 / 4 : ℝ) * 1 < 3 / 2; linarith [h.2.2.2.2.1]
  · intro i u' hu'
    have hle : ‖u' - C.w_pt i‖ ≤ k_exp * C.R_out_u :=
      (by simpa [D_two, Metric.mem_closedBall, dist_eq_norm] using hu' : ‖u' - C.w_pt i‖ ≤ k_exp * C.r_bad_u).trans
        (by nlinarith [hR.2.1, hR.2.2.1, hk0])
    have hg1 := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i u' hle).2.2.2.2.1
    have hn : ‖(WithLp.toLp 2 ![C.D_two.g₀_of i u', C.D_two.g₁_of i u'] : Euc 2)‖ = |C.D_two.g₁_of i u'| := by
      have hsq : ‖(WithLp.toLp 2 ![C.D_two.g₀_of i u', C.D_two.g₁_of i u'] : Euc 2)‖ ^ 2 = |C.D_two.g₁_of i u'| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [D_two, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![C.D_two.g₀_of i u', C.D_two.g₁_of i u'] : Euc 2), abs_nonneg (C.D_two.g₁_of i u')]
    rw [hn]; change |C.D_two.g₁_of i u'| + 1 / 4 ≤ 1; linarith [hg1]

lemma hΦ2_bij (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (hk0 : 0 < k_exp) :
    ∀ i, ∀ u' ∈ Metric.ball (C.D_two.w i) (C.D_two.R_out i),
      Function.Bijective (fderiv ℝ (fun x : Euc 2 => (WithLp.toLp 2 ![C.D_two.ru_of i x, C.D_two.ww_of i x] : Euc 2)) u') := by
  intro (i : Fin 2) u' hu'
  have hu'_le : ‖u' - C.w_pt i‖ ≤ k_exp * C.R_out_u :=
    (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu' : ‖u' - C.w_pt i‖ < k_exp * C.R_out_u).le
  obtain ⟨_, _, _, hy_Ioo⟩ := C.hBall_coords hk0 i u' hu'_le
  have hdru_neg := (C.hProp_i i (C.y_lin i u') ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩).2.2.2.2.2.2
  have hru_at : DifferentiableAt ℝ (C.D_two.ru_of i) u' :=
    ((C.hru_cd_i hk0 i).contDiffAt (Metric.isOpen_ball.mem_nhds hu')).differentiableAt (by simp)
  have hww_at : DifferentiableAt ℝ (C.D_two.ww_of i) u' :=
    ((C.hww_cd_i hk0 i).contDiffAt (Metric.isOpen_ball.mem_nhds hu')).differentiableAt (by simp)
  let sg_y : ℝ := if i = 0 then 1 else -1
  have hylin_fderiv : HasFDerivAt (C.y_lin i) ((sg_y * C.ε_y * k_exp⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u' := by
    rcases fin2_cases i with rfl | rfl
    · have hfun : C.y_lin 0 = fun x : Euc 2 => C.u_star + C.ε_y * (k_exp⁻¹ * (x 1 - q_p 1) - 1 / 128) := by
        funext x; simp [y_lin]
      have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u')).sub_const (q_p 1)).const_mul k_exp⁻¹
      have h2 := ((h1.sub_const (1 / 128 : ℝ)).const_mul C.ε_y).const_add C.u_star
      rw [smul_smul, show C.ε_y * k_exp⁻¹ = sg_y * C.ε_y * k_exp⁻¹ by simp [sg_y]] at h2
      rw [hfun]; exact h2
    · have hfun : C.y_lin 1 = fun x : Euc 2 => C.u_star + C.ε_y * (-(k_exp⁻¹ * (x 1 - q_p 1)) - 1 / 128) := by
        funext x; simp [y_lin]
      have h1 := ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u')).sub_const (q_p 1)).const_mul k_exp⁻¹).neg
      have h2 := ((h1.sub_const (1 / 128 : ℝ)).const_mul C.ε_y).const_add C.u_star
      rw [smul_neg, smul_smul, ← neg_smul, show -(C.ε_y * k_exp⁻¹) = sg_y * C.ε_y * k_exp⁻¹ by simp [sg_y]] at h2
      rw [hfun]; exact h2
  have hru_1d_at : DifferentiableAt ℝ (fun y => swFinalA0C3ParWallRu α ρ (C.sgn_i i) (swFinalA0C4V c_tot y)) (C.y_lin i u') := by
    have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
    have h2 : C.δ_u ≤ C.δ_n := min_le_right _ _
    rcases fin2_cases i with rfl | rfl
    · exact ((C.hru_cd_p.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩)).differentiableAt (by simp))
    · exact ((C.hru_cd_n.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩)).differentiableAt (by simp))
  have hru_fd : HasFDerivAt (C.D_two.ru_of i)
      ((deriv (fun y => swFinalA0C3ParWallRu α ρ (C.sgn_i i) (swFinalA0C4V c_tot y)) (C.y_lin i u') * (sg_y * C.ε_y * k_exp⁻¹)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u' := by
    have h1 := hru_1d_at.hasDerivAt.comp_hasFDerivAt u' hylin_fderiv
    rw [smul_smul] at h1; exact h1
  have hw1_fd : HasFDerivAt C.w1_lin ((k_exp⁻¹ / (9 * swFinalA0C4RhoS)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u' := by
    have hfun : C.w1_lin = fun x : Euc 2 => (9 * swFinalA0C4RhoS)⁻¹ * (k_exp⁻¹ * (x 0 - q_p 0)) := by
      funext x; unfold w1_lin; rw [div_eq_inv_mul]
    have h1 := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u')).sub_const (q_p 0)).const_mul k_exp⁻¹).const_mul (9 * swFinalA0C4RhoS)⁻¹
    rw [smul_smul, show (9 * swFinalA0C4RhoS)⁻¹ * k_exp⁻¹ = k_exp⁻¹ / (9 * swFinalA0C4RhoS) by ring] at h1
    rw [hfun]; exact h1
  let M_fn : Euc 2 → ℝ := fun x => 8 * (Real.cos (Real.arcsin (-(8 * α))) /
    Real.cos (Real.arcsin (8 * swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i x))) 0 +
      normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i x))) 1)))))
  have hM_pos : 0 < M_fn u' := by
    have hθ := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i u' hu'_le).1
    dsimp [D_two] at hθ
    have hc1 : 0 < Real.cos (Real.arcsin (-(8 * α))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hθ).1, Real.pi_gt_three], by linarith [(abs_le.mp hθ).2, Real.pi_gt_three]⟩
    set tw_u := swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 0 +
      normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 1))
    have htw : |tw_u| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo (C.hProp_i i _ ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩).2.2.2.2.1
    have hc2 : 0 < Real.cos (Real.arcsin (8 * tw_u)) := by
      rw [Real.cos_arcsin]; apply Real.sqrt_pos.mpr
      have : |8 * tw_u| < 1 / 6 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      rw [← sq_abs]; nlinarith [abs_nonneg (8 * tw_u)]
    dsimp [M_fn]; positivity
  have hM_at : DifferentiableAt ℝ M_fn u' := by
    have hcd_M : ContDiffOn ℝ ∞ M_fn (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) :=
      contDiffOn_const.mul (contDiffOn_const.div (C.hcos_tw8_cd hk0 i) fun x hx => by
        have hyx := (C.hBall_coords hk0 i x (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hx : ‖x - C.w_pt i‖ < k_exp * C.R_out_u).le).2.2.2
        set tw_x := swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i x))) 0 +
          normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i x))) 1))
        have htw : |tw_x| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo (C.hProp_i i _ ⟨hyx.1.le, hyx.2.le⟩).2.2.2.2.1
        rw [Real.cos_arcsin]
        have : |8 * tw_x| < 1 / 6 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
        have hsq : (8 * tw_x) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (8 * tw_x)]
        exact (Real.sqrt_pos.mpr (by linarith)).ne')
    exact (hcd_M.contDiffAt (Metric.isOpen_ball.mem_nhds hu')).differentiableAt (by simp)
  have hM_e0 : fderiv ℝ M_fn u' (EuclideanSpace.single 0 1) = 0 := by
    have hconst : (fun t : ℝ => M_fn (u' + t • EuclideanSpace.single 0 1)) = fun _ => M_fn u' := by
      funext t; have hy_eq : C.y_lin i (u' + t • EuclideanSpace.single 0 1) = C.y_lin i u' := by
        fin_cases i <;> simp [y_lin, EuclideanSpace.single]
      dsimp [M_fn]; simp only [hy_eq]
    have hpath : HasDerivAt (fun t : ℝ => u' + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add u'
    have hM_at0 : HasFDerivAt M_fn (fderiv ℝ M_fn u') (u' + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simpa using hM_at.hasFDerivAt
    have hcomp := hM_at0.comp_hasDerivAt (0 : ℝ) hpath
    have hcomp' : HasDerivAt (fun _ : ℝ => M_fn u') (fderiv ℝ M_fn u' (EuclideanSpace.single 0 1)) 0 := by
      simpa [Function.comp_def, hconst] using hcomp
    exact hcomp'.unique (hasDerivAt_const (0 : ℝ) (M_fn u'))
  have hS_fd := ((swFinalA0C3SWall_contDiff ρ).differentiable (by simp) (C.w1_lin u')).hasDerivAt.comp_hasFDerivAt u' hw1_fd
  have hww_eq_mul : C.D_two.ww_of i = fun x => M_fn x * swFinalA0C3SWall ρ (C.w1_lin x) := by
    funext x; dsimp [D_two, M_fn, swFinalA0C3ParWallWw]; ring
  have hww_fd : HasFDerivAt (C.D_two.ww_of i)
      (M_fn u' • (deriv (swFinalA0C3SWall ρ) (C.w1_lin u') • ((k_exp⁻¹ / (9 * swFinalA0C4RhoS)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) +
        swFinalA0C3SWall ρ (C.w1_lin u') • fderiv ℝ M_fn u') u' := by
    rw [hww_eq_mul]; exact hM_at.hasFDerivAt.mul hS_fd
  have hww_e0 : fderiv ℝ (C.D_two.ww_of i) u' (EuclideanSpace.single 0 1) =
      M_fn u' * (deriv (swFinalA0C3SWall ρ) (C.w1_lin u') * (k_exp⁻¹ / (9 * swFinalA0C4RhoS))) := by
    rw [hww_fd.fderiv]; simp [hM_e0, EuclideanSpace.single]
  set a_jac : ℝ := deriv (fun y => swFinalA0C3ParWallRu α ρ (C.sgn_i i) (swFinalA0C4V c_tot y)) (C.y_lin i u') * (sg_y * C.ε_y * k_exp⁻¹)
  set b_jac : ℝ := fderiv ℝ (C.D_two.ww_of i) u' (EuclideanSpace.single 0 1)
  set c_jac : ℝ := fderiv ℝ (C.D_two.ww_of i) u' (EuclideanSpace.single 1 1)
  have ha_ne : a_jac ≠ 0 := mul_ne_zero hdru_neg.ne (mul_ne_zero (mul_ne_zero (by rcases fin2_cases i with rfl | rfl <;> simp [sg_y]) C.hεy0.ne') (inv_ne_zero hk0.ne'))
  have hb_ne : b_jac ≠ 0 := by
    rw [hww_e0]
    exact (mul_pos hM_pos (mul_pos (swFinalA0C3SWall_deriv_pos hρ0 (by linarith) _) (div_pos (inv_pos.mpr hk0) C.hρs0))).ne'
  have hF_fd : fderiv ℝ (fun x : Euc 2 => (WithLp.toLp 2 ![C.D_two.ru_of i x, C.D_two.ww_of i x] : Euc 2)) u' =
      ContinuousLinearMap.mk
        { toFun := fun h => WithLp.toLp 2 ![a_jac * h 1, b_jac * h 0 + c_jac * h 1]
          map_add' := fun x y => by ext k; fin_cases k <;> simp <;> ring
          map_smul' := fun t x => by ext k; fin_cases k <;> simp <;> ring }
        (LinearMap.continuous_of_finiteDimensional _) := by
    have hpi : HasFDerivAt (fun x : Euc 2 => ![C.D_two.ru_of i x, C.D_two.ww_of i x])
        (ContinuousLinearMap.pi ![fderiv ℝ (C.D_two.ru_of i) u', fderiv ℝ (C.D_two.ww_of i) u']) u' :=
      hasFDerivAt_pi.mpr fun k => by
        rcases fin2_cases k with rfl | rfl
        · exact hru_at.hasFDerivAt
        · exact hww_at.hasFDerivAt
    have hfd : HasFDerivAt (fun x : Euc 2 => (WithLp.toLp 2 ![C.D_two.ru_of i x, C.D_two.ww_of i x] : Euc 2))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![fderiv ℝ (C.D_two.ru_of i) u', fderiv ℝ (C.D_two.ww_of i) u'])) u' :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt).comp u' hpi
    rw [hfd.fderiv]; ext h k
    have hh : h = h 0 • EuclideanSpace.single 0 1 + h 1 • EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp [EuclideanSpace.single]
    fin_cases k
    · change fderiv ℝ (C.D_two.ru_of i) u' h = a_jac * h 1
      rw [hru_fd.fderiv]; simp [a_jac]
    · change fderiv ℝ (C.D_two.ww_of i) u' h = b_jac * h 0 + c_jac * h 1
      conv_lhs => rw [hh]
      rw [map_add, map_smul, map_smul]; simp [b_jac, c_jac]; ring
  rw [hF_fd]; exact swFinalA0C4_triang2D_bijective ha_ne hb_ne

lemma hΦ2_inj (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (hk0 : 0 < k_exp) :
    ∀ i, Set.InjOn (fun x : Euc 2 => (WithLp.toLp 2 ![C.D_two.ru_of i x, C.D_two.ww_of i x] : Euc 2))
      (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) := by
  intro (i : Fin 2) u₁ hu₁ u₂ hu₂ hEq
  have h0 := congrArg (fun v : Euc 2 => v 0) hEq
  have h1 := congrArg (fun v : Euc 2 => v 1) hEq
  change C.D_two.ru_of i u₁ = C.D_two.ru_of i u₂ at h0
  change C.D_two.ww_of i u₁ = C.D_two.ww_of i u₂ at h1
  have hy1 := (C.hBall_coords hk0 i u₁ (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu₁ : ‖u₁ - C.w_pt i‖ < k_exp * C.R_out_u).le).2.2.2
  have hy2 := (C.hBall_coords hk0 i u₂ (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu₂ : ‖u₂ - C.w_pt i‖ < k_exp * C.R_out_u).le).2.2.2
  have hy_eq : C.y_lin i u₁ = C.y_lin i u₂ := by
    have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
    have h2 : C.δ_u ≤ C.δ_n := min_le_right _ _
    fin_cases i
    · exact C.hru_anti_p.injOn ⟨by linarith [hy1.1], by linarith [hy1.2]⟩ ⟨by linarith [hy2.1], by linarith [hy2.2]⟩ h0
    · exact C.hru_anti_n.injOn ⟨by linarith [hy1.1], by linarith [hy1.2]⟩ ⟨by linarith [hy2.1], by linarith [hy2.2]⟩ h0
  have hu1_eq : u₁ 1 = u₂ 1 := by
    rcases fin2_cases i with rfl | rfl
    · simp only [y_lin, ↓reduceIte] at hy_eq
      have := mul_left_cancel₀ C.hεy0.ne' (by linarith : C.ε_y * (k_exp⁻¹ * (u₁ 1 - q_p 1) - 1 / 128) = C.ε_y * (k_exp⁻¹ * (u₂ 1 - q_p 1) - 1 / 128))
      have := mul_left_cancel₀ (inv_ne_zero hk0.ne') (by linarith : k_exp⁻¹ * (u₁ 1 - q_p 1) = k_exp⁻¹ * (u₂ 1 - q_p 1)); linarith
    · simp only [y_lin, one_ne_zero, ↓reduceIte] at hy_eq
      have := mul_left_cancel₀ C.hεy0.ne' (by linarith : C.ε_y * (-(k_exp⁻¹ * (u₁ 1 - q_p 1)) - 1 / 128) = C.ε_y * (-(k_exp⁻¹ * (u₂ 1 - q_p 1)) - 1 / 128))
      have := mul_left_cancel₀ (inv_ne_zero hk0.ne') (by linarith : k_exp⁻¹ * (u₁ 1 - q_p 1) = k_exp⁻¹ * (u₂ 1 - q_p 1)); linarith
  dsimp [D_two, swFinalA0C3ParWallWw] at h1; rw [hy_eq] at h1
  set tw_2 := swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u₂))) 0 +
    normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u₂))) 1))
  have hM_ne : Real.cos (Real.arcsin (-(8 * α))) / Real.cos (Real.arcsin (8 * tw_2)) ≠ 0 := by
    have hθ := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i u₂ (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu₂ : ‖u₂ - C.w_pt i‖ < k_exp * C.R_out_u).le).1
    dsimp [D_two] at hθ
    have hc1 : 0 < Real.cos (Real.arcsin (-(8 * α))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hθ).1, Real.pi_gt_three], by linarith [(abs_le.mp hθ).2, Real.pi_gt_three]⟩
    have htw : |tw_2| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo (C.hProp_i i _ ⟨hy2.1.le, hy2.2.le⟩).2.2.2.2.1
    have hc2 : 0 < Real.cos (Real.arcsin (8 * tw_2)) := by
      rw [Real.cos_arcsin]; apply Real.sqrt_pos.mpr
      have : |8 * tw_2| < 1 / 6 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      rw [← sq_abs]; nlinarith [abs_nonneg (8 * tw_2)]
    exact (div_pos hc1 hc2).ne'
  have hsw_eq : swFinalA0C3SWall ρ (C.w1_lin u₁) = swFinalA0C3SWall ρ (C.w1_lin u₂) := by
    have h2 := mul_right_cancel₀ hM_ne h1; linarith
  have hw1_eq : C.w1_lin u₁ = C.w1_lin u₂ := (swFinalA0C3SWall_strictMono hρ0 (by linarith)).injective hsw_eq
  have hu0_eq : u₁ 0 = u₂ 0 := by
    dsimp [w1_lin] at hw1_eq
    have := mul_left_cancel₀ (inv_ne_zero hk0.ne') ((div_left_inj' C.hρs0.ne').mp hw1_eq)
    linarith
  ext k; fin_cases k <;> assumption

lemma hBad_conv (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (hk0 : 0 < k_exp) :
    ∀ i : Fin C.D_two.m, Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (C.D_two.w i) (C.D_two.r_bad i) ∧ C.D_two.ru_of i u' = 1 ∧
        C.D_two.ww_of i u' ^ 2 + Real.sin (C.D_two.θ_of i) ^ 2 ≤ 1} := by
  intro (i : Fin 2) x hx y hy a b ha hb hab
  have hR := C.hR_ord
  have hle_x : ‖x - C.w_pt i‖ ≤ k_exp * C.R_out_u :=
    (by simpa [D_two, Metric.mem_closedBall, dist_eq_norm] using hx.1 : ‖x - C.w_pt i‖ ≤ k_exp * C.r_bad_u).trans
      (by nlinarith [hR.2.1, hR.2.2.1, hk0])
  have hle_y : ‖y - C.w_pt i‖ ≤ k_exp * C.R_out_u :=
    (by simpa [D_two, Metric.mem_closedBall, dist_eq_norm] using hy.1 : ‖y - C.w_pt i‖ ≤ k_exp * C.r_bad_u).trans
      (by nlinarith [hR.2.1, hR.2.2.1, hk0])
  have hy_w : C.y_lin i (C.w_pt i) = C.u_star := by
    fin_cases i <;> (dsimp only; simp [y_lin, w_pt, w_u, hk0.ne'])
  have hru_w : C.D_two.ru_of i (C.w_pt i) = 1 := by
    have h1 := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i (C.w_pt i)
      (by simp; exact (mul_pos hk0 (by linarith [hR.1, hR.2.1, hR.2.2.1])).le)).2.2.2.2.2.1
    rw [h1, hy_w]; exact C.hus_root
  have hyeq (z : Euc 2) (hz_le : ‖z - C.w_pt i‖ ≤ k_exp * C.R_out_u) (hru1 : C.D_two.ru_of i z = 1) : C.y_lin i z = C.u_star := by
    have hzI := (C.hBall_coords hk0 i z hz_le).2.2.2
    have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
    have h2 : C.δ_u ≤ C.δ_n := min_le_right _ _
    rw [← hru_w] at hru1
    rcases fin2_cases i with rfl | rfl
    · have heq' : swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot (C.y_lin 0 z)) =
          swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot C.u_star) := by
        change swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot (C.y_lin 0 z)) =
          swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot (C.y_lin 0 (C.w_pt 0))) at hru1
        rwa [hy_w] at hru1
      exact C.hru_anti_p.injOn ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
        ⟨by linarith [C.hδp0], by linarith [C.hδp0]⟩ heq'
    · have heq' : swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot (C.y_lin 1 z)) =
          swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot C.u_star) := by
        change swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot (C.y_lin 1 z)) =
          swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot (C.y_lin 1 (C.w_pt 1))) at hru1
        rwa [hy_w] at hru1
      exact C.hru_anti_n.injOn ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
        ⟨by linarith [C.hδn0], by linarith [C.hδn0]⟩ heq'
  have hyx : C.y_lin i x = C.u_star := hyeq x hle_x hx.2.1
  have hyy : C.y_lin i y = C.u_star := hyeq y hle_y hy.2.1
  have ha_eq : a = 1 - b := by linarith
  have hy_comb : C.y_lin i (a • x + b • y) = C.u_star := by
    have hy_aff : C.y_lin i (a • x + b • y) = a * C.y_lin i x + b * C.y_lin i y := by
      rcases fin2_cases i with rfl | rfl
      · simp only [y_lin, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [ha_eq]; ring
      · simp only [y_lin, one_ne_zero, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [ha_eq]; ring
    rw [hy_aff, hyx, hyy]; linear_combination C.u_star * hab
  have hball_c : a • x + b • y ∈ closedBall (C.D_two.w i) (C.D_two.r_bad i) :=
    (convex_closedBall _ _) hx.1 hy.1 ha hb hab
  have hru_c : C.D_two.ru_of i (a • x + b • y) = 1 := by
    change swFinalA0C3ParWallRu α ρ (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i (a • x + b • y))) = 1
    rw [hy_comb, ← hy_w]; exact hru_w
  have hww_c : C.D_two.ww_of i (a • x + b • y) ^ 2 + Real.sin (C.D_two.θ_of i) ^ 2 ≤ 1 := by
    set tw_s := swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot C.u_star)) 0 +
      normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot C.u_star)) 1))
    set C_m : ℝ := 8 * (Real.cos (Real.arcsin (-(8 * α))) / Real.cos (Real.arcsin (8 * tw_s)))
    have hC_nn : 0 ≤ C_m := by
      have hθ := (C.hInv_pt hα0 hα hρ0 hρ hc0 hc16 hk0 i (C.w_pt i)
        (by simp; exact (mul_pos hk0 (by linarith [hR.1, hR.2.1, hR.2.2.1])).le)).1
      dsimp [D_two] at hθ
      have hc1 : 0 < Real.cos (Real.arcsin (-(8 * α))) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hθ).1, Real.pi_gt_three], by linarith [(abs_le.mp hθ).2, Real.pi_gt_three]⟩
      have htw : |tw_s| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo (C.hProp_i i C.u_star ⟨by linarith [C.hδu0], by linarith [C.hδu0]⟩).2.2.2.2.1
      have hc2 : 0 < Real.cos (Real.arcsin (8 * tw_s)) := by
        rw [Real.cos_arcsin]; apply Real.sqrt_pos.mpr
        have : |8 * tw_s| < 1 / 6 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
        rw [← sq_abs]; nlinarith [abs_nonneg (8 * tw_s)]
      dsimp [C_m]; positivity
    have hww_eq (z : Euc 2) (hz_y : C.y_lin i z = C.u_star) : C.D_two.ww_of i z = C_m * swFinalA0C3SWall ρ (C.w1_lin z) := by
      dsimp [D_two, swFinalA0C3ParWallWw, C_m, tw_s]; rw [hz_y]; ring
    have hw1_comb : C.w1_lin (a • x + b • y) = a * C.w1_lin x + b * C.w1_lin y := by
      dsimp only [w1_lin]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [ha_eq]; ring
    have hS_mono := (swFinalA0C3SWall_strictMono hρ0 (by linarith)).monotone
    have hmin_le : min (C.w1_lin x) (C.w1_lin y) ≤ C.w1_lin (a • x + b • y) := by
      rw [hw1_comb]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (C.w1_lin x) (C.w1_lin y)) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (C.w1_lin x) (C.w1_lin y)) hb
      have h3 : a * min (C.w1_lin x) (C.w1_lin y) + b * min (C.w1_lin x) (C.w1_lin y) = min (C.w1_lin x) (C.w1_lin y) := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hle_max : C.w1_lin (a • x + b • y) ≤ max (C.w1_lin x) (C.w1_lin y) := by
      rw [hw1_comb]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (C.w1_lin x) (C.w1_lin y)) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (C.w1_lin x) (C.w1_lin y)) hb
      have h3 : a * max (C.w1_lin x) (C.w1_lin y) + b * max (C.w1_lin x) (C.w1_lin y) = max (C.w1_lin x) (C.w1_lin y) := by
        rw [← add_mul, hab, one_mul]
      linarith
    rw [hww_eq _ hy_comb]
    have hwx := hww_eq x hyx; have hwy := hww_eq y hyy
    set z_w := C_m * swFinalA0C3SWall ρ (C.w1_lin (a • x + b • y))
    rcases le_total (C.w1_lin x) (C.w1_lin y) with hxy_le | hyx_le
    · rw [min_eq_left hxy_le] at hmin_le; rw [max_eq_right hxy_le] at hle_max
      have hlo : C.D_two.ww_of i x ≤ z_w := by rw [hwx]; exact mul_le_mul_of_nonneg_left (hS_mono hmin_le) hC_nn
      have hhi : z_w ≤ C.D_two.ww_of i y := by rw [hwy]; exact mul_le_mul_of_nonneg_left (hS_mono hle_max) hC_nn
      rcases le_or_gt z_w 0 with hz0 | hz0 <;> nlinarith [hx.2.2, hy.2.2]
    · rw [min_eq_right hyx_le] at hmin_le; rw [max_eq_left hyx_le] at hle_max
      have hlo : C.D_two.ww_of i y ≤ z_w := by rw [hwy]; exact mul_le_mul_of_nonneg_left (hS_mono hmin_le) hC_nn
      have hhi : z_w ≤ C.D_two.ww_of i x := by rw [hwx]; exact mul_le_mul_of_nonneg_left (hS_mono hle_max) hC_nn
      rcases le_or_gt z_w 0 with hz0 | hz0 <;> nlinarith [hx.2.2, hy.2.2]
  exact ⟨hball_c, hru_c, hww_c⟩

end SwFinalA0C4PatchCtx

end BPartnerPatchBijConv

#print axioms Poincare4DModern.Core.SwFinalA0C4PatchCtx.hΦ2_bij
#print axioms Poincare4DModern.Core.SwFinalA0C4PatchCtx.hΦ2_inj
#print axioms Poincare4DModern.Core.SwFinalA0C4PatchCtx.hBad_conv

end Poincare4DModern.Core
