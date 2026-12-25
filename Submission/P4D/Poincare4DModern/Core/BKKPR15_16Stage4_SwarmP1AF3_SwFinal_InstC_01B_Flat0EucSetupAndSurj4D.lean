/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # `SwFinal_InstC_01B`: Flat-at-0 Euclidean Setup & Core Surjectivity -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk swP1MidJ_02D2_norm_split
  swP1MidJ_02D2_norm_prod swP1MidJ_02D2_ball_prod_mem_nhds swP1MidJ_02D2_ball_univ_mem_nhds
  swP1MidJ_02D2_exists_refl_det2D_pos swP1MidJ_02D2_mkUShear from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D

section SwFinalInstC01B
local notation "hbp" => swP1MidJ_02D2_ball_prod_mem_nhds

/-- Bundled setup data produced by `swFinalInstC01_flat0_setup_and_surj` for `SwFinal_InstC_01C`. -/
structure SwFinalInstC01Flat0Setup (H_loc : ℝ → Euc4 → Euc4) (α_H r_H : ℝ) where
  eA : Euc 2 ≃L[ℝ] Euc 2
  b_q : Bool
  b_w_base : Bool
  R_round : ℝ
  A_unell : Cdx25B2RegularAnnulus Euc4
  φ_cut : ℝ → Euc 2 → Euc 2
  S_sw : ℝ → SmoothEucDiffeo 4
  S_u : ℝ → SmoothEucDiffeo 4
  P_lin : Euc4 →L[ℝ] Euc4
  H_norm : ℝ → Euc4 → Euc4
  α_1 : ℝ
  α_cut : ℝ
  C_bd : ℝ
  r_pole : ℝ
  R_col : ℝ
  r_unell : ℝ
  L_φ : ℝ
  L_αv : ℝ
  R_tail : ℝ
  hR1 : 1 < R_round
  hA_gt_of_ge : ∀ {r : ℝ}, 0 < r → ∀ q : Euc 2, r * R_round ≤ ‖q‖ → r < ‖eA q‖
  hUn_in : ∀ q : attachingRegion,
    eA (euc4FstCLM (A_unell.F (handleToEuc4 q.1))) = q.1.1.1 ∧
    euc4SndCLM (A_unell.F (handleToEuc4 q.1)) = q.1.2.1
  hUn_out : ∀ q : attachingRegion,
    A_unell.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      euc2ProdToEuc4 (R_round • tgReflX2D b_q q.1.1.1, q.1.2.1)
  hUn_bd : ∀ z ∈ cdx25B_annulus,
    1 ≤ ‖eA (euc4FstCLM (A_unell.F z))‖ ∧ ‖euc4FstCLM (A_unell.F z)‖ ≤ R_round ∧
    (z ∈ cdx25B_openAnnulus → ‖euc4FstCLM (A_unell.F z)‖ < R_round) ∧
    (euc4ToEuc2Prod (A_unell.F z)).2 = (euc4ToEuc2Prod z).2
  hα1 : 0 < α_1
  hα1_le : α_1 ≤ α_H
  hαcut0 : 0 < α_cut
  hαcut_le_half1 : α_cut ≤ α_1 / 2
  hCbd0 : 0 < C_bd
  hrpole0 : 0 < r_pole
  hRcol_eq : R_col = (59 / 64 : ℝ) * r_pole
  hrunell0 : 0 < r_unell
  hrunell_eq : r_unell = R_round * r_pole
  hrunell_lt : r_unell < min (r_H / 2) (1 / 8)
  hLφ0 : 0 < L_φ
  hLαv0 : 0 < L_αv
  hRtail_ge : (‖(eA : Euc 2 →L[ℝ] Euc 2)‖ + 1) * R_round + 2 ≤ R_tail
  hPlin_apply : ∀ z : Euc4, P_lin z = euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w_base (euc4SndCLM z))
  hHnorm_eq : ∀ α z, H_norm α z = (S_sw α).toEquiv (tgSwap4D.toEquiv (H_loc α (P_lin z)))
  hSsw_to : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4,
    (S_sw α).toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z - φ_cut α (euc4FstCLM z))
  hSu_to : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4,
    (S_u α).toEquiv z = euc2ProdToEuc4 (euc4FstCLM z - φ_cut α (euc4SndCLM z), euc4SndCLM z)
  hSu_inv : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4,
    (S_u α).toEquiv.symm z = euc2ProdToEuc4 (euc4FstCLM z + φ_cut α (euc4SndCLM z), euc4SndCLM z)
  hSu_conj : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4,
    (S_u α).toEquiv z = tgSwap4D.toEquiv ((S_sw α).toEquiv (tgSwap4D.toEquiv z))
  hφα_cd : ∀ α ∈ ball (0 : ℝ) α_1, ContDiff ℝ ∞ (φ_cut α)
  hφ0_zero : ∀ v ∈ closedBall (0 : Euc 2) R_col, φ_cut 0 v = 0
  hLφ_bd : ∀ α ∈ ball (0 : ℝ) α_cut, ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_cut α v‖ ≤ L_φ * ‖v‖
  hLαv_bd : ∀ α₁ ∈ ball (0 : ℝ) α_cut, ∀ α₂ ∈ ball (0 : ℝ) α_cut,
    ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_cut α₁ v - φ_cut α₂ v‖ ≤ L_αv * |α₁ - α₂| * ‖v‖
  hIdCol_pole : ∀ α ∈ ball (0 : ℝ) α_cut,
    ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r_pole ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_max →
        (∀ y w : Euc 2, 1 ≤ ‖y‖ → ‖y‖ ≤ R_tail → ‖w‖ ≤ 1 →
          (63.5 / 64 : ℝ) * r_pole < ‖(euc4ToEuc2Prod (H_norm α (euc2ProdToEuc4 (r_pole • y, ρ • w)))).1‖) ∧
        ∃ A_col : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion, A_col.F (handleToEuc4 q.1) = euc2ProdToEuc4 (R_col • q.1.1.1, ρ • q.1.2.1)) ∧
          (∀ q : attachingRegion, A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            H_norm α (euc2ProdToEuc4 (r_pole • q.1.1.1, ρ • q.1.2.1))) ∧
          (∀ z ∈ cdx25B_annulus,
            R_col ≤ ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ∧ ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ≤ (65 / 64 : ℝ) * r_pole ∧
            ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * ρ ∧
            (z ∈ cdx25B_openAnnulus →
              ‖(euc4ToEuc2Prod (A_col.F z)).1‖ < (63.25 / 64 : ℝ) * r_pole ∨
              ∃ y w' : Euc 2, ‖y‖ < r_pole ∧ ‖w'‖ ≤ 1 ∧ A_col.F z = H_norm α (euc2ProdToEuc4 (y, ρ • w'))))
  hKcore_sub : ∀ α ∈ ball (0 : ℝ) α_cut, ∀ v : Euc 2, ‖v‖ ≤ (63.25 / 64 : ℝ) * r_pole →
    ∃ q : Euc 2, ‖q‖ < r_unell ∧ (S_u α).toEquiv.symm (euc2ProdToEuc4 (0, v)) = H_loc α (euc2ProdToEuc4 (q, 0))
  hCore_graph : ∀ α ∈ ball (0 : ℝ) α_cut, ∀ q : Euc 2, ‖q‖ < r_unell →
    (euc4ToEuc2Prod (H_loc α (euc2ProdToEuc4 (q, 0)))).1 = φ_cut α (euc4ToEuc2Prod (H_loc α (euc2ProdToEuc4 (q, 0)))).2

/-- Constructs `SwFinalInstC01Flat0Setup` with `φ_cut 0 v = 0` on `closedBall 0 R_col`. -/
theorem swFinalInstC01_flat0_setup_and_surj
    {H_loc : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2) (ball (0 : ℝ) α_H ×ˢ ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ ball (0 : ℝ) α_H, H_loc α 0 = 0)
    (hH0_bij : Bijective (fderiv ℝ (H_loc 0) 0))
    (hTrans : Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hFlat0 : ∀ q : Euc 2, ‖q‖ < r_H → euc4FstCLM (H_loc 0 (euc2ProdToEuc4 (q, 0))) = 0) :
    Nonempty (SwFinalInstC01Flat0Setup H_loc α_H r_H) := by
  classical
  have hpe := euc4ToEuc2Prod_euc2ProdToEuc4
  have hfm := swP1MidJ_02D2_fst_mk
  have hsm := swP1MidJ_02D2_snd_mk
  let mk4 := euc2ProdToEuc4
  let ι₁ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let A_mat : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp ι₁)
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A_mat (LinearMap.ker_eq_bot.mpr hTrans.1) (LinearMap.range_eq_top.mpr hTrans.2)
  let H_sw : ℝ → Euc4 → Euc4 := fun α z => tgSwap4D.toEquiv (H_loc α z)
  have hmk0 : mk4 (0, 0) = 0 := euc2ProdToEuc4CLM.map_zero
  have hdH0 : DifferentiableAt ℝ (H_loc 0) 0 :=
    ((hH_cd.contDiffAt (hbp (mem_ball_self hαH) (mem_ball_self hrH))).comp (0 : Euc4)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hHsw_bij : Bijective (fderiv ℝ (H_sw 0) 0) := by
    change Bijective (fderiv ℝ (tgSwap4D.toEquiv ∘ H_loc 0) 0)
    rw [fderiv_comp 0 (tgSwap4D.contDiff_toFun.differentiable (by simp) _) hdH0]
    exact (tgSwap4D.bijective_fderiv _).comp hH0_bij
  have hdHloc0' : HasFDerivAt (H_loc 0) (fderiv ℝ (H_loc 0) 0) (ι₁ 0) := by rw [map_zero]; exact hdH0.hasFDerivAt
  have hdHsw0 : DifferentiableAt ℝ (H_sw 0) 0 := (tgSwap4D.contDiff_toFun.differentiable (by simp) _).comp 0 hdH0
  have hdHsw0' : HasFDerivAt (H_sw 0) (fderiv ℝ (H_sw 0) 0) (ι₁ 0) := by rw [map_zero]; exact hdHsw0.hasFDerivAt
  have hAsw_eq : euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁) = A_mat := by
    have hfun : euc4FstCLM ∘ H_sw 0 ∘ ι₁ = euc4SndCLM ∘ H_loc 0 ∘ ι₁ := funext fun u => by
      change (euc4ToEuc2Prod (mk4 ((euc4ToEuc2Prod _).2, (euc4ToEuc2Prod _).1))).1 = _; rw [hpe]; rfl
    exact (euc4FstCLM.hasFDerivAt.comp 0 (hdHsw0'.comp 0 ι₁.hasFDerivAt)).unique
      (by rw [hfun]; exact euc4SndCLM.hasFDerivAt.comp 0 (hdHloc0'.comp 0 ι₁.hasFDerivAt))
  have hsw0 : tgSwap4D.toEquiv (0 : Euc4) = 0 := by
    change mk4 (euc4SndCLM 0, euc4FstCLM 0) = 0; rw [map_zero, map_zero]; exact hmk0
  obtain ⟨φ_cut, S_sw, α_1, r_1, hα1, hα1_le, hr1, hr1_le, hφ_cd, hφ0, hSsw_to, _, hSH_cd, hSH0, hSH_flat, _, hC'_bij⟩ :=
    swP1MidJ_param_vertical_straighten_germ hαH hrH (tgSwap4D.contDiff_toFun.comp_contDiffOn hH_cd)
      (fun α hα => by dsimp only [H_sw]; rw [hH0 α hα, hsw0]) hHsw_bij (hAsw_eq.symm ▸ hTrans)
  obtain ⟨L_φ, L_αv, hLφ0, hLαv0, hLφ_bd, hLαv_bd⟩ := swP1MidJ_02D2_shear_lip_and_alpha_lip hα1 hφ_cd hφ0
  obtain ⟨b_q, R_round, A_unell, hR1, hUn_in, hUn_out, hUn_bd⟩ := swPosGenus04A1_gl2_unellipse_annulus_euc A_mat hTrans
  have hA_gt_of_ge : ∀ {r : ℝ}, 0 < r → ∀ q : Euc 2, r * R_round ≤ ‖q‖ → r < ‖A_mat q‖ := fun {r} hr0 q hq => by
    have hqn : 0 < ‖q‖ := lt_of_lt_of_le (mul_pos hr0 (by linarith)) hq
    let θ : Euc 2 := tgReflX2D b_q (‖q‖⁻¹ • q)
    have hθ1 : ‖θ‖ = 1 := by dsimp only [θ]; rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
    let q_ar : attachingRegion := ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ1.le⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hθ1⟩
    let z32 : Euc4 := mk4 ((3 / 2 : ℝ) • θ, 0)
    have hnz32 : ‖(euc4ToEuc2Prod z32).1‖ = 3 / 2 := by dsimp only [z32, mk4]; rw [hpe, norm_smul, hθ1]; norm_num
    have hgt1 : 1 < ‖A_mat (euc4FstCLM (A_unell.F z32))‖ :=
      (hUn_bd z32 ⟨by linarith, by linarith, by dsimp only [z32, mk4]; rw [hpe]; simp⟩).2.1 (by linarith)
    have hfst : euc4FstCLM (A_unell.F z32) = (R_round * ‖q‖⁻¹) • q := by
      rw [show A_unell.F z32 = mk4 (R_round • tgReflX2D b_q θ, 0) from hUn_out q_ar, hfm]; dsimp only [θ]; rw [tgReflX2D_invol, smul_smul]
    rw [hfst, map_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqn.le))] at hgt1
    have hmul := mul_lt_mul_of_pos_right hgt1 hqn
    have hrhs : R_round * ‖q‖⁻¹ * ‖A_mat q‖ * ‖q‖ = R_round * ‖A_mat q‖ := by field_simp [hqn.ne']
    nlinarith
  obtain ⟨b_w_base, hdetC⟩ := swP1MidJ_02D2_exists_refl_det2D_pos hC'_bij
  have hφ0_zero : ∃ r_z0 : ℝ, 0 < r_z0 ∧ ∀ v ∈ closedBall (0 : Euc 2) r_z0, φ_cut 0 v = 0 := by
    let g₀ : Euc 2 → Euc 2 := fun q => euc4SndCLM (H_loc 0 (mk4 (q, 0)))
    have hg0_cd : ContDiffOn ℝ ∞ g₀ (ball (0 : Euc 2) r_1) := fun q hq =>
      (euc4SndCLM.contDiff.contDiffAt.comp q (((hH_cd.contDiffAt (hbp (mem_ball_self hαH)
        (by rw [mem_ball_zero_iff]; have h1 := swP1MidJ_02D2_norm_prod q 0; rw [norm_zero, add_zero] at h1
            exact h1.trans_lt ((mem_ball_zero_iff.mp hq).trans_le hr1_le)))).comp q
        ((contDiffAt_const (c := (0 : ℝ))).prodMk ι₁.contDiff.contDiffAt)))).contDiffWithinAt
    have hsf : HasStrictFDerivAt g₀ (eA : Euc 2 →L[ℝ] Euc 2) 0 := by
      have hs := (hg0_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr1))).hasStrictFDerivAt_fderiv (by simp)
      have hfd : fderiv ℝ g₀ 0 = A_mat := (euc4SndCLM.hasFDerivAt.comp 0 (hdHloc0'.comp 0 ι₁.hasFDerivAt)).fderiv
      change HasStrictFDerivAt g₀ A_mat 0; rwa [← hfd]
    let loc := hsf.toOpenPartialHomeomorph g₀
    have hg00 : g₀ 0 = 0 := by dsimp only [g₀]; rw [hmk0, hH0 0 (mem_ball_self hαH), map_zero]
    have h0_tgt : (0 : Euc 2) ∈ loc.target := hg00 ▸ loc.map_source hsf.mem_toOpenPartialHomeomorph_source
    have h0_sym : loc.symm 0 = 0 := by have := loc.left_inv hsf.mem_toOpenPartialHomeomorph_source; change loc.symm (g₀ 0) = 0 at this; rwa [hg00] at this
    obtain ⟨r_b, hrb0, hrb⟩ := Metric.isOpen_iff.mp (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target isOpen_ball)
      0 ⟨h0_tgt, by rw [mem_preimage, h0_sym]; exact mem_ball_self hr1⟩
    refine ⟨r_b / 2, half_pos hrb0, fun v hv => ?_⟩
    have hvN := hrb (closedBall_subset_ball (half_lt_self hrb0) hv)
    set q := loc.symm v
    have hq_r1 : ‖q‖ < r_1 := mem_ball_zero_iff.mp hvN.2
    have hfl := hSH_flat 0 (mem_ball_self hα1) q hq_r1
    rw [hSsw_to 0 (mem_ball_self hα1), hpe] at hfl
    have h1 : euc4FstCLM (H_sw 0 (mk4 (q, 0))) = v := by change (euc4ToEuc2Prod (mk4 _)).1 = v; rw [hpe]; exact loc.right_inv hvN.1
    have h2 : euc4SndCLM (H_sw 0 (mk4 (q, 0))) = 0 := by change (euc4ToEuc2Prod (mk4 _)).2 = 0; rw [hpe]; exact hFlat0 q (hq_r1.trans_le hr1_le)
    rw [h1, h2, zero_sub, neg_eq_zero] at hfl; exact hfl
  obtain ⟨r_z0, hrz0, hφ0_on⟩ := hφ0_zero
  let P_lin : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((eA.symm.toContinuousLinearMap.comp euc4FstCLM).prod ((tgReflX2D b_w_base).comp euc4SndCLM))
  have hPlin_apply : ∀ z : Euc4, P_lin z = mk4 (eA.symm (euc4FstCLM z), tgReflX2D b_w_base (euc4SndCLM z)) := fun _ => rfl
  let r_norm : ℝ := r_1 / (‖P_lin‖ + 1)
  have hrnorm0 : 0 < r_norm := div_pos hr1 (by positivity)
  have hPlin_ball : ∀ z ∈ ball (0 : Euc4) r_norm, P_lin z ∈ ball (0 : Euc4) r_1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖P_lin z‖ ≤ ‖P_lin‖ * ‖z‖ := P_lin.le_opNorm z
      _ ≤ (‖P_lin‖ + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      _ < (‖P_lin‖ + 1) * r_norm := mul_lt_mul_of_pos_left hz (by positivity)
      _ = r_1 := mul_div_cancel₀ r_1 (by positivity)
  let H_norm : ℝ → Euc4 → Euc4 := fun α z => (S_sw α).toEquiv (H_sw α (P_lin z))
  have hHnorm_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_norm p.1 p.2) (ball (0 : ℝ) α_1 ×ˢ ball (0 : Euc4) r_norm) :=
    hSH_cd.comp (contDiffOn_fst.prodMk (P_lin.contDiff.contDiffOn.comp contDiffOn_snd (fun _ hp => (by exact hp.2)))) fun p hp => ⟨hp.1, hPlin_ball p.2 hp.2⟩
  have hHnorm0 : ∀ α ∈ ball (0 : ℝ) α_1, H_norm α 0 = 0 := fun α hα => by dsimp only [H_norm]; rw [map_zero, hSH0 α hα]
  have hHnorm2_zero : ∀ α ∈ ball (0 : ℝ) α_1, ∀ u : Euc 2, ‖u‖ < r_norm → (euc4ToEuc2Prod (H_norm α (mk4 (u, 0)))).2 = 0 := fun α hα u hu => by
    have hP : P_lin (mk4 (u, 0)) = mk4 (eA.symm u, 0) := by rw [hPlin_apply, hfm, hsm, map_zero]
    have hnu : ‖eA.symm u‖ < r_1 := by
      have h0 : ‖mk4 (u, 0)‖ < r_norm := by have h1 := swP1MidJ_02D2_norm_prod u 0; rw [norm_zero, add_zero] at h1; exact h1.trans_lt hu
      have hb := hPlin_ball (mk4 (u, 0)) (mem_ball_zero_iff.mpr h0)
      rw [hP, mem_ball_zero_iff] at hb; have hs := (swP1MidJ_02D2_norm_split (mk4 (eA.symm u, 0))).1; rw [hfm] at hs; exact hs.trans_lt hb
    dsimp only [H_norm]; rw [hP]; exact hSH_flat α hα (eA.symm u) hnu
  have hdSH0 : DifferentiableAt ℝ (fun z : Euc4 => (S_sw 0).toEquiv (H_sw 0 z)) 0 :=
    ((hSH_cd.contDiffAt (hbp (mem_ball_self hα1) (mem_ball_self hr1))).comp (0 : Euc4)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hHnorm_fd0 : fderiv ℝ (H_norm 0) 0 = (fderiv ℝ (fun z : Euc4 => (S_sw 0).toEquiv (H_sw 0 z)) 0).comp P_lin := by
    change fderiv ℝ ((fun z : Euc4 => (S_sw 0).toEquiv (H_sw 0 z)) ∘ P_lin) 0 = _
    rw [fderiv_comp 0 (by simpa [map_zero] using hdSH0) P_lin.differentiableAt, map_zero, P_lin.fderiv]
  have hHnorm_A_id : euc4FstCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    have h1 : euc4FstCLM ∘ (fun z : Euc4 => (S_sw 0).toEquiv (H_sw 0 z)) = euc4FstCLM ∘ H_sw 0 := funext fun z => by
      change euc4FstCLM ((S_sw 0).toEquiv (H_sw 0 z)) = euc4FstCLM (H_sw 0 z); rw [hSsw_to 0 (mem_ball_self hα1), hfm]
    have hEq := (euc4FstCLM.hasFDerivAt.comp 0 hdSH0.hasFDerivAt).unique (by rw [h1]; exact euc4FstCLM.hasFDerivAt.comp 0 hdHsw0.hasFDerivAt)
    apply ContinuousLinearMap.ext; intro w
    have hPι : P_lin (ι₁ w) = ι₁ (eA.symm w) := by
      rw [hPlin_apply]; change mk4 (eA.symm (euc4FstCLM (mk4 (w, 0))), tgReflX2D b_w_base (euc4SndCLM (mk4 (w, 0)))) = mk4 (eA.symm w, 0)
      rw [hfm, hsm, map_zero]
    simp only [ContinuousLinearMap.comp_apply, hHnorm_fd0, hPι, ContinuousLinearMap.id_apply]
    have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc 2 => T (ι₁ (eA.symm w))) hEq; simp only [ContinuousLinearMap.comp_apply] at h2; rw [h2]
    exact (congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T (eA.symm w)) hAsw_eq).trans (eA.apply_symm_apply w)
  have hHnorm_C_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₂)) := by
    have hCeq : euc4SndCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₂) =
        (euc4SndCLM.comp ((fderiv ℝ (fun z : Euc4 => (S_sw 0).toEquiv (H_sw 0 z)) 0).comp ι₂)).comp (tgReflX2D b_w_base) := by
      apply ContinuousLinearMap.ext; intro w
      have hPι : P_lin (ι₂ w) = ι₂ (tgReflX2D b_w_base w) := by
        rw [hPlin_apply]; change mk4 (eA.symm (euc4FstCLM (mk4 (0, w))), tgReflX2D b_w_base (euc4SndCLM (mk4 (0, w)))) = mk4 (0, tgReflX2D b_w_base w)
        rw [hfm, hsm, map_zero]
      simp only [ContinuousLinearMap.comp_apply, hHnorm_fd0, hPι]
    rwa [hCeq]
  let R_tail : ℝ := max 2 ((‖A_mat‖ + 1) * R_round + 2)
  obtain ⟨α_col, C_bd, r_colmax, hαcol0, hαcol_le, hCbd0, hrcolmax0, hIdCol⟩ :=
    swP1MidJ_02D1_param_idA_collar_euc (R_tail := R_tail) hα1 hrnorm0 (le_max_left _ _) hHnorm_cd hHnorm0 hHnorm2_zero hHnorm_A_id hHnorm_C_det
  let Ψ : ℝ × Euc 2 → ℝ × Euc 2 := fun p => (p.1, euc4FstCLM (H_norm p.1 (mk4 (p.2, 0))))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (ball (0 : ℝ) α_1 ×ˢ ball (0 : Euc 2) r_norm) := fun p hp =>
    (contDiffAt_fst.prodMk (euc4FstCLM.contDiff.contDiffAt.comp p ((hHnorm_cd.contDiffAt
      (hbp hp.1 (by rw [mem_ball_zero_iff]; have h1 := swP1MidJ_02D2_norm_prod p.2 0; rw [norm_zero, add_zero] at h1; exact h1.trans_lt (mem_ball_zero_iff.mp hp.2)))).comp p
      (contDiffAt_fst.prodMk (ι₁.contDiff.contDiffAt.comp p contDiffAt_snd))))).contDiffWithinAt
  have hdHn0 : DifferentiableAt ℝ (H_norm 0) 0 :=
    ((hHnorm_cd.contDiffAt (hbp (mem_ball_self hα1) (mem_ball_self hrnorm0))).comp (0 : Euc4)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hdHn0' : HasFDerivAt (H_norm 0) (fderiv ℝ (H_norm 0) 0) (ι₁ 0) := by rw [map_zero]; exact hdHn0.hasFDerivAt
  have hf0_fd : HasFDerivAt (fun y : Euc 2 => euc4FstCLM (H_norm 0 (mk4 (y, 0)))) (ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
    rw [← hHnorm_A_id]; exact euc4FstCLM.hasFDerivAt.comp 0 (hdHn0'.comp 0 ι₁.hasFDerivAt)
  have hΨ_bij : Bijective (fderiv ℝ Ψ (0, 0)) := by
    have hdΨ := (hΨ_cd.contDiffAt (hbp (mem_ball_self hα1) (mem_ball_self hrnorm0))).differentiableAt (by simp)
    have hinj : Injective (fderiv ℝ Ψ (0, 0)) := by
      rw [injective_iff_map_eq_zero]; rintro ⟨da, dy⟩ hv
      have hda : da = 0 := by
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ (Euc 2)).hasFDerivAt.comp (0, 0) hdΨ.hasFDerivAt).unique
          ((ContinuousLinearMap.fst ℝ ℝ (Euc 2)).hasFDerivAt (x := ((0 : ℝ), (0 : Euc 2))))
        have h2 := congrArg (fun T : ℝ × Euc 2 →L[ℝ] ℝ => T (da, dy)) h1; simpa [hv] using h2.symm
      subst hda
      have hsnd := ((ContinuousLinearMap.snd ℝ ℝ (Euc 2)).hasFDerivAt.comp (0, 0) hdΨ.hasFDerivAt).comp (0 : Euc 2)
        ((hasFDerivAt_const (0 : ℝ) (0 : Euc 2)).prodMk (hasFDerivAt_id (0 : Euc 2)))
      have hdy : dy = 0 := by have h3 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T dy) (hsnd.unique hf0_fd); simpa [hv] using h3.symm
      exact Prod.ext rfl hdy
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eΨ : (ℝ × Euc 2) ≃L[ℝ] (ℝ × Euc 2) := ContinuousLinearEquiv.ofBijective (fderiv ℝ Ψ (0, 0)) (LinearMap.ker_eq_bot.mpr hΨ_bij.1) (LinearMap.range_eq_top.mpr hΨ_bij.2)
  have hsfΨ : HasStrictFDerivAt Ψ (eΨ : (ℝ × Euc 2) →L[ℝ] (ℝ × Euc 2)) (0, 0) :=
    (hΨ_cd.contDiffAt (hbp (mem_ball_self hα1) (mem_ball_self hrnorm0))).hasStrictFDerivAt_fderiv (by simp)
  let locΨ := hsfΨ.toOpenPartialHomeomorph Ψ
  have hΨ00 : Ψ (0, 0) = (0, 0) := by dsimp only [Ψ]; rw [hmk0, hHnorm0 0 (mem_ball_self hα1), map_zero]
  have h0_tgtΨ : ((0 : ℝ), (0 : Euc 2)) ∈ locΨ.target := hΨ00 ▸ locΨ.map_source hsfΨ.mem_toOpenPartialHomeomorph_source
  have h0_locsymm : locΨ.symm (0, 0) = (0, 0) := by have := locΨ.left_inv hsfΨ.mem_toOpenPartialHomeomorph_source; rwa [show locΨ (0, 0) = (0, 0) from hΨ00] at this
  obtain ⟨δ_f0, hδf0, hδf0_bd⟩ := Metric.eventually_nhds_iff.mp (hf0_fd.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 256))
  obtain ⟨r_s0, hrs0, hrs0_sub⟩ := Metric.isOpen_iff.mp
    (locΨ.continuousOn_symm.isOpen_inter_preimage locΨ.open_target (isOpen_ball.prod isOpen_ball)) (0, 0)
    ⟨h0_tgtΨ, by rw [mem_preimage, h0_locsymm]; exact ⟨mem_ball_self hα1, mem_ball_self (lt_min hδf0 hrnorm0)⟩⟩
  let r_pole : ℝ := min (min r_colmax (min (r_norm / 2) (r_s0 / 2))) (min (min (r_1 / (4 * R_round)) (1 / (16 * R_round))) r_z0)
  have hrpole0 : 0 < r_pole := lt_min (lt_min hrcolmax0 (lt_min (half_pos hrnorm0) (half_pos hrs0))) (lt_min (lt_min (by positivity) (by positivity)) hrz0)
  let R_col : ℝ := (59 / 64 : ℝ) * r_pole
  let r_unell : ℝ := R_round * r_pole
  have hrunell0 : 0 < r_unell := by dsimp only [r_unell]; positivity
  have hrunell_le_r1 : r_unell ≤ r_1 / 4 := by
    have h1 : r_pole ≤ r_1 / (4 * R_round) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * R_round)).mp h1; dsimp only [r_unell]; linarith
  have hrunell_lt : r_unell < min (r_H / 2) (1 / 8) := lt_min
    (by linarith [hrunell_le_r1, hr1_le, hr1])
    (by have h1 : r_pole ≤ 1 / (16 * R_round) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        have h2 := (le_div_iff₀ (by positivity : 0 < 16 * R_round)).mp h1; dsimp only [r_unell]; linarith)
  have hO_surj : IsOpen (locΨ.target ∩ locΨ.symm ⁻¹' (ball (0 : ℝ) α_1 ×ˢ ball (0 : Euc 2) (min r_norm r_pole))) :=
    locΨ.continuousOn_symm.isOpen_inter_preimage locΨ.open_target (isOpen_ball.prod isOpen_ball)
  have hSub_surj : ({(0 : ℝ)} : Set ℝ) ×ˢ closedBall (0 : Euc 2) ((63.25 / 64 : ℝ) * r_pole) ⊆
      locΨ.target ∩ locΨ.symm ⁻¹' (ball (0 : ℝ) α_1 ×ˢ ball (0 : Euc 2) (min r_norm r_pole)) := by
    rintro ⟨a, v⟩ ⟨ha, hv⟩; dsimp only at ha hv; rw [mem_singleton_iff.mp ha]
    have hv_rs0 : dist ((0 : ℝ), v) (0, 0) < r_s0 := by
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
      have hrp_rs0 : r_pole ≤ r_s0 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [mem_closedBall_zero_iff.mp hv]
    obtain ⟨htgt, hsymm1, hsymm2⟩ := hrs0_sub hv_rs0
    refine ⟨htgt, hsymm1, ?_⟩; rw [mem_ball_zero_iff] at hsymm2 ⊢
    have hinv := locΨ.right_inv htgt
    have ha_eq : (locΨ.symm (0, v)).1 = 0 := congrArg Prod.fst hinv
    have hv_eq : euc4FstCLM (H_norm 0 (mk4 ((locΨ.symm (0, v)).2, 0))) = v := by
      have h2 : euc4FstCLM (H_norm (locΨ.symm (0, v)).1 (mk4 ((locΨ.symm (0, v)).2, 0))) = v := congrArg Prod.snd hinv
      rwa [ha_eq] at h2
    have hbd := hδf0_bd (by rw [dist_zero_right]; exact hsymm2.trans_le (min_le_left _ _))
    have hf00 : euc4FstCLM (H_norm 0 (mk4 (0, 0))) = 0 := by rw [hmk0, hHnorm0 0 (mem_ball_self hα1), map_zero]
    rw [hf00, sub_zero, sub_zero, ContinuousLinearMap.id_apply, hv_eq] at hbd
    have htri := norm_sub_norm_le (locΨ.symm (0, v)).2 v; rw [norm_sub_rev] at htri
    exact lt_min (hsymm2.trans_le (min_le_right _ _)) (by linarith [mem_closedBall_zero_iff.mp hv, hrpole0])
  obtain ⟨U_a, V_v, hUa_open, _, h0_Ua, hK_Vv, hUV_surj⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc 2) ((63.25 / 64 : ℝ) * r_pole)) hO_surj hSub_surj
  obtain ⟨α_surj, hαsurj0, hball_Ua⟩ := Metric.isOpen_iff.mp hUa_open 0 (h0_Ua rfl)
  let α_cut : ℝ := min (min α_col (α_1 / 2)) α_surj
  have hαcut0 : 0 < α_cut := lt_min (lt_min hαcol0 (half_pos hα1)) hαsurj0
  have hφα_cd_all : ∀ α ∈ ball (0 : ℝ) α_1, ContDiff ℝ ∞ (φ_cut α) := fun α hα =>
    contDiff_iff_contDiffAt.mpr fun y => (hφ_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := y) hα)).comp y ((contDiffAt_const (c := α)).prodMk contDiffAt_id)
  let S_u : ℝ → SmoothEucDiffeo 4 := fun α => if h : α ∈ ball (0 : ℝ) α_1 then swP1MidJ_02D2_mkUShear (φ_cut α) (hφα_cd_all α h) else tgSwap4D
  have hSu_to : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4, (S_u α).toEquiv z = mk4 (euc4FstCLM z - φ_cut α (euc4SndCLM z), euc4SndCLM z) := fun α hα z => by dsimp only [S_u]; rw [dite_eq_left hα]; rfl
  have hSu_inv : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4, (S_u α).toEquiv.symm z = mk4 (euc4FstCLM z + φ_cut α (euc4SndCLM z), euc4SndCLM z) := fun α hα z => by dsimp only [S_u]; rw [dite_eq_left hα]; rfl
  have hSu_conj : ∀ α ∈ ball (0 : ℝ) α_1, ∀ z : Euc4, (S_u α).toEquiv z = tgSwap4D.toEquiv ((S_sw α).toEquiv (tgSwap4D.toEquiv z)) := fun α hα z => by
    rw [hSu_to α hα, hSsw_to α hα]
    change _ = mk4 ((euc4ToEuc2Prod (mk4 _)).2, (euc4ToEuc2Prod (mk4 _)).1); rw [hpe]; congr 1
  refine ⟨{
    eA := eA, b_q := b_q, b_w_base := b_w_base, R_round := R_round, A_unell := A_unell,
    φ_cut := φ_cut, S_sw := S_sw, S_u := S_u, P_lin := P_lin, H_norm := H_norm,
    α_1 := α_1, α_cut := α_cut, C_bd := C_bd, r_pole := r_pole, R_col := R_col,
    r_unell := r_unell, L_φ := L_φ, L_αv := L_αv, R_tail := R_tail,
    hR1 := hR1, hA_gt_of_ge := hA_gt_of_ge, hUn_in := hUn_in, hUn_out := hUn_out,
    hUn_bd := fun z hz => let h := hUn_bd z hz; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    hα1 := hα1, hα1_le := hα1_le, hαcut0 := hαcut0, hαcut_le_half1 := (min_le_left _ _).trans (min_le_right _ _),
    hCbd0 := hCbd0, hrpole0 := hrpole0, hRcol_eq := rfl, hrunell0 := hrunell0, hrunell_eq := rfl, hrunell_lt := hrunell_lt,
    hLφ0 := hLφ0, hLαv0 := hLαv0, hRtail_ge := le_max_right _ _,
    hPlin_apply := hPlin_apply, hHnorm_eq := fun _ _ => rfl,
    hSsw_to := hSsw_to, hSu_to := hSu_to, hSu_inv := hSu_inv, hSu_conj := hSu_conj, hφα_cd := hφα_cd_all,
    hφ0_zero := fun v hv => hφ0_on v (closedBall_subset_closedBall (by have : r_pole ≤ r_z0 := (min_le_right _ _).trans (min_le_right _ _); dsimp only [R_col]; linarith) hv),
    hLφ_bd := fun α hα v hv => hLφ_bd α (ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hα)) v hv,
    hLαv_bd := fun α₁ hα₁ α₂ hα₂ v hv => hLαv_bd α₁ (ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hα₁))
      α₂ (ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hα₂)) v hv,
    hIdCol_pole := fun α hα => by
      obtain ⟨ρ_m, hρm0, hρmle, hBuild⟩ := hIdCol α (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hα) r_pole hrpole0 ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨ρ_m, hρm0, hρmle, fun ρ hρ0 hρle => let ⟨hT, hA⟩ := hBuild ρ hρ0 hρle; ⟨fun y w hy1 hy2 hw => (hT y w hy1 hy2 hw).2, hA⟩⟩,
    hKcore_sub := fun α hα v hv => by
      have hα_1 : α ∈ ball (0 : ℝ) α_1 := ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans hαcol_le) hα
      obtain ⟨htgt, _, hsy⟩ := hUV_surj (a := (α, v)) ⟨hball_Ua (ball_subset_ball (min_le_right _ _) hα), hK_Vv (mem_closedBall_zero_iff.mpr hv)⟩
      set y := (locΨ.symm (α, v)).2
      have hinv := locΨ.right_inv htgt
      have ha_eq : (locΨ.symm (α, v)).1 = α := congrArg Prod.fst hinv
      have hfy : euc4FstCLM (H_norm α (mk4 (y, 0))) = v := by
        have h2 : euc4FstCLM (H_norm (locΨ.symm (α, v)).1 (mk4 (y, 0))) = v := congrArg Prod.snd hinv
        rwa [ha_eq] at h2
      have hy_rn : ‖y‖ < r_norm := (mem_ball_zero_iff.mp hsy).trans_le (min_le_left _ _)
      have hy_rp : ‖y‖ < r_pole := (mem_ball_zero_iff.mp hsy).trans_le (min_le_right _ _)
      have hHn_eq : H_norm α (mk4 (y, 0)) = mk4 (v, 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H_norm α (mk4 (y, 0)))]; congr 1; exact Prod.ext hfy (hHnorm2_zero α hα_1 y hy_rn)
      have hSw_inv : (S_u α).toEquiv.symm (mk4 (0, v)) = H_loc α (mk4 (eA.symm y, 0)) := by
        refine (S_u α).toEquiv.symm_apply_eq.mpr (Eq.symm ?_)
        rw [hSu_conj α hα_1]
        have hP : P_lin (mk4 (y, 0)) = mk4 (eA.symm y, 0) := by rw [hPlin_apply, hfm, hsm, map_zero]
        change tgSwap4D.toEquiv ((S_sw α).toEquiv (H_sw α (mk4 (eA.symm y, 0)))) = _
        rw [← hP]; change tgSwap4D.toEquiv (H_norm α (mk4 (y, 0))) = _
        rw [hHn_eq]; change mk4 ((euc4ToEuc2Prod (mk4 (v, 0))).2, (euc4ToEuc2Prod (mk4 (v, 0))).1) = _; rw [hpe]
      refine ⟨eA.symm y, ?_, hSw_inv⟩
      by_contra hge; push Not at hge
      have hgt := hA_gt_of_ge hrpole0 (eA.symm y) (by dsimp only [r_unell] at hge; linarith)
      rw [show A_mat (eA.symm y) = y from eA.apply_symm_apply y] at hgt; linarith,
    hCore_graph := fun α hα q hq => by
      have hα_1 : α ∈ ball (0 : ℝ) α_1 := ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans hαcol_le) hα
      have hfl := hSH_flat α hα_1 q (by linarith [hq, hrunell_le_r1, hr1]); rw [hSsw_to α hα_1, hpe] at hfl
      have h1' : euc4FstCLM (H_sw α (mk4 (q, 0))) = (euc4ToEuc2Prod (H_loc α (mk4 (q, 0)))).2 := by
        change (euc4ToEuc2Prod (mk4 ((euc4ToEuc2Prod _).2, (euc4ToEuc2Prod _).1))).1 = _; rw [hpe]
      have h2' : euc4SndCLM (H_sw α (mk4 (q, 0))) = (euc4ToEuc2Prod (H_loc α (mk4 (q, 0)))).1 := by
        change (euc4ToEuc2Prod (mk4 ((euc4ToEuc2Prod _).2, (euc4ToEuc2Prod _).1))).2 = _; rw [hpe]
      rw [h1', h2'] at hfl; exact sub_eq_zero.mp hfl }⟩

end SwFinalInstC01B

#print axioms swFinalInstC01_flat0_setup_and_surj

end Poincare4DModern.Core
