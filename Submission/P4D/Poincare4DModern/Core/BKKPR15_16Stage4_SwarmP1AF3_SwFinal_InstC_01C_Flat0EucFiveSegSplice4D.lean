/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01C1_UpperCollarAndUnell4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwFinal_InstC_01C`: Flat-at-0 Five-Segment Euclidean Splice with Strict `R_mid < ‖v‖`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01C_Flat0EucFiveSegSplice4D`)

Slice 3B (`≤ 30 KB`) of `SwFinal_InstC_01`: joins `A_vert → A_shear → A_climb → A_col → A_unell_sc`
into `A_euc` with `φ_cut 0 v = 0` on `closedBall 0 R_col` and **strict `R_mid < ‖v‖`** on Branch 2.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D

section SwFinalInstC01C
local notation "mk4" => euc2ProdToEuc4
local notation "pr4" => euc4ToEuc2Prod
local notation "fst4" => euc4FstCLM
local notation "snd4" => euc4SndCLM
local notation "Ann" => cdx25B_annulus
local notation "OAnn" => cdx25B_openAnnulus
local notation "RegA" => Cdx25B2RegularAnnulus

/-- **Flat-at-0 Five-Segment Euclidean Splice (`swFinalInstC01_param_euc_poleToUnell_flat0`)**:
Exports `φ_cut 0 v = 0` on `closedBall 0 R_col` and **strict `R_mid < ‖v‖`** on Branch 2. -/
theorem swFinalInstC01_param_euc_poleToUnell_flat0
    {H_loc : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
      (ball (0 : ℝ) α_H ×ˢ ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ ball (0 : ℝ) α_H, H_loc α 0 = 0)
    (hH_bij : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H,
      Bijective (fderiv ℝ (H_loc α) z))
    (hH_inj : ∀ α ∈ ball (0 : ℝ) α_H, InjOn (H_loc α) (ball (0 : Euc4) r_H))
    (hTrans : Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hFlat0 : ∀ q : Euc 2, ‖q‖ < r_H → fst4 (H_loc 0 (mk4 (q, 0))) = 0) :
    ∃ (α_cut r_pole R_col r_unell L_φ L_αv : ℝ) (b_q b_w_base : Bool)
      (φ_cut : ℝ → Euc 2 → Euc 2),
      0 < α_cut ∧ α_cut ≤ α_H ∧ 0 < r_pole ∧ R_col = (59 / 64 : ℝ) * r_pole ∧
      0 < r_unell ∧ r_unell < min (r_H / 2) (1 / 8) ∧ 0 < L_φ ∧ 0 < L_αv ∧
      (∀ v ∈ closedBall (0 : Euc 2) R_col, φ_cut 0 v = 0) ∧
      (∀ α ∈ ball (0 : ℝ) α_cut, ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_cut α v‖ ≤ L_φ * ‖v‖) ∧
      (∀ α₁ ∈ ball (0 : ℝ) α_cut, ∀ α₂ ∈ ball (0 : ℝ) α_cut,
        ∀ v ∈ closedBall (0 : Euc 2) 1, ‖φ_cut α₁ v - φ_cut α₂ v‖ ≤ L_αv * |α₁ - α₂| * ‖v‖) ∧
      (∀ α ∈ ball (0 : ℝ) α_cut, ContDiff ℝ ∞ (φ_cut α)) ∧
      (∀ α ∈ ball (0 : ℝ) α_cut, ∀ q : Euc 2, ‖q‖ < r_unell →
        (pr4 (H_loc α (mk4 (q, 0)))).1 = φ_cut α (pr4 (H_loc α (mk4 (q, 0)))).2) ∧
      ∀ α ∈ ball (0 : ℝ) α_cut,
        ∀ (flipW b_pole : Bool) {R_in R_sync R_mid d_ref : ℝ},
          0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col → 0 < d_ref →
          ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ d_ref ∧
            ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
              ∃ A_euc : RegA Euc4,
                (∀ q : attachingRegion,
                  A_euc.F (handleToEuc4 q.1) =
                    mk4 (ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1)) ∧
                (∀ q : attachingRegion,
                  A_euc.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                    H_loc α (mk4 (r_unell • tgReflX2D b_q q.1.1.1,
                      ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1))) ∧
                (∀ z ∈ Ann,
                  R_in ≤ ‖(pr4 (A_euc.F z)).2‖ ∧
                  ((‖(pr4 (A_euc.F z)).2‖ ≤ R_mid ∧
                    ‖(pr4 (A_euc.F z)).1 -
                      swP1MidJ_02D1_shearBump R_sync R_mid ‖(pr4 (A_euc.F z)).2‖ •
                        φ_cut α (snd4 (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                   (R_mid < ‖(pr4 (A_euc.F z)).2‖ ∧
                    ∃ w ∈ ball (0 : Euc4) r_H,
                      ‖(pr4 w).1‖ ≤ r_unell ∧ ‖(pr4 w).2‖ ≤ d_ref ∧
                      A_euc.F z = H_loc α w))) ∧
                (∀ z ∈ OAnn,
                  (‖(pr4 (A_euc.F z)).2‖ ≤ R_mid ∧
                    ‖(pr4 (A_euc.F z)).1 -
                      swP1MidJ_02D1_shearBump R_sync R_mid ‖(pr4 (A_euc.F z)).2‖ •
                        φ_cut α (snd4 (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                  (R_mid < ‖(pr4 (A_euc.F z)).2‖ ∧
                   ∃ w ∈ ball (0 : Euc4) r_H,
                     ‖(pr4 w).1‖ < r_unell ∧ ‖(pr4 w).2‖ < d_ref ∧
                     A_euc.F z = H_loc α w)) := by
  classical
  obtain ⟨S⟩ := swFinalInstC01_flat0_setup_and_surj hαH hrH hH_cd hH0
    (hH_bij 0 (mem_ball_self hαH) 0 (mem_ball_self hrH)) hTrans hFlat0
  have hαcut_le1 : S.α_cut ≤ S.α_1 := by linarith [S.hαcut_le_half1, S.hα1]
  refine ⟨S.α_cut, S.r_pole, S.R_col, S.r_unell, S.L_φ, S.L_αv, S.b_q, S.b_w_base, S.φ_cut,
    S.hαcut0, hαcut_le1.trans S.hα1_le, S.hrpole0, S.hRcol_eq, S.hrunell0, S.hrunell_lt, S.hLφ0, S.hLαv0,
    S.hφ0_zero, S.hLφ_bd, S.hLαv_bd, fun α hα => S.hφα_cd α (ball_subset_ball hαcut_le1 hα), S.hCore_graph, ?_⟩
  intro α hα flipW b_pole R_in R_sync R_mid d_ref hRin0 hR_is hR_sm hR_mc hdref0
  have hα_1 : α ∈ ball (0 : ℝ) S.α_1 := ball_subset_ball hαcut_le1 hα
  have hRcol0 : 0 < S.R_col := by rw [S.hRcol_eq]; linarith [S.hrpole0]
  obtain ⟨hOin_sub, hUin_open, ρ_tube, ρ_max, _, hρmax0, hρmax_le, hTube_mem, hUpper⟩ :=
    swFinalInstC01_upper_collar_and_unell hαH hrH hH_cd hH_bij hH_inj S hα hdref0 flipW b_pole
  refine ⟨ρ_max, hρmax0, hρmax_le, fun {ρ_w} hρ0 hρle => ?_⟩
  obtain ⟨hρ_tube, A_col, A_unell_sc, hAcol_in_eq, hSeam_cu, hAunell_out, hAcol_props,
    hAunell_snd_gt, hAunell_box, hAunell_open_Uin, hCol_disj_Unell⟩ := hUpper hρ0 hρle
  let b_eff : Bool := (flipW == b_pole)
  obtain ⟨A_vert, hAv_in, hAv_out, hAv_bd⟩ := swP1MidJ_02D1_vert_rot_annulus hRin0 hR_is hρ0 flipW b_pole
  obtain ⟨A_shear, A_climb, hAs_in, hAs_out, hAs_bd, hAcl_in, hAcl_out, hAcl_bd⟩ :=
    swP1MidJ_02D1_shared_shear_and_climb_annuli (S.hφα_cd α hα_1) (S.S_u α) (S.hSu_inv α hα_1)
      (hRin0.trans hR_is) hR_sm hR_mc hρ0 b_eff
  have hσ_eq0 : ∀ s : ℝ, 0 ≤ s → s ≤ R_sync + (R_mid - R_sync) / 4 →
      swP1MidJ_02D1_shearBump R_sync R_mid s = 0 := fun s hs0 hsle => by
    unfold swP1MidJ_02D1_shearBump
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hs0, hsle, hRin0, hR_is, hR_sm]) (by nlinarith [hRin0, hR_is, hR_sm]))
  have hσ_eq1 : ∀ s : ℝ, R_sync + 3 * (R_mid - R_sync) / 4 ≤ s →
      swP1MidJ_02D1_shearBump R_sync R_mid s = 1 := fun s hsge => by
    unfold swP1MidJ_02D1_shearBump
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith [hRin0, hR_is, hR_sm])).mpr (by nlinarith [hsge, hRin0, hR_is, hR_sm]))
  let V_vs : Set Euc4 := {z : Euc4 | ‖fst4 z‖ < 2 * ρ_w ∧ R_in < ‖snd4 z‖ ∧ ‖snd4 z‖ < R_sync + (R_mid - R_sync) / 4}
  obtain ⟨A_12, hA12_in, hA12_out, hA12_ann, hA12_open⟩ := cdx25B2_join_annuli (V := V_vs) A_vert A_shear
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
    (fun q => by rw [hAv_out q, hAs_in q])
    (disjoint_left.mpr fun _ ⟨z₁, hz₁, h1⟩ ⟨z₂, hz₂, h2⟩ => by
      have hlt := (hAv_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁
      have hge := (hAs_bd z₂ hz₂).1; rw [h2, ← h1] at hge; linarith)
    (fun q => by
      rw [hAs_in q]; dsimp only [V_vs, Set.mem_ofPred_eq]
      exact ⟨by rw [swP1MidJ_02D2_fst_mk, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith [mem_closedBall_zero_iff.mp q.1.2.2, hρ0],
        by rw [swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R_sync), mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR_is,
        by rw [swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R_sync), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith⟩)
  have hA12_bd : ∀ z ∈ Ann, R_in ≤ ‖(pr4 (A_12.F z)).2‖ ∧ ‖(pr4 (A_12.F z)).2‖ ≤ R_mid ∧
      ‖(pr4 (A_12.F z)).1 - swP1MidJ_02D1_shearBump R_sync R_mid ‖(pr4 (A_12.F z)).2‖ • S.φ_cut α (snd4 (A_12.F z))‖ ≤ 2 * ρ_w := fun z hz => by
    rcases hA12_ann ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; obtain ⟨h1, h2, _, _, h3⟩ := hAv_bd w hw
      rw [hσ_eq0 _ (norm_nonneg _) (by linarith), zero_smul, sub_zero]; exact ⟨h1, by linarith, by linarith⟩
    · have hV1 : ‖(pr4 (A_12.F z)).1‖ < 2 * ρ_w := hV.1
      have hV2 : R_in < ‖(pr4 (A_12.F z)).2‖ := hV.2.1
      have hV3 : ‖(pr4 (A_12.F z)).2‖ < R_sync + (R_mid - R_sync) / 4 := hV.2.2
      rw [hσ_eq0 _ (norm_nonneg _) hV3.le, zero_smul, sub_zero]; exact ⟨hV2.le, by linarith, hV1.le⟩
    · rw [← hEq]; obtain ⟨h1, h2, _, _, h3⟩ := hAs_bd w hw; exact ⟨by linarith, h2, by linarith⟩
  have hA12_open_lt : ∀ z ∈ OAnn, ‖(pr4 (A_12.F z)).2‖ < R_mid := fun z hz => by
    rcases hA12_open ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; exact (hAv_bd w hw).2.1.trans_lt hR_sm
    · have hV3 : ‖(pr4 (A_12.F z)).2‖ < R_sync + (R_mid - R_sync) / 4 := hV.2.2; linarith
    · rw [← hEq]; exact (hAs_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩).2.2.1 hw
  let U_inner : Set Euc4 := H_loc α '' {w : Euc4 | ‖(pr4 w).1‖ < S.r_unell ∧ ‖(pr4 w).2‖ < min d_ref (r_H / 4)}
  let V_cc : Set Euc4 := U_inner ∩ {z : Euc4 | R_mid < ‖snd4 z‖ ∧ ‖snd4 z‖ < (63.5 / 64 : ℝ) * S.r_pole}
  obtain ⟨A_34, hA34_in, hA34_out, hA34_ann, hA34_open⟩ := cdx25B2_join_annuli (V := V_cc) A_climb A_col
    (hUin_open.inter ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
    (fun q => by rw [hAcl_out q, hAcol_in_eq q])
    (disjoint_left.mpr fun _ ⟨z₁, hz₁, h1⟩ ⟨z₂, hz₂, h2⟩ => by
      have hlt := (hAcl_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁
      have hge := (hAcol_props z₂ hz₂).1; rw [h2, ← h1] at hge; linarith)
    (fun q => ⟨(hAcol_props _ (by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q)).2,
      by rw [hAcol_in_eq q, S.hSu_inv α hα_1, swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg hRcol0.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR_mc,
      by rw [hAcol_in_eq q, S.hSu_inv α hα_1, swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg hRcol0.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]; rw [S.hRcol_eq]; linarith [S.hrpole0]⟩)
  have hAcl_Uin : ∀ z ∈ Ann, A_climb.F z ∈ U_inner := fun z hz => by
    obtain ⟨_, h2, _, _, h3⟩ := hAcl_bd z hz
    have hEq : A_climb.F z = (S.S_u α).toEquiv.symm (mk4 ((pr4 ((S.S_u α).toEquiv (A_climb.F z))).1, (pr4 (A_climb.F z)).2)) := by
      refine ((S.S_u α).toEquiv.symm_apply_eq.mpr (Eq.symm ?_)).symm
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((S.S_u α).toEquiv (A_climb.F z))]; congr 1
      exact Prod.ext rfl (by change snd4 ((S.S_u α).toEquiv (A_climb.F z)) = _; rw [S.hSu_to α hα_1, swP1MidJ_02D2_snd_mk]; rfl)
    rw [hEq]; exact hTube_mem _ _ (by linarith [(le_max_right (S.C_bd * ρ_w) (2 * ρ_w)).trans_lt hρ_tube]) (h2.trans (by rw [S.hRcol_eq]; linarith [S.hrpole0]))
  have hA34_props : ∀ z ∈ Ann, R_mid ≤ ‖(pr4 (A_34.F z)).2‖ ∧ A_34.F z ∈ U_inner ∧
      (‖(pr4 (A_34.F z)).2‖ ≤ R_mid → ‖(pr4 (A_34.F z)).1 - S.φ_cut α (snd4 (A_34.F z))‖ ≤ 2 * ρ_w) := fun z hz => by
    rcases hA34_ann ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; refine ⟨(hAcl_bd w hw).1, hAcl_Uin w hw, fun _ => ?_⟩
      have h3 := (hAcl_bd w hw).2.2.2.2; rw [S.hSu_to α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4] at h3
      change ‖(pr4 (A_climb.F w)).1 - S.φ_cut α (snd4 (A_climb.F w))‖ ≤ ρ_w at h3; linarith
    · have hV2 : R_mid < ‖(pr4 (A_34.F z)).2‖ := hV.2.1
      exact ⟨hV2.le, hV.1, fun hle => absurd hV2 (not_lt.mpr hle)⟩
    · rw [← hEq]; exact ⟨hR_mc.le.trans (hAcol_props w hw).1, (hAcol_props w hw).2, fun hle => by linarith [(hAcol_props w hw).1]⟩
  have hSeam345 : ∀ q : attachingRegion, A_34.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_unell_sc.F (handleToEuc4 q.1) :=
    fun q => (hA34_out q).trans (hSeam_cu q)
  let V_cu : Set Euc4 := U_inner ∩ {z : Euc4 | R_mid < ‖snd4 z‖}
  obtain ⟨A_345, hA345_in, hA345_out, hA345_ann, hA345_open⟩ := cdx25B2_join_annuli (V := V_cu) A_34 A_unell_sc
    (hUin_open.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) hSeam345
    (disjoint_left.mpr fun x hx ⟨z₂, hz₂, h2⟩ => by
      have hgt := hAunell_snd_gt z₂ hz₂
      rcases hA34_open hx with (⟨w, hw, hEq⟩ | hV) | hx_col
      · have := (hAcl_bd w hw).2.1; rw [hEq, ← h2] at this; rw [S.hRcol_eq] at this; linarith [S.hrpole0]
      · have hV2 : ‖(pr4 x).2‖ < (63.5 / 64 : ℝ) * S.r_pole := hV.2.2; rw [← h2] at hV2; linarith
      · exact disjoint_left.mp hCol_disj_Unell hx_col ⟨z₂, hz₂, h2⟩)
    (fun q => ⟨by rw [← hSeam345 q]; exact (hA34_props _ (cdx25B2_param_mem (by norm_num) le_rfl q)).2.1,
      by change R_mid < ‖(pr4 (A_unell_sc.F (handleToEuc4 q.1))).2‖
         have hmem : handleToEuc4 q.1 ∈ Ann := by simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
         have hgt := hAunell_snd_gt (handleToEuc4 q.1) hmem
         rw [S.hRcol_eq] at hR_mc; linarith [S.hrpole0, hgt]⟩)
  have hA345_snd : ∀ z ∈ Ann, R_mid ≤ ‖(pr4 (A_345.F z)).2‖ ∧
      (‖(pr4 (A_345.F z)).2‖ ≤ R_mid → ‖(pr4 (A_345.F z)).1 - S.φ_cut α (snd4 (A_345.F z))‖ ≤ 2 * ρ_w) := fun z hz => by
    rcases hA345_ann ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; exact ⟨(hA34_props w hw).1, (hA34_props w hw).2.2⟩
    · have hV2 : R_mid < ‖(pr4 (A_345.F z)).2‖ := hV.2; exact ⟨hV2.le, fun hle => absurd hV2 (not_lt.mpr hle)⟩
    · rw [← hEq]; have := hAunell_snd_gt w hw; rw [S.hRcol_eq] at hR_mc; exact ⟨by linarith [S.hrpole0], fun hle => by linarith [S.hrpole0]⟩
  have hA345_box : ∀ z ∈ Ann, ∃ w ∈ ball (0 : Euc4) r_H, ‖(pr4 w).1‖ ≤ S.r_unell ∧ ‖(pr4 w).2‖ ≤ d_ref ∧ A_345.F z = H_loc α w := fun z hz => by
    rcases hA345_ann ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rcases (hA34_props u hu).2.1 with ⟨w, hw, hEw⟩; exact ⟨w, hOin_sub hw, hw.1.le, hw.2.le.trans (min_le_left _ _), hEq.symm.trans hEw.symm⟩
    · rcases hV.1 with ⟨w, hw, hEw⟩; exact ⟨w, hOin_sub hw, hw.1.le, hw.2.le.trans (min_le_left _ _), hEw.symm⟩
    · rcases hAunell_box u hu with ⟨w, hwb, hw1, hw2, hEw⟩; exact ⟨w, hwb, hw1, hw2, hEq.symm.trans hEw⟩
  have hA345_open_Uin : ∀ z ∈ OAnn, A_345.F z ∈ U_inner := fun z hz => by
    rcases hA345_open ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rw [← hEq]; exact (hA34_props u hu).2.1
    · exact hV.1
    · rw [← hEq]; exact hAunell_open_Uin u hu
  let V_sm : Set Euc4 := {z : Euc4 | ‖fst4 z - S.φ_cut α (snd4 z)‖ < 2 * ρ_w ∧ R_sync + 3 * (R_mid - R_sync) / 4 < ‖snd4 z‖ ∧ ‖snd4 z‖ < S.R_col}
  have hVsm_Uin : V_sm ⊆ U_inner := fun z hz => by
    have hEq : z = (S.S_u α).toEquiv.symm (mk4 (fst4 z - S.φ_cut α (snd4 z), snd4 z)) := by
      rw [S.hSu_inv α hα_1, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, sub_add_cancel]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [hEq]; exact hTube_mem _ _ (hz.1.trans ((le_max_right _ _).trans_lt hρ_tube)) (hz.2.2.le.trans (by rw [S.hRcol_eq]; linarith [S.hrpole0]))
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_ann, hAe_open⟩ := cdx25B2_join_annuli (V := V_sm) A_12 A_345
    ((isOpen_lt (euc4FstCLM.continuous.sub ((S.hφα_cd α hα_1).continuous.comp euc4SndCLM.continuous)).norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
    (fun q => by rw [hA12_out q, hAs_out q, hA345_in q, hA34_in q, hAcl_in q])
    (disjoint_left.mpr fun _ ⟨z₁, hz₁, h1⟩ ⟨z₂, hz₂, h2⟩ => by have hlt := hA12_open_lt z₁ hz₁; have hge := (hA345_snd z₂ hz₂).1; rw [h2, ← h1] at hge; linarith)
    (fun q => by
      rw [hA345_in q, hA34_in q, hAcl_in q, S.hSu_inv α hα_1]; dsimp only [V_sm, Set.mem_ofPred_eq]
      exact ⟨by rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith [mem_closedBall_zero_iff.mp q.1.2.2, hρ0],
        by rw [swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R_mid), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith,
        by rw [swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R_mid), mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR_mc⟩)
  refine ⟨A_euc, fun q => by rw [hAe_in q, hA12_in q, hAv_in q], fun q => by rw [hAe_out q, hA345_out q, hAunell_out q], ?_, ?_⟩
  · intro z hz; rcases hAe_ann ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rw [← hEq]; obtain ⟨h1, h2, h3⟩ := hA12_bd u hu; exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · have hV2 : R_sync + 3 * (R_mid - R_sync) / 4 < ‖(pr4 (A_euc.F z)).2‖ := hV.2.1
      refine ⟨by linarith, ?_⟩
      by_cases hle : ‖(pr4 (A_euc.F z)).2‖ ≤ R_mid
      · left; exact ⟨hle, by rw [hσ_eq1 _ hV2.le, one_smul]; exact hV.1.le⟩
      · right; push Not at hle; rcases hVsm_Uin hV with ⟨w, hw, hEw⟩
        exact ⟨hle, w, hOin_sub hw, hw.1.le, hw.2.le.trans (min_le_left _ _), hEw.symm⟩
    · rw [← hEq]; refine ⟨by linarith [(hA345_snd u hu).1], ?_⟩
      by_cases hle : ‖(pr4 (A_345.F u)).2‖ ≤ R_mid
      · left; exact ⟨hle, by rw [hσ_eq1 _ (by linarith [(hA345_snd u hu).1]), one_smul]; exact (hA345_snd u hu).2 hle⟩
      · right; push Not at hle; exact ⟨hle, hA345_box u hu⟩
  · intro z hz; rcases hAe_open ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rw [← hEq]; obtain ⟨_, h2, h3⟩ := hA12_bd u hu; exact Or.inl ⟨h2, h3⟩
    · have hV2 : R_sync + 3 * (R_mid - R_sync) / 4 < ‖(pr4 (A_euc.F z)).2‖ := hV.2.1
      by_cases hle : ‖(pr4 (A_euc.F z)).2‖ ≤ R_mid
      · left; exact ⟨hle, by rw [hσ_eq1 _ hV2.le, one_smul]; exact hV.1.le⟩
      · right; push Not at hle; rcases hVsm_Uin hV with ⟨w, hw, hEw⟩
        exact ⟨hle, w, hOin_sub hw, hw.1, hw.2.trans_le (min_le_left _ _), hEw.symm⟩
    · rw [← hEq]
      by_cases hle : ‖(pr4 (A_345.F u)).2‖ ≤ R_mid
      · left; exact ⟨hle, by rw [hσ_eq1 _ (by linarith [(hA345_snd u ⟨hu.1, hu.2.1.le, hu.2.2⟩).1]), one_smul]; exact (hA345_snd u ⟨hu.1, hu.2.1.le, hu.2.2⟩).2 hle⟩
      · right; push Not at hle; rcases hA345_open_Uin u hu with ⟨w, hw, hEw⟩
        exact ⟨hle, w, hOin_sub hw, hw.1, hw.2.trans_le (min_le_left _ _), hEw.symm⟩

end SwFinalInstC01C

#print axioms swFinalInstC01_param_euc_poleToUnell_flat0

end Poincare4DModern.Core
