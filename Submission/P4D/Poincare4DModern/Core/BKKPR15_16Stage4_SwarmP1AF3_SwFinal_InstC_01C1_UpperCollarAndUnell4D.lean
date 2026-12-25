/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01B_Flat0EucSetupAndSurj4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwFinal_InstC_01C1`: Upper Collar `A_col` & Un-Ellipse `A_unell_sc` Builder
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01C1_UpperCollarAndUnell4D`)

Slice 3A (`≤ 30 KB`) of `SwFinal_InstC_01`: given `SwFinalInstC01Flat0Setup`, constructs `ρ_max`,
the open inner neighborhood `U_inner`, and for each `0 < ρ_w ≤ ρ_max` the upper collar `A_col` and
un-ellipse annulus `A_unell_sc` with `Disjoint (A_col.F '' cdx25B_openAnnulus) (A_unell_sc.F '' cdx25B_annulus)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk swP1MidJ_02D2_norm_prod
  swP1MidJ_02D2_ball_prod_mem_nhds swP1MidJ_02D2_isOpen_image_euc4
  swP1MidJ_02D2_refl_comp_eq swP1MidJ_02D2_precomp_reflW from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D

section SwFinalInstC01C1
local notation "mk4" => euc2ProdToEuc4
local notation "pr4" => euc4ToEuc2Prod
local notation "fst4" => euc4FstCLM
local notation "snd4" => euc4SndCLM
local notation "Ann" => cdx25B_annulus
local notation "OAnn" => cdx25B_openAnnulus
local notation "RegA" => Cdx25B2RegularAnnulus

/-- Constructs `ρ_max`, `U_inner`, `A_col`, and `A_unell_sc` from `SwFinalInstC01Flat0Setup`. -/
theorem swFinalInstC01_upper_collar_and_unell
    {H_loc : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (_hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2) (ball (0 : ℝ) α_H ×ˢ ball (0 : Euc4) r_H))
    (hH_bij : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, Bijective (fderiv ℝ (H_loc α) z))
    (hH_inj : ∀ α ∈ ball (0 : ℝ) α_H, InjOn (H_loc α) (ball (0 : Euc4) r_H))
    (S : SwFinalInstC01Flat0Setup H_loc α_H r_H)
    {α d_ref : ℝ} (hα : α ∈ ball (0 : ℝ) S.α_cut) (hdref0 : 0 < d_ref) (flipW b_pole : Bool) :
    let d_eff : ℝ := min d_ref (r_H / 4)
    let O_in : Set Euc4 := {w : Euc4 | ‖(pr4 w).1‖ < S.r_unell ∧ ‖(pr4 w).2‖ < d_eff}
    let U_inner : Set Euc4 := H_loc α '' O_in
    let b_eff : Bool := (flipW == b_pole)
    O_in ⊆ ball (0 : Euc4) r_H ∧ IsOpen U_inner ∧
    ∃ (ρ_tube ρ_max : ℝ), 0 < ρ_tube ∧ 0 < ρ_max ∧ ρ_max ≤ d_ref ∧
      (∀ u v : Euc 2, ‖u‖ < ρ_tube → ‖v‖ ≤ (63.25 / 64 : ℝ) * S.r_pole →
        (S.S_u α).toEquiv.symm (mk4 (u, v)) ∈ U_inner) ∧
      ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
        max (S.C_bd * ρ_w) (2 * ρ_w) < ρ_tube ∧
        ∃ A_col A_unell_sc : RegA Euc4,
          (∀ q : attachingRegion,
            A_col.F (handleToEuc4 q.1) = (S.S_u α).toEquiv.symm (mk4 (ρ_w • tgReflX2D b_eff q.1.2.1, S.R_col • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A_col.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_unell_sc.F (handleToEuc4 q.1)) ∧
          (∀ q : attachingRegion,
            A_unell_sc.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_loc α (mk4 (S.r_unell • tgReflX2D S.b_q q.1.1.1,
                ρ_w • tgReflX2D (S.b_w_base == b_eff) q.1.2.1))) ∧
          (∀ z ∈ Ann, S.R_col ≤ ‖(pr4 (A_col.F z)).2‖ ∧ A_col.F z ∈ U_inner) ∧
          (∀ z ∈ Ann, (63.5 / 64 : ℝ) * S.r_pole < ‖(pr4 (A_unell_sc.F z)).2‖) ∧
          (∀ z ∈ Ann, ∃ w ∈ ball (0 : Euc4) r_H, ‖(pr4 w).1‖ ≤ S.r_unell ∧ ‖(pr4 w).2‖ ≤ d_ref ∧ A_unell_sc.F z = H_loc α w) ∧
          (∀ z ∈ OAnn, A_unell_sc.F z ∈ U_inner) ∧
          Disjoint (A_col.F '' OAnn) (A_unell_sc.F '' Ann) := by
  classical
  intro d_eff O_in U_inner b_eff
  have hαcut_le1 : S.α_cut ≤ S.α_1 := by linarith [S.hαcut_le_half1, S.hα1]
  have hα_1 : α ∈ ball (0 : ℝ) S.α_1 := ball_subset_ball hαcut_le1 hα
  have hα_H : α ∈ ball (0 : ℝ) α_H := ball_subset_ball S.hα1_le hα_1
  have hdeff0 : 0 < d_eff := lt_min hdref0 (by positivity)
  have hOin_sub : O_in ⊆ ball (0 : Euc4) r_H := fun w hw => by
    rw [mem_ball_zero_iff]; have hpr := swP1MidJ_02D2_norm_prod (pr4 w).1 (pr4 w).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr
    linarith [hw.1, hw.2, S.hrunell_lt.trans_le (min_le_left _ _), min_le_right d_ref (r_H / 4)]
  have hHα_cd : ContDiffOn ℝ ∞ (H_loc α) (ball (0 : Euc4) r_H) := fun x hx =>
    ((hH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα_H hx)).comp x
      ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).contDiffWithinAt
  have hUin_open : IsOpen U_inner := swP1MidJ_02D2_isOpen_image_euc4 isOpen_ball
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
    hOin_sub hHα_cd (hH_bij α hα_H)
  have hKcore_sub : ∀ v : Euc 2, ‖v‖ ≤ (63.25 / 64 : ℝ) * S.r_pole → (S.S_u α).toEquiv.symm (mk4 (0, v)) ∈ U_inner := fun v hv => by
    obtain ⟨q, hq, hEq⟩ := S.hKcore_sub α hα v hv
    exact ⟨mk4 (q, 0), ⟨by rwa [euc4ToEuc2Prod_euc2ProdToEuc4], by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hdeff0⟩, hEq.symm⟩
  obtain ⟨U_tube, V_tube, hUtube_open, _, h0_Utube, hK_Vtube, hUV_sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : Euc 2))) (isCompact_closedBall (0 : Euc 2) ((63.25 / 64 : ℝ) * S.r_pole))
      (hUin_open.preimage ((S.S_u α).contDiff_invFun.continuous.comp euc2ProdToEuc4CLM.continuous))
      (fun p hp => by
        have hu : p.1 = 0 := mem_singleton_iff.mp hp.1
        change (S.S_u α).toEquiv.symm (mk4 (p.1, p.2)) ∈ U_inner
        rw [hu]; exact hKcore_sub p.2 (mem_closedBall_zero_iff.mp hp.2))
  obtain ⟨ρ_tube, hρtube0, hball_Utube⟩ := isOpen_iff.mp hUtube_open 0 (h0_Utube rfl)
  have hTube_mem : ∀ u v : Euc 2, ‖u‖ < ρ_tube → ‖v‖ ≤ (63.25 / 64 : ℝ) * S.r_pole →
      (S.S_u α).toEquiv.symm (mk4 (u, v)) ∈ U_inner :=
    fun u v hu hv => hUV_sub (a := (u, v)) ⟨hball_Utube (mem_ball_zero_iff.mpr hu), hK_Vtube (mem_closedBall_zero_iff.mpr hv)⟩
  obtain ⟨ρ_colmax, hρcolmax0, _, hColBuild⟩ := S.hIdCol_pole α hα
  let ρ_max : ℝ := min (min ρ_colmax (d_eff / 2)) (ρ_tube / (2 * (S.C_bd + 1)))
  refine ⟨hOin_sub, hUin_open, ρ_tube, ρ_max, hρtube0,
    lt_min (lt_min hρcolmax0 (half_pos hdeff0)) (div_pos hρtube0 (by linarith [S.hCbd0])),
    ((min_le_left _ _).trans (min_le_right _ _)).trans ((half_le_self hdeff0.le).trans (min_le_left _ _)),
    hTube_mem, fun {ρ_w} hρ0 hρle => ?_⟩
  have hρ_deff : ρ_w < d_eff := (hρle.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hdeff0)
  have hρ_tube : max (S.C_bd * ρ_w) (2 * ρ_w) < ρ_tube := by
    have h1 := (le_div_iff₀ (by linarith [S.hCbd0] : 0 < 2 * (S.C_bd + 1))).mp (hρle.trans (min_le_right _ _))
    exact max_lt (by nlinarith only [h1, hρ0, S.hCbd0]) (by nlinarith only [h1, hρ0, S.hCbd0])
  obtain ⟨hTail, A_col_raw, hAc_in, hAc_out, hAc_bd⟩ := hColBuild ρ_w hρ0 (hρle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  let ψ_sw : Euc4 → Euc4 := fun z => tgSwap4D.toEquiv ((S.S_sw α).toEquiv.symm z)
  have hti : ∀ x : Euc4, tgSwap4D.toEquiv (tgSwap4D.toEquiv x) = x := fun x => by
    change mk4 ((pr4 (mk4 _)).2, (pr4 (mk4 _)).1) = x
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hψsw_eq : ∀ z : Euc4, ψ_sw z = (S.S_u α).toEquiv.symm (tgSwap4D.toEquiv z) := fun z => by
    have h1 : (S.S_u α).toEquiv (ψ_sw z) = tgSwap4D.toEquiv z := by
      rw [S.hSu_conj α hα_1]; dsimp only [ψ_sw]; rw [hti, (S.S_sw α).toEquiv.apply_symm_apply]
    exact ((S.S_u α).toEquiv.symm_apply_eq.mpr h1.symm).symm
  have hψH : ∀ x : Euc4, ψ_sw (S.H_norm α x) = H_loc α (S.P_lin x) := fun x => by
    dsimp only [ψ_sw]; rw [S.hHnorm_eq, (S.S_sw α).toEquiv.symm_apply_apply]; exact hti (H_loc α (S.P_lin x))
  have hψsw_cd : ContDiff ℝ ∞ ψ_sw := tgSwap4D.contDiff_toFun.comp (S.S_sw α).contDiff_invFun
  have hψsw_bij : ∀ z : Euc4, Bijective (fderiv ℝ ψ_sw z) := fun z => by
    have hinv : ((S.S_sw α).toEquiv ∘ tgSwap4D.toEquiv) ∘ ψ_sw = id := funext fun x => by
      dsimp only [ψ_sw, Function.comp_apply]; rw [hti, (S.S_sw α).toEquiv.apply_symm_apply]; rfl
    have hc := (((S.S_sw α).contDiff_toFun.comp tgSwap4D.contDiff_toFun).differentiable (by simp) (ψ_sw z)).hasFDerivAt.comp z
      (hψsw_cd.differentiable (by simp) z).hasFDerivAt |>.unique (by rw [hinv]; exact hasFDerivAt_id z)
    have hinj : Injective (fderiv ℝ ψ_sw z) := fun a b hab => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (a - b)) hc
      simp only [ContinuousLinearMap.comp_apply, map_sub, hab, sub_self, ContinuousLinearMap.id_apply] at h1
      exact sub_eq_zero.mp h1.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A_col0 : RegA Euc4 := cdx25B2_postcomp_regular A_col_raw isOpen_univ hψsw_cd.contMDiff.contMDiffOn
    (fun z _ => by simpa [chartAt, Function.comp_def] using hψsw_bij z)
    (tgSwap4D.toEquiv.injective.comp (S.S_sw α).toEquiv.symm.injective).injOn (subset_univ _)
  obtain ⟨A_col, hAcol_eq, hAcol_ann, hAcol_open⟩ := swP1MidJ_02D2_precomp_reflW A_col0 b_eff
  let D_un : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((S.r_pole • fst4).prod ((ρ_w • tgReflX2D (S.b_w_base == b_eff)).comp snd4))
  have hDun_apply : ∀ x : Euc4, D_un x = mk4 (S.r_pole • fst4 x, ρ_w • tgReflX2D (S.b_w_base == b_eff) (snd4 x)) := fun _ => rfl
  have hDun_bij : Bijective D_un := by
    let D_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((S.r_pole⁻¹ • fst4).prod ((ρ_w⁻¹ • tgReflX2D (S.b_w_base == b_eff)).comp snd4))
    have hinj : Injective D_un := LeftInverse.injective (g := D_inv) fun x => by
      change mk4 (S.r_pole⁻¹ • fst4 (D_un x), ρ_w⁻¹ • tgReflX2D (S.b_w_base == b_eff) (snd4 (D_un x))) = x
      rw [hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_smul, tgReflX2D_invol, smul_smul, smul_smul,
        inv_mul_cancel₀ S.hrpole0.ne', inv_mul_cancel₀ hρ0.ne', one_smul, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A_un_dom : RegA Euc4 := cdx25B2_postcomp_regular S.A_unell isOpen_univ D_un.contDiff.contMDiff.contMDiffOn
    (fun _ _ => by simpa [chartAt, Function.comp_def, D_un.fderiv] using hDun_bij) hDun_bij.1.injOn (subset_univ _)
  have hAundom_sub : A_un_dom.F '' Ann ⊆ ball (0 : Euc4) r_H := by
    rintro _ ⟨z, hz, rfl⟩; rw [mem_ball_zero_iff]; change ‖D_un (S.A_unell.F z)‖ < r_H; rw [hDun_apply]
    have hpr := swP1MidJ_02D2_norm_prod (S.r_pole • fst4 (S.A_unell.F z)) (ρ_w • tgReflX2D (S.b_w_base == b_eff) (snd4 (S.A_unell.F z)))
    rw [norm_smul, Real.norm_of_nonneg S.hrpole0.le, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm] at hpr
    have h2 : ‖snd4 (S.A_unell.F z)‖ ≤ 1 := by change ‖(pr4 (S.A_unell.F z)).2‖ ≤ 1; rw [(S.hUn_bd z hz).2.2.2]; exact hz.2.2
    have h3 : S.R_round * S.r_pole < r_H / 2 := S.hrunell_eq ▸ S.hrunell_lt.trans_le (min_le_left _ _)
    nlinarith [hpr, (S.hUn_bd z hz).2.1, h2, h3, min_le_right d_ref (r_H / 4), S.hrpole0, hρ0, hρ_deff]
  let A_unell_sc : RegA Euc4 := cdx25B2_postcomp_regular A_un_dom isOpen_ball
    (contMDiffOn_iff_contDiffOn.mpr hHα_cd) (fun z hz => by simpa [chartAt, Function.comp_def] using hH_bij α hα_H z hz)
    (hH_inj α hα_H) hAundom_sub
  have hAunell_snd_gt : ∀ z ∈ Ann, (63.5 / 64 : ℝ) * S.r_pole < ‖(pr4 (A_unell_sc.F z)).2‖ := fun z hz => by
    let y_u : Euc 2 := S.eA (fst4 (S.A_unell.F z)); let w_u : Euc 2 := tgReflX2D b_eff (snd4 (S.A_unell.F z))
    have ht := hTail y_u w_u (S.hUn_bd z hz).1
      ((((S.eA : Euc 2 →L[ℝ] Euc 2).le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.hUn_bd z hz).2.1 (norm_nonneg _))).trans
        (by nlinarith [S.hRtail_ge, S.hR1]))
      (by dsimp only [w_u]; rw [tgReflX2D_norm]; change ‖(pr4 (S.A_unell.F z)).2‖ ≤ 1; rw [(S.hUn_bd z hz).2.2.2]; exact hz.2.2)
    have hPeq : S.P_lin (mk4 (S.r_pole • y_u, ρ_w • w_u)) = D_un (S.A_unell.F z) := by
      rw [S.hPlin_apply, hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_smul, map_smul]; congr 1
      exact Prod.ext (congrArg (S.r_pole • ·) (S.eA.symm_apply_apply _)) (by dsimp only [w_u]; rw [swP1MidJ_02D2_refl_comp_eq])
    have heq : (pr4 (S.H_norm α (mk4 (S.r_pole • y_u, ρ_w • w_u)))).1 = (pr4 (A_unell_sc.F z)).2 := by
      rw [S.hHnorm_eq, S.hSsw_to α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4, hPeq]
      change (pr4 (mk4 ((pr4 _).2, (pr4 _).1))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rwa [← heq]
  have hPlin_Oin : ∀ y w' : Euc 2, ‖y‖ ≤ S.r_pole → ‖w'‖ ≤ 1 → S.P_lin (mk4 (y, ρ_w • w')) ∈ O_in := fun y w' hy hw' => by
    rw [S.hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
    refine ⟨?_, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, map_smul, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith [hw', hρ0, hρ_deff]⟩
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; by_contra hge; push Not at hge
    have hgt := S.hA_gt_of_ge S.hrpole0 (S.eA.symm y) (by rw [S.hrunell_eq] at hge; linarith)
    rw [S.eA.apply_symm_apply y] at hgt; linarith
  have hAcol_props : ∀ z ∈ Ann, S.R_col ≤ ‖(pr4 (A_col.F z)).2‖ ∧ A_col.F z ∈ U_inner := fun z hz => by
    obtain ⟨z₀, hz₀, hEq⟩ := (hAcol_ann ▸ ⟨z, hz, rfl⟩ : A_col.F z ∈ A_col0.F '' Ann); rw [← hEq]
    obtain ⟨hlo, _, hbd2, hbr⟩ := hAc_bd z₀ hz₀
    have hfst : (pr4 (A_col0.F z₀)).2 = (pr4 (A_col_raw.F z₀)).1 := by
      change (pr4 (ψ_sw (A_col_raw.F z₀))).2 = _; rw [hψsw_eq, S.hSu_inv α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4]
      change (pr4 (mk4 ((pr4 _).2, (pr4 _).1))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨by rw [hfst]; exact hlo, ?_⟩
    by_cases h6325 : ‖(pr4 (A_col_raw.F z₀)).1‖ ≤ (63.25 / 64 : ℝ) * S.r_pole
    · change ψ_sw (A_col_raw.F z₀) ∈ U_inner; rw [hψsw_eq]
      exact hTube_mem _ _ (hbd2.trans_lt ((le_max_left _ _).trans_lt hρ_tube)) h6325
    · push Not at h6325
      by_cases h32 : ‖(pr4 z₀).1‖ < 3 / 2
      · rcases hbr ⟨hz₀.1, h32, hz₀.2.2⟩ with hlt | ⟨y, w', hy, hw', hEqH⟩
        · linarith
        · exact ⟨S.P_lin (mk4 (y, ρ_w • w')), hPlin_Oin y w' hy.le hw', by change H_loc α _ = ψ_sw (A_col_raw.F z₀); rw [hEqH, hψH]⟩
      · push Not at h32; have hn32 : ‖(pr4 z₀).1‖ = 3 / 2 := le_antisymm hz₀.2.1 h32
        let θ₀ : Euc 2 := (2 / 3 : ℝ) • (pr4 z₀).1
        have hθ0 : ‖θ₀‖ = 1 := by dsimp only [θ₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), hn32]; norm_num
        let q₀ : attachingRegion := ⟨(⟨θ₀, mem_closedBall_zero_iff.mpr hθ0.le⟩, ⟨(pr4 z₀).2, mem_closedBall_zero_iff.mpr hz₀.2.2⟩), mem_sphere_zero_iff_norm.mpr hθ0⟩
        have hz0_eq : z₀ = mk4 ((3 / 2 : ℝ) • q₀.1.1.1, q₀.1.2.1) := by
          change z₀ = mk4 ((3 / 2 : ℝ) • ((2 / 3 : ℝ) • (pr4 z₀).1), (pr4 z₀).2)
          rw [smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z₀).symm
        exact ⟨S.P_lin (mk4 (S.r_pole • q₀.1.1.1, ρ_w • q₀.1.2.1)),
          hPlin_Oin _ _ (by rw [norm_smul, Real.norm_of_nonneg S.hrpole0.le, mem_sphere_zero_iff_norm.mp q₀.2, mul_one]) (mem_closedBall_zero_iff.mp q₀.1.2.2),
          by change H_loc α _ = ψ_sw (A_col_raw.F z₀); rw [hz0_eq, hAc_out q₀, hψH]⟩
  have hCol_disj_Unell : Disjoint (A_col.F '' OAnn) (A_unell_sc.F '' Ann) := by
    rw [disjoint_left]; rintro x hx_c ⟨z₂, hz₂, rfl⟩
    rw [hAcol_open] at hx_c; rcases hx_c with ⟨z₁, hz₁, hEq⟩
    have hgt := hAunell_snd_gt z₂ hz₂
    rcases (hAc_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2 hz₁ with hlt | ⟨y, w', hy, hw', hEqH⟩
    · have hfst : (pr4 (A_col0.F z₁)).2 = (pr4 (A_col_raw.F z₁)).1 := by
        change (pr4 (ψ_sw (A_col_raw.F z₁))).2 = _; rw [hψsw_eq, S.hSu_inv α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4]
        change (pr4 (mk4 ((pr4 _).2, (pr4 _).1))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hEq, hfst] at hgt; linarith
    · have harg := hH_inj α hα_H (hOin_sub (hPlin_Oin y w' hy.le hw')) (hAundom_sub ⟨z₂, hz₂, rfl⟩) (by rw [← hψH, ← hEqH]; exact hEq)
      have hAeq := congrArg (fun z => S.eA (fst4 z)) harg
      rw [S.hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_fst_mk, S.eA.apply_symm_apply] at hAeq
      change y = S.eA (fst4 (D_un (S.A_unell.F z₂))) at hAeq
      rw [hDun_apply, swP1MidJ_02D2_fst_mk, map_smul] at hAeq
      have h1 : S.r_pole ≤ ‖y‖ := by rw [hAeq, norm_smul, Real.norm_of_nonneg S.hrpole0.le]; nlinarith [(S.hUn_bd z₂ hz₂).1, S.hrpole0]
      linarith
  refine ⟨hρ_tube, A_col, A_unell_sc, ?_, ?_, ?_, hAcol_props, hAunell_snd_gt, ?_, ?_, hCol_disj_Unell⟩
  · intro q; rw [hAcol_eq]
    let q' : attachingRegion := ⟨(q.1.1, ⟨tgReflX2D b_eff q.1.2.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have hq' : mk4 (fst4 (handleToEuc4 q.1), tgReflX2D b_eff (snd4 (handleToEuc4 q.1))) = handleToEuc4 q'.1 := by
      unfold handleToEuc4; rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
    change ψ_sw (A_col_raw.F _) = _; rw [hq', hAc_in q', hψsw_eq]
    change (S.S_u α).toEquiv.symm (mk4 ((pr4 (mk4 _)).2, (pr4 (mk4 _)).1)) = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro q; rw [hAcol_eq]
    let q' : attachingRegion := ⟨(q.1.1, ⟨tgReflX2D b_eff q.1.2.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have hq' : mk4 (fst4 (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)), tgReflX2D b_eff (snd4 (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) =
        mk4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
    change ψ_sw (A_col_raw.F _) = H_loc α (D_un (S.A_unell.F (handleToEuc4 q.1)))
    rw [hq', hAc_out q', hψH]; congr 1
    rw [S.hPlin_apply, hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_smul, map_smul]; congr 1
    have h2 := congrArg S.eA.symm (S.hUn_in q).1; rw [S.eA.symm_apply_apply] at h2
    exact Prod.ext (congrArg (S.r_pole • ·) h2.symm)
      (by rw [(S.hUn_in q).2]; exact congrArg (ρ_w • ·) (swP1MidJ_02D2_refl_comp_eq S.b_w_base b_eff q.1.2.1))
  · intro q; change H_loc α (D_un (S.A_unell.F (mk4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hDun_apply, S.hUn_out q, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, S.hrunell_eq, smul_smul, mul_comm]
  · intro z hz; refine ⟨D_un (S.A_unell.F z), hAundom_sub ⟨z, hz, rfl⟩, ?_, ?_, rfl⟩
    · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg S.hrpole0.le, S.hrunell_eq]
      nlinarith [(S.hUn_bd z hz).2.1, S.hrpole0]
    · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      have h2 : ‖snd4 (S.A_unell.F z)‖ ≤ 1 := by change ‖(pr4 (S.A_unell.F z)).2‖ ≤ 1; rw [(S.hUn_bd z hz).2.2.2]; exact hz.2.2
      nlinarith [h2, hρ0, hρ_deff, min_le_left d_ref (r_H / 4)]
  · intro z hz; refine ⟨D_un (S.A_unell.F z), ⟨?_, ?_⟩, rfl⟩
    · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg S.hrpole0.le, S.hrunell_eq]
      nlinarith [(S.hUn_bd z ⟨hz.1, hz.2.1.le, hz.2.2⟩).2.2.1 hz, S.hrpole0]
    · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      have h2 : ‖snd4 (S.A_unell.F z)‖ ≤ 1 := by change ‖(pr4 (S.A_unell.F z)).2‖ ≤ 1; rw [(S.hUn_bd z ⟨hz.1, hz.2.1.le, hz.2.2⟩).2.2.2]; exact hz.2.2
      nlinarith [h2, hρ0, hρ_deff]

end SwFinalInstC01C1

#print axioms swFinalInstC01_upper_collar_and_unell

end Poincare4DModern.Core
