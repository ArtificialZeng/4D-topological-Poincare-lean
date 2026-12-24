/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A2_PureShearGerm4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Positive-Genus Link B Engine (`SwPosGenus_04A`): 3-Piece Euclidean Transverse Pole-to-Donor Splice
(`BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A_TransversePoleToDonorEuc4D`)

Compact (`≤22 KB`) Euclidean assembly of `SwPosGenus_04A1` + `SwPosGenus_04A2`:
joins Piece 1 (`swPosGenus04A1_pureShear_bridge_euc`), Piece 2 (`swPosGenus04A1_idA_radial_collar_euc`,
zero `exp(-M)` shrinkage), and Piece 3 (`swPosGenus04A1_gl2_unellipse_annulus_euc`) via
`cdx25B2_join_annuli` into ONE `A_pole : Cdx25B2RegularAnnulus Euc4` bridging
`(ρ_pole • tgReflY2D b_w ξ, R_lo • θ)` (`s = 1`) directly onto
`H_loc (r_1 • tgReflX2D b_q θ, ρ_w • ξ)` (`s = 3/2`, unreflected `ξ`!) strictly above `R_floor`,
inside `ball 0 δ_pole`, and with `A_pole.F '' cdx25B_openAnnulus` disjoint from the entire tail
`H_loc '' {r_1 ≤ ‖q‖ ≤ r_lin, ‖v‖ ≤ ρ_w}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-- **Full 3-Piece Euclidean Transverse Pole-to-Donor Splice (`swPosGenus04A_transverse_pole_to_donor_euc`)**. -/
theorem swPosGenus04A_transverse_pole_to_donor_euc
    {H_loc : Euc4 → Euc4} {r_H c_max : ℝ}
    (hrH : 0 < r_H) (hcmax : 0 < c_max)
    (hH_cd : ContDiffOn ℝ ∞ H_loc (Metric.ball (0 : Euc4) r_H))
    (hH0 : H_loc 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H_loc 0))
    (hH_inj : Set.InjOn H_loc (Metric.ball (0 : Euc4) r_H))
    (hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (b_q b_w : Bool) (r_lin : ℝ),
      0 < r_lin ∧ r_lin ≤ r_H / 2 ∧ r_lin ≤ c_max ∧
      ∀ {δ_pole : ℝ}, 0 < δ_pole →
        ∃ (r_pole r_1 ρ_pole_max ρ_w_max : ℝ),
          0 < r_pole ∧ 0 < r_1 ∧ r_1 < r_lin ∧ 0 < ρ_pole_max ∧ 0 < ρ_w_max ∧ ρ_w_max ≤ 1 ∧
          ∀ {R_lo ρ_pole ρ_w : ℝ},
        0 < R_lo → R_lo < (59 / 64 : ℝ) * r_pole →
        0 < ρ_pole → ρ_pole ≤ ρ_pole_max →
        0 < ρ_w → ρ_w ≤ ρ_w_max →
        ∃ A_pole : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            A_pole.F (handleToEuc4 q.1) =
              euc2ProdToEuc4 (ρ_pole • tgReflY2D b_w q.1.2.1, R_lo • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A_pole.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_loc (euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • q.1.2.1))) ∧
          (∀ z ∈ cdx25B_annulus, R_lo ≤ ‖(euc4ToEuc2Prod (A_pole.F z)).2‖) ∧
          (∀ q : attachingRegion,
            (63.5 / 64 : ℝ) * r_pole <
              ‖(euc4ToEuc2Prod (A_pole.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))).2‖) ∧
          A_pole.F '' cdx25B_annulus ⊆ Metric.ball (0 : Euc4) δ_pole ∧
          Disjoint (A_pole.F '' cdx25B_openAnnulus)
            (H_loc '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ r_lin ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_w}) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let A : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp ι₁)
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hTrans.1) (LinearMap.range_eq_top.mpr hTrans.2)
  obtain ⟨φ_ext, b_w, r_H'', hφ_cd, hφ0, hrH''0, _, hHref_cd, hHref0, hHref_flat, hHref_id, hHref_detC⟩ :=
    swPosGenus04A_pureShear_straighten_germ hrH hH_cd hH0 hH_bij hTrans
  let H_ref : Euc4 → Euc4 := fun z =>
    tgSwap4D.toEquiv (sw04APureShear φ_ext
      (H_loc (euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w (euc4SndCLM z)))))
  obtain ⟨b_q, R_round, A_unell, hR1, hUn_in, hUn_out, hUn_bd⟩ :=
    swPosGenus04A1_gl2_unellipse_annulus_euc A hTrans
  have hA_gt_of_ge : ∀ {r : ℝ}, 0 < r → ∀ q : Euc 2, r * R_round ≤ ‖q‖ → r < ‖A q‖ := fun {r} hr0 q hq => by
    have hqn : 0 < ‖q‖ := lt_of_lt_of_le (mul_pos hr0 (by linarith)) hq
    let θ : Euc 2 := tgReflX2D b_q (‖q‖⁻¹ • q)
    have hθ1 : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le),
        inv_mul_cancel₀ hqn.ne']
    let q_ar : attachingRegion :=
      ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ1.le⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
        mem_sphere_zero_iff_norm.mpr hθ1⟩
    let z32 : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • θ, 0)
    have hz32_ann : z32 ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [z32, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hθ1] ; norm_num
    have hz32_gt : 1 < ‖(euc4ToEuc2Prod z32).1‖ := by
      simp [z32, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hθ1]; norm_num
    have hgt1 : 1 < ‖A (euc4FstCLM (A_unell.F z32))‖ := (hUn_bd z32 hz32_ann).2.1 hz32_gt
    have hout := hUn_out q_ar
    change A_unell.F z32 = euc2ProdToEuc4 (R_round • tgReflX2D b_q θ, 0) at hout
    have hfst : euc4FstCLM (A_unell.F z32) = (R_round * ‖q‖⁻¹) • q := by
      change (euc4ToEuc2Prod (A_unell.F z32)).1 = _
      rw [hout, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [θ]; rw [tgReflX2D_invol, smul_smul]
    rw [hfst, map_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqn.le))] at hgt1
    have h1 : ‖q‖ < R_round * ‖A q‖ := by
      have hmul := mul_lt_mul_of_pos_right hgt1 hqn
      have hrhs : R_round * ‖q‖⁻¹ * ‖A q‖ * ‖q‖ = R_round * ‖A q‖ := by field_simp [hqn.ne']
      linarith
    nlinarith
  let R_tail : ℝ := max 2 ((‖A‖ + 1) * R_round + 2)
  obtain ⟨C_bd, r_max, hCbd0, hrmax0, hIdCol⟩ :=
    swPosGenus04A1_idA_radial_collar_euc hrH''0 hHref_cd hHref0 hHref_flat hHref_id hHref_detC (le_max_left _ _)
  obtain ⟨r_fd, r_lin, M_v, _, hrlin0, hrlin_fd, hrlin_H4, hrlin_c, hMv0, hH_bij_fd, hH_tail_snd⟩ :=
    swPosGenus04A_tail_linearization hrH hcmax hH_cd hH0 hH_bij hTrans
  refine ⟨b_q, b_w, r_lin, hrlin0, by linarith, hrlin_c, ?_⟩
  intro δ_pole hδp
  obtain ⟨δ_φ, hδφ0, hδφ⟩ := Metric.continuousAt_iff.mp hφ_cd.continuous.continuousAt (δ_pole / 4) (by positivity)
  have hH_cont0 : ContinuousAt H_loc 0 :=
    hH_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))
  obtain ⟨δ_H, hδH0, hδH⟩ := Metric.continuousAt_iff.mp hH_cont0 δ_pole hδp
  let r_pole : ℝ := min r_max (min (r_lin / (2 * R_round))
    (min (δ_φ / (2 * (C_bd + 1))) (min (δ_pole / (4 * (C_bd + 1)))
      (min (δ_H / (4 * R_round)) (r_H / (4 * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + R_round + 1)))))))
  have hrp0 : 0 < r_pole :=
    lt_min hrmax0 (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))))
  let r_1 : ℝ := r_pole * R_round
  have hr1_pos : 0 < r_1 := mul_pos hrp0 (by linarith)
  have hr1_lt_rlin : r_1 < r_lin := by
    have h1 : r_pole ≤ r_lin / (2 * R_round) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * R_round)).mp h1
    dsimp only [r_1]; linarith
  have hCrp_δφ : C_bd * r_pole < δ_φ ∧ r_pole < δ_φ := by
    have h1 : r_pole ≤ δ_φ / (2 * (C_bd + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (C_bd + 1))).mp h1
    exact ⟨by nlinarith, by nlinarith⟩
  have hCrp_δp : C_bd * r_pole < δ_pole / 4 ∧ r_pole < δ_pole / 4 := by
    have h1 : r_pole ≤ δ_pole / (4 * (C_bd + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (C_bd + 1))).mp h1
    exact ⟨by nlinarith, by nlinarith⟩
  have hr1_δH : r_1 < δ_H / 2 := by
    have h1 : r_pole ≤ δ_H / (4 * R_round) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * R_round)).mp h1
    dsimp only [r_1]; linarith
  have hrp_eA_H : r_pole * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + R_round + 1) ≤ r_H / 4 := by
    have h1 : r_pole ≤ r_H / (4 * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + R_round + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ + R_round + 1))).mp h1
    linarith
  obtain ⟨ρ_max, hρmax0, _, hCol_ρ⟩ := hIdCol r_pole hrp0 (min_le_left _ _)
  let ρ_pole_max : ℝ := min (δ_pole / 4) 1
  let ρ_w_max : ℝ := min ρ_max (min (r_pole / (1024 * M_v))
    (min (δ_pole / (4 * (C_bd + 1))) (min (δ_H / 2) (min r_lin 1))))
  have hρpmax0 : 0 < ρ_pole_max := lt_min (by positivity) zero_lt_one
  have hρwmax0 : 0 < ρ_w_max :=
    lt_min hρmax0 (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min hrlin0 zero_lt_one))))
  refine ⟨r_pole, r_1, ρ_pole_max, ρ_w_max,
    hrp0, hr1_pos, hr1_lt_rlin, hρpmax0, hρwmax0,
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))), ?_⟩
  intro R_lo ρ_pole ρ_w hRlo0 hRlo_col hρp0 hρp_le hρw0 hρw_le
  have hρw_rmax : ρ_w ≤ ρ_max := hρw_le.trans (min_le_left _ _)
  have hρw_Mv : M_v * ρ_w < (1 / 512 : ℝ) * r_pole := by
    have h1 : ρ_w ≤ r_pole / (1024 * M_v) := hρw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 1024 * M_v)).mp h1
    linarith
  have hCρw_δp : C_bd * ρ_w < δ_pole / 4 ∧ ρ_w < δ_pole / 4 := by
    have h1 : ρ_w ≤ δ_pole / (4 * (C_bd + 1)) :=
      hρw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (C_bd + 1))).mp h1
    exact ⟨by nlinarith, by nlinarith⟩
  have hρw_δH : ρ_w ≤ δ_H / 2 :=
    hρw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρw_rlin : ρ_w ≤ r_lin :=
    hρw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  let S_tail : Set Euc4 := {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ r_lin ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_w}
  let K_tail : Set Euc4 := H_loc '' S_tail
  have hStail_cpt : IsCompact S_tail := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := r_lin + ρ_w)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; linarith [sw04A_norm_le_add z, hz.2.1, hz.2.2])
  have hStail_ball : S_tail ⊆ Metric.ball (0 : Euc4) r_H := fun z hz =>
    mem_ball_zero_iff.mpr (by linarith [sw04A_norm_le_add z, hz.2.1, hz.2.2, hrlin_H4, hρw_rlin])
  have hKtail_cl : IsClosed K_tail :=
    (hStail_cpt.image_of_continuousOn (hH_cd.continuousOn.mono hStail_ball)).isClosed
  have hKtail_snd_gt : ∀ z ∈ S_tail, (63.5 / 64 : ℝ) * r_pole < ‖(euc4ToEuc2Prod (H_loc z)).2‖ ∧
      r_pole < ‖A (euc4FstCLM z)‖ := fun z hz => by
    have hAgt : r_pole < ‖A (euc4FstCLM z)‖ := hA_gt_of_ge hrp0 _ hz.1
    have herr := hH_tail_snd (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hz.2.1 (hz.2.2.trans hρw_rlin)
    rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] at herr
    change ‖(euc4ToEuc2Prod (H_loc z)).2 - A (euc4FstCLM z)‖ ≤
      (1 / 512 : ℝ) * ‖A (euc4FstCLM z)‖ + M_v * ‖(euc4ToEuc2Prod z).2‖ at herr
    have hrev := norm_sub_norm_le (A (euc4FstCLM z)) (euc4ToEuc2Prod (H_loc z)).2
    rw [norm_sub_rev] at hrev
    have hMv_le : M_v * ‖(euc4ToEuc2Prod z).2‖ ≤ M_v * ρ_w := mul_le_mul_of_nonneg_left hz.2.2 hMv0.le
    exact ⟨by nlinarith, hAgt⟩
  -- Piece 1 (`A₁`): Pure-shear bridge `R_lo → (59/64) * r_pole`!
  obtain ⟨A₁, hA1_in, hA1_out, hA1_bd⟩ :=
    swPosGenus04A1_pureShear_bridge_euc φ_ext hφ_cd hRlo0 hRlo_col hρp0 hρw0 b_w
  -- Piece 2 (`A₂`): Identity-`A` radial collar `(59/64) * r_pole → H_loc (r_pole • eA.symm θ, ρ_w • ξ)`!
  obtain ⟨hTail, A_col0, hCol_in, hCol_out, hCol_bd⟩ := hCol_ρ ρ_w hρw0 hρw_rmax
  let A_colW := sw04A_precomp_reflW A_col0 b_w
  let Post2 : Euc4 → Euc4 := sw04APureShearInv φ_ext ∘ tgSwap4D.toEquiv
  have hPost2_cd : ContDiff ℝ ∞ Post2 := (sw04APureShearInv_contDiff hφ_cd).comp tgSwap4D.contDiff_toFun
  have hPost2_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Post2 z) := fun z => by
    rw [show Post2 = sw04APureShearInv φ_ext ∘ tgSwap4D.toEquiv from rfl,
      fderiv_comp z ((sw04APureShearInv_contDiff hφ_cd).differentiable (by simp) _)
        (tgSwap4D.contDiff_toFun.differentiable (by simp) z)]
    exact (sw04APureShearInv_fderiv_bij hφ_cd _).comp (tgSwap4D.bijective_fderiv z)
  have hPost2_inj : Function.Injective Post2 :=
    (Function.LeftInverse.injective (sw04APureShear_rightInv φ_ext)).comp tgSwap4D.toEquiv.injective
  let A₂ : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_colW isOpen_univ hPost2_cd.contMDiff.contMDiffOn
      (fun z _ => by rw [chartAt_self_eq]; exact hPost2_bij z) hPost2_inj.injOn (subset_univ _)
  have hPost2_snd : ∀ x : Euc4, (euc4ToEuc2Prod (Post2 x)).2 = (euc4ToEuc2Prod x).1 := fun x => by
    dsimp only [Post2, Function.comp_apply, sw04APureShearInv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact tgSwap4D_snd x
  have hPost2_fst : ∀ x : Euc4, (euc4ToEuc2Prod (Post2 x)).1 =
      (euc4ToEuc2Prod x).2 + φ_ext (euc4ToEuc2Prod x).1 := fun x => by
    dsimp only [Post2, Function.comp_apply, sw04APureShearInv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact congrArg₂ (· + φ_ext ·) (tgSwap4D_fst x) (tgSwap4D_snd x)
  have hPost2_Href : ∀ y ξ : Euc 2,
      Post2 (H_ref (euc2ProdToEuc4 (y, tgReflX2D b_w ξ))) = H_loc (euc2ProdToEuc4 (eA.symm y, ξ)) :=
    fun y ξ => by
      dsimp only [Post2, Function.comp_apply, H_ref]
      rw [tgSwap4D_invol, sw04APureShear_leftInv]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (y, tgReflX2D b_w ξ)) = y := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (y, tgReflX2D b_w ξ)) = tgReflX2D b_w ξ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, tgReflX2D_invol]
  have hA2_in : ∀ q : attachingRegion,
      A₂.F (handleToEuc4 q.1) = A₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) := fun q => by
    rw [hA1_out q]
    let qW : attachingRegion :=
      ⟨(q.1.1, ⟨tgReflX2D b_w q.1.2.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have h1 : A₂.F (handleToEuc4 q.1) = Post2 (A_col0.F (handleToEuc4 qW.1)) := by
      change Post2 (A_col0.F (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1,
        tgReflX2D b_w (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).2))) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [h1, hCol_in qW]
    dsimp only [Post2, Function.comp_apply, sw04APureShearInv, qW]
    rw [tgSwap4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4, add_comm]
  have hA2_out : ∀ q : attachingRegion,
      A₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H_loc (euc2ProdToEuc4 (r_pole • eA.symm q.1.1.1, ρ_w • q.1.2.1)) := fun q => by
    let qW : attachingRegion :=
      ⟨(q.1.1, ⟨tgReflX2D b_w q.1.2.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have h1 : A₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        Post2 (A_col0.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • qW.1.1.1, qW.1.2.1))) := by
      change Post2 (A_col0.F (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        tgReflX2D b_w (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2))) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, hCol_out qW]
    have h2 : euc2ProdToEuc4 (r_pole • q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1) =
        euc2ProdToEuc4 (r_pole • q.1.1.1, tgReflX2D b_w (ρ_w • q.1.2.1)) := by rw [map_smul]
    dsimp only [qW]; rw [h2, hPost2_Href, map_smul]
  have hA2_ball : A₂.F '' cdx25B_annulus ⊆ Metric.ball (0 : Euc4) δ_pole := by
    rintro _ ⟨z, hz, rfl⟩
    let zW : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D b_w (euc4ToEuc2Prod z).2)
    have hzW : zW ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [zW, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
      · exact hz.1
      · exact hz.2.1
      · exact hz.2.2
    obtain ⟨_, h1, h2, _⟩ := hCol_bd zW hzW
    have hEq : A₂.F z = Post2 (A_col0.F zW) := rfl
    rw [hEq, mem_ball_zero_iff]
    have hφ_lt : ‖φ_ext (euc4ToEuc2Prod (A_col0.F zW)).1‖ < δ_pole / 4 := by
      have := hδφ (mem_ball_zero_iff.mpr (h1.trans_lt hCrp_δφ.1)); rwa [hφ0, dist_zero_right] at this
    have hle1 := sw04A_norm_le_add (Post2 (A_col0.F zW))
    rw [hPost2_fst, hPost2_snd] at hle1
    have htri := norm_add_le (euc4ToEuc2Prod (A_col0.F zW)).2 (φ_ext (euc4ToEuc2Prod (A_col0.F zW)).1)
    linarith [hCrp_δp.1, hCρw_δp.1]
  have hA1_ball : A₁.F '' cdx25B_annulus ⊆ Metric.ball (0 : Euc4) δ_pole := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hw_le, _, hu_le⟩ := hA1_bd z hz
    have hφ_lt : ‖φ_ext (euc4SndCLM (A₁.F z))‖ < δ_pole / 4 := by
      have hball : euc4SndCLM (A₁.F z) ∈ Metric.ball (0 : Euc 2) δ_φ :=
        mem_ball_zero_iff.mpr (by change ‖(euc4ToEuc2Prod (A₁.F z)).2‖ < δ_φ; linarith [hCrp_δφ.2])
      have := hδφ hball
      rwa [hφ0, dist_zero_right] at this
    have hmax_lt : max ρ_pole ρ_w < δ_pole / 2 :=
      max_lt (by linarith [hρp_le.trans (min_le_left (δ_pole / 4) 1)]) (by linarith [hCρw_δp.2])
    rw [mem_ball_zero_iff]
    linarith [sw04A_norm_le_add (A₁.F z), hCrp_δp.2]
  -- Join `A₁` + `A₂` → `A₁₂`:
  let V₁₂ : Set Euc4 := {z : Euc4 | z ∈ Metric.ball (0 : Euc4) δ_pole ∧
    R_lo < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < (63.25 / 64 : ℝ) * r_pole}
  have hV12_open : IsOpen V₁₂ :=
    Metric.isOpen_ball.inter ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hDisj12 : Disjoint (A₁.F '' cdx25B_openAnnulus) (A₂.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hA1_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁
    let z₂W := euc2ProdToEuc4 ((euc4ToEuc2Prod z₂).1, tgReflX2D b_w (euc4ToEuc2Prod z₂).2)
    have hz₂W : z₂W ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [z₂W, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
      · exact hz₂.1
      · exact hz₂.2.1
      · exact hz₂.2.2
    have h2 := (hCol_bd z₂W hz₂W).1
    have h3 : (euc4ToEuc2Prod (A₂.F z₂)).2 = (euc4ToEuc2Prod (A_col0.F z₂W)).1 := hPost2_snd _
    rw [← hEq, h3] at h1; linarith
  have hHmem : ∀ q : attachingRegion, handleToEuc4 q.1 ∈ cdx25B_annulus := fun q =>
    ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2],
     by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
     by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff.mp q.1.2.2]⟩
  have hRoom12 : ∀ q : attachingRegion, A₂.F (handleToEuc4 q.1) ∈ V₁₂ := fun q => by
    refine ⟨hA2_ball ⟨handleToEuc4 q.1, hHmem q, rfl⟩, ?_, ?_⟩ <;>
    · rw [hA2_in q, hA1_out q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      linarith
  obtain ⟨A₁₂, hA12_in, hA12_out, hA12_sub, hA12_open⟩ :=
    cdx25B2_join_annuli A₁ A₂ hV12_open (fun q => (hA2_in q).symm) hDisj12 hRoom12
  -- Piece 3 (`A₃`): `H_loc ∘ D_{r_pole, ρ_w} ∘ A_unell`:
  let D3 : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r_pole • euc4FstCLM).prod (ρ_w • euc4SndCLM))
  let D3Inv : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r_pole⁻¹ • euc4FstCLM).prod (ρ_w⁻¹ • euc4SndCLM))
  have hD3_bij : Function.Bijective D3 :=
    ⟨Function.LeftInverse.injective (g := D3Inv) fun z => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      simp [D3, D3Inv, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, inv_mul_cancel₀ hrp0.ne', inv_mul_cancel₀ hρw0.ne'],
     Function.RightInverse.surjective (g := D3Inv) fun z => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      simp [D3, D3Inv, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        smul_smul, mul_inv_cancel₀ hrp0.ne', mul_inv_cancel₀ hρw0.ne']⟩
  let U3 : Set Euc4 := D3 ⁻¹' (Metric.ball (0 : Euc4) r_H ∩ Metric.ball (0 : Euc4) r_fd)
  have hU3_open : IsOpen U3 := (Metric.isOpen_ball.inter Metric.isOpen_ball).preimage D3.continuous
  have hUn_sub_U3 : A_unell.F '' cdx25B_annulus ⊆ U3 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, _, hq_le, _, hsnd⟩ := hUn_bd z hz
    have h1 := sw04A_norm_prod (r_pole • euc4FstCLM (A_unell.F z)) (ρ_w • euc4SndCLM (A_unell.F z))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hrp0.le, Real.norm_of_nonneg hρw0.le] at h1
    have h2 : ‖euc4SndCLM (A_unell.F z)‖ ≤ 1 := by change ‖(euc4ToEuc2Prod (A_unell.F z)).2‖ ≤ 1; rw [hsnd]; exact hz.2.2
    have h3 : r_pole * ‖euc4FstCLM (A_unell.F z)‖ ≤ r_1 := mul_le_mul_of_nonneg_left hq_le hrp0.le
    have h4 : ρ_w * ‖euc4SndCLM (A_unell.F z)‖ ≤ ρ_w := mul_le_of_le_one_right hρw0.le h2
    have hD3_le : ‖D3 (A_unell.F z)‖ ≤ r_1 + ρ_w := by
      change ‖euc2ProdToEuc4 (r_pole • euc4FstCLM (A_unell.F z), ρ_w • euc4SndCLM (A_unell.F z))‖ ≤ _
      linarith
    exact ⟨mem_ball_zero_iff.mpr (by linarith [hr1_lt_rlin, hrlin_H4, hρw_rlin]),
      mem_ball_zero_iff.mpr (by linarith [hr1_lt_rlin, hrlin_fd, hρw_rlin])⟩
  let Post3 : Euc4 → Euc4 := H_loc ∘ D3
  have hPost3_cd : ContDiffOn ℝ ∞ Post3 U3 := hH_cd.comp D3.contDiff.contDiffOn (fun _ hz => hz.1)
  have hPost3_bij : ∀ z ∈ U3, Function.Bijective (fderiv ℝ Post3 z) := fun z hz => by
    have hdH := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz.1)).differentiableAt (by simp)
    rw [show Post3 = H_loc ∘ D3 from rfl, fderiv_comp z hdH D3.differentiableAt, D3.fderiv]
    exact (hH_bij_fd (D3 z) hz.2).comp hD3_bij
  have hPost3_inj : Set.InjOn Post3 U3 := fun z₁ hz₁ z₂ hz₂ hEq => hD3_bij.1 (hH_inj hz₁.1 hz₂.1 hEq)
  let A₃ : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_unell hU3_open (contMDiffOn_iff_contDiffOn.mpr hPost3_cd)
      (fun z hz => by rw [chartAt_self_eq]; exact hPost3_bij z hz) hPost3_inj hUn_sub_U3
  have hA3_in : ∀ q : attachingRegion,
      A₃.F (handleToEuc4 q.1) = A₁₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) := fun q => by
    rw [hA12_out q, hA2_out q]
    obtain ⟨h1, h2⟩ := hUn_in q
    have hfst : euc4FstCLM (A_unell.F (handleToEuc4 q.1)) = eA.symm q.1.1.1 := by
      have := congrArg eA.symm h1; rwa [show eA.symm (A _) = _ from eA.symm_apply_apply _] at this
    change H_loc (euc2ProdToEuc4 (r_pole • euc4FstCLM (A_unell.F (handleToEuc4 q.1)),
      ρ_w • euc4SndCLM (A_unell.F (handleToEuc4 q.1)))) = _
    rw [hfst, h2]
  have hA3_out : ∀ q : attachingRegion,
      A₃.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H_loc (euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • q.1.2.1)) := fun q => by
    change H_loc (D3 (A_unell.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hUn_out q]
    change H_loc (euc2ProdToEuc4 (r_pole • euc4FstCLM (euc2ProdToEuc4 (R_round • tgReflX2D b_q q.1.1.1, q.1.2.1)),
      ρ_w • euc4SndCLM (euc2ProdToEuc4 (R_round • tgReflX2D b_q q.1.1.1, q.1.2.1)))) = _
    rw [show euc4FstCLM (euc2ProdToEuc4 (R_round • tgReflX2D b_q q.1.1.1, q.1.2.1)) = R_round • tgReflX2D b_q q.1.1.1 by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
        show euc4SndCLM (euc2ProdToEuc4 (R_round • tgReflX2D b_q q.1.1.1, q.1.2.1)) = q.1.2.1 by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
        smul_smul]
  have hA3_props : ∀ z ∈ cdx25B_annulus,
      (63.5 / 64 : ℝ) * r_pole < ‖(euc4ToEuc2Prod (A₃.F z)).2‖ ∧
      A₃.F z ∈ Metric.ball (0 : Euc4) δ_pole ∧
      r_pole ≤ ‖A (euc4FstCLM (D3 (A_unell.F z)))‖ := fun z hz => by
    obtain ⟨hA1, _, hq_le, _, hsnd⟩ := hUn_bd z hz
    set q0 := euc4FstCLM (A_unell.F z); set ξ0 := (euc4ToEuc2Prod z).2
    have hD3_eq : D3 (A_unell.F z) = euc2ProdToEuc4 (r_pole • q0, ρ_w • ξ0) := by
      change euc2ProdToEuc4 (r_pole • q0, ρ_w • (euc4ToEuc2Prod (A_unell.F z)).2) = _; rw [hsnd]
    have hD3_ball : D3 (A_unell.F z) ∈ Metric.ball (0 : Euc4) δ_H := by
      rw [hD3_eq, mem_ball_zero_iff]
      have h1 := sw04A_norm_prod (r_pole • q0) (ρ_w • ξ0)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hrp0.le, Real.norm_of_nonneg hρw0.le] at h1
      have h2 : r_pole * ‖q0‖ ≤ r_1 := mul_le_mul_of_nonneg_left hq_le hrp0.le
      have h3 : ρ_w * ‖ξ0‖ ≤ ρ_w := mul_le_of_le_one_right hρw0.le hz.2.2
      linarith [hr1_δH, hρw_δH]
    have hA_le_tail : ‖A q0‖ ≤ R_tail := by
      have h1 := (ContinuousLinearMap.le_opNorm A q0).trans (mul_le_mul_of_nonneg_left hq_le (norm_nonneg A))
      have h2 : (‖A‖ + 1) * R_round + 2 ≤ R_tail := le_max_right _ _
      nlinarith [norm_nonneg A, hR1]
    have ht := hTail (A q0) (tgReflX2D b_w ξ0) hA1 hA_le_tail (by rw [tgReflX2D_norm]; exact hz.2.2)
    have hHref_eq : (euc4ToEuc2Prod (H_ref (euc2ProdToEuc4 (r_pole • A q0, ρ_w • tgReflX2D b_w ξ0)))).1 =
        (euc4ToEuc2Prod (A₃.F z)).2 := by
      change euc4FstCLM (tgSwap4D.toEquiv (sw04APureShear φ_ext _)) = _
      rw [tgSwap4D_fst]; change (euc4ToEuc2Prod (sw04APureShear φ_ext _)).2 = _
      dsimp only [sw04APureShear]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (r_pole • A q0, ρ_w • tgReflX2D b_w ξ0)) = r_pole • A q0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (r_pole • A q0, ρ_w • tgReflX2D b_w ξ0)) = ρ_w • tgReflX2D b_w ξ0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, map_smul, map_smul, tgReflX2D_invol, show eA.symm (A q0) = q0 from eA.symm_apply_apply q0]
      change (euc4ToEuc2Prod (H_loc (euc2ProdToEuc4 (r_pole • q0, ρ_w • ξ0)))).2 = (euc4ToEuc2Prod (H_loc (D3 (A_unell.F z)))).2
      rw [hD3_eq]
    have hAd3 : r_pole ≤ ‖A (euc4FstCLM (D3 (A_unell.F z)))‖ := by
      rw [hD3_eq]; change r_pole ≤ ‖A (euc4ToEuc2Prod (euc2ProdToEuc4 (r_pole • q0, ρ_w • ξ0))).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, map_smul, norm_smul, Real.norm_of_nonneg hrp0.le]; nlinarith
    have hB : A₃.F z ∈ Metric.ball (0 : Euc4) δ_pole := by
      change H_loc (D3 (A_unell.F z)) ∈ Metric.ball (0 : Euc4) δ_pole
      have := hδH hD3_ball; rw [hH0, dist_zero_right] at this; exact mem_ball_zero_iff.mpr this
    have hgt3 : (63.5 / 64 : ℝ) * r_pole < ‖(euc4ToEuc2Prod (A₃.F z)).2‖ := by
      rw [← hHref_eq]; exact ht.2
    exact ⟨hgt3, hB, hAd3⟩
  have hA12_class : ∀ x ∈ A₁₂.F '' cdx25B_annulus,
      x ∈ Metric.ball (0 : Euc4) δ_pole ∧
      R_lo ≤ ‖(euc4ToEuc2Prod x).2‖ ∧
      (‖(euc4ToEuc2Prod x).2‖ < (63.25 / 64 : ℝ) * r_pole ∨
        ∃ y ξ : Euc 2, ‖y‖ ≤ r_pole ∧ ‖ξ‖ ≤ 1 ∧ x = H_loc (euc2ProdToEuc4 (eA.symm y, ρ_w • ξ))) := by
    intro x hx
    rcases hA12_sub hx with (⟨z, hz, rfl⟩ | hV) | ⟨z, hz, rfl⟩
    · obtain ⟨hlo, hhi, _, _⟩ := hA1_bd z hz
      exact ⟨hA1_ball ⟨z, hz, rfl⟩, hlo, Or.inl (by linarith)⟩
    · exact ⟨hV.1, hV.2.1.le, Or.inl hV.2.2⟩
    · let zW := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D b_w (euc4ToEuc2Prod z).2)
      have hzW : zW ∈ cdx25B_annulus := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [zW, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
        · exact hz.1
        · exact hz.2.1
        · exact hz.2.2
      obtain ⟨hge, _, _, hsp⟩ := hCol_bd zW hzW
      have hSndEq : (euc4ToEuc2Prod (A₂.F z)).2 = (euc4ToEuc2Prod (A_col0.F zW)).1 := hPost2_snd _
      refine ⟨hA2_ball ⟨z, hz, rfl⟩, by rw [hSndEq]; linarith, ?_⟩
      by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
      · have hzWo : zW ∈ cdx25B_openAnnulus := by
          refine ⟨?_, ?_, ?_⟩ <;> simp only [zW, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
          · exact hz.1
          · exact hlt
          · exact hz.2.2
        rcases hsp hzWo with hlt' | ⟨y, hy, hEq⟩
        · exact Or.inl (hSndEq ▸ hlt')
        · refine Or.inr ⟨y, (euc4ToEuc2Prod z).2, hy.le, hz.2.2, ?_⟩
          change Post2 (A_col0.F zW) = _; rw [hEq]
          have hzw2 : (euc4ToEuc2Prod zW).2 = tgReflX2D b_w (euc4ToEuc2Prod z).2 := by
            simp [zW, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hzw2, ← map_smul]; exact hPost2_Href y (ρ_w • (euc4ToEuc2Prod z).2)
      · have heq32 : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm hz.2.1 (not_lt.mp hlt)
        let θ : Euc 2 := (3 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z).1
        have hθ1 : ‖θ‖ = 1 := by
          dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), heq32]; norm_num
        let q_ar : attachingRegion :=
          ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ1.le⟩, ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩),
            mem_sphere_zero_iff_norm.mpr hθ1⟩
        have hz_eq : z = euc2ProdToEuc4 ((3 / 2 : ℝ) • θ, (euc4ToEuc2Prod z).2) := by
          dsimp only [θ]; rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
        refine Or.inr ⟨r_pole • θ, (euc4ToEuc2Prod z).2, ?_, hz.2.2, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg hrp0.le, hθ1, mul_one]
        · conv_lhs => rw [hz_eq]
          rw [hA2_out q_ar]; dsimp only [q_ar, θ]; simp only [map_smul]
  have hDisj123 : Disjoint (A₁₂.F '' cdx25B_openAnnulus) (A₃.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro x hx12 ⟨z₃, hz₃, rfl⟩
    obtain ⟨hgt3, _, hAd3⟩ := hA3_props z₃ hz₃
    rcases hA12_open hx12 with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · have h1 := (hA1_bd z₁ hz₁).2.1; rw [hEq] at h1; linarith
    · linarith [hV.2.2]
    · let z₂W := euc2ProdToEuc4 ((euc4ToEuc2Prod z₂).1, tgReflX2D b_w (euc4ToEuc2Prod z₂).2)
      have hz₂Wa : z₂W ∈ cdx25B_annulus := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [z₂W, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
        · exact hz₂.1
        · exact hz₂.2.1.le
        · exact hz₂.2.2
      have hz₂Wo : z₂W ∈ cdx25B_openAnnulus := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [z₂W, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]
        · exact hz₂.1
        · exact hz₂.2.1
        · exact hz₂.2.2
      rcases (hCol_bd z₂W hz₂Wa).2.2.2 hz₂Wo with hlt' | ⟨y, hy, hEq2⟩
      · have hSndEq : (euc4ToEuc2Prod (A₂.F z₂)).2 = (euc4ToEuc2Prod (A_col0.F z₂W)).1 := hPost2_snd _
        rw [hEq] at hSndEq; rw [hSndEq] at hgt3; linarith
      · have hA2_eq : A₂.F z₂ = H_loc (euc2ProdToEuc4 (eA.symm y, ρ_w • (euc4ToEuc2Prod z₂).2)) := by
          change Post2 (A_col0.F z₂W) = _; rw [hEq2]
          have hzw2 : (euc4ToEuc2Prod z₂W).2 = tgReflX2D b_w (euc4ToEuc2Prod z₂).2 := by
            simp [z₂W, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hzw2, ← map_smul]; exact hPost2_Href y (ρ_w • (euc4ToEuc2Prod z₂).2)
        have hm1 : euc2ProdToEuc4 (eA.symm y, ρ_w • (euc4ToEuc2Prod z₂).2) ∈ Metric.ball (0 : Euc4) r_H := by
          rw [mem_ball_zero_iff]
          have h1 := sw04A_norm_prod (eA.symm y) (ρ_w • (euc4ToEuc2Prod z₂).2)
          have h2 : ‖eA.symm y‖ ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * r_pole :=
            (eA.symm.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _))
          have h3 : ‖ρ_w • (euc4ToEuc2Prod z₂).2‖ ≤ ρ_w := by
            rw [norm_smul, Real.norm_of_nonneg hρw0.le]; exact mul_le_of_le_one_right hρw0.le hz₂.2.2
          have h4 : ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * r_pole ≤ r_H / 4 := by
            nlinarith [hrp_eA_H, hrp0, hR1, norm_nonneg (eA.symm : Euc 2 →L[ℝ] Euc 2)]
          linarith [hrlin_H4, hρw_rlin]
        have hm2 : D3 (A_unell.F z₃) ∈ Metric.ball (0 : Euc4) r_H := (hUn_sub_U3 ⟨z₃, hz₃, rfl⟩).1
        have harg := hH_inj hm1 hm2 (hA2_eq.symm.trans hEq)
        have hAeq := congrArg (fun u => ‖A (euc4FstCLM u)‖) harg
        change ‖A (euc4ToEuc2Prod (euc2ProdToEuc4 (eA.symm y, ρ_w • (euc4ToEuc2Prod z₂).2))).1‖ = _ at hAeq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, show A (eA.symm y) = y from eA.apply_symm_apply y] at hAeq
        linarith
  let V₂₃ : Set Euc4 := (Metric.ball (0 : Euc4) δ_pole ∩ {z : Euc4 | R_lo < ‖(euc4ToEuc2Prod z).2‖}) \ K_tail
  have hV23_open : IsOpen V₂₃ :=
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)).sdiff hKtail_cl
  have hRoom23 : ∀ q : attachingRegion, A₃.F (handleToEuc4 q.1) ∈ V₂₃ := fun q => by
    obtain ⟨hgt, hB, _⟩ := hA3_props (handleToEuc4 q.1) (hHmem q)
    refine ⟨⟨hB, by change R_lo < _; linarith⟩, ?_⟩
    rintro ⟨w, hw, hEq⟩
    have hm1 : w ∈ Metric.ball (0 : Euc4) r_H := hStail_ball hw
    have hm2 : euc2ProdToEuc4 (r_pole • eA.symm q.1.1.1, ρ_w • q.1.2.1) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have h1 := sw04A_norm_prod (r_pole • eA.symm q.1.1.1) (ρ_w • q.1.2.1)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hrp0.le, Real.norm_of_nonneg hρw0.le] at h1
      have h2 : ‖eA.symm q.1.1.1‖ ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ := by
        have := eA.symm.toContinuousLinearMap.le_opNorm q.1.1.1
        rwa [mem_sphere_zero_iff_norm.mp q.2, mul_one] at this
      have h3 : r_pole * ‖eA.symm q.1.1.1‖ ≤ r_H / 4 := by
        nlinarith [hrp_eA_H, hrp0, hR1, norm_nonneg (eA.symm : Euc 2 →L[ℝ] Euc 2)]
      have h4 : ρ_w * ‖q.1.2.1‖ ≤ ρ_w := mul_le_of_le_one_right hρw0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith [hrlin_H4, hρw_rlin]
    have h3eq : A₃.F (handleToEuc4 q.1) = H_loc (euc2ProdToEuc4 (r_pole • eA.symm q.1.1.1, ρ_w • q.1.2.1)) := by
      rw [hA3_in q, hA12_out q, hA2_out q]
    have harg := hH_inj hm1 hm2 (hEq.trans h3eq)
    have hAeq := congrArg (fun u => ‖A (euc4FstCLM u)‖) harg
    rw [show euc4FstCLM (euc2ProdToEuc4 (r_pole • eA.symm q.1.1.1, ρ_w • q.1.2.1)) = r_pole • eA.symm q.1.1.1 by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
      map_smul, show A (eA.symm q.1.1.1) = q.1.1.1 from eA.apply_symm_apply _,
      norm_smul, Real.norm_of_nonneg hrp0.le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at hAeq
    linarith [(hKtail_snd_gt w hw).2]
  obtain ⟨A_pole, hAp_in, hAp_out, hAp_sub, hAp_open⟩ :=
    cdx25B2_join_annuli A₁₂ A₃ hV23_open (fun q => (hA3_in q).symm) hDisj123 hRoom23
  refine ⟨A_pole, fun q => by rw [hAp_in q, hA12_in q, hA1_in q],
    fun q => by rw [hAp_out q, hA3_out q], ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hAp_sub ⟨z, hz, rfl⟩ with (h12 | hV) | ⟨z₃, hz₃, hEq⟩
    · exact (hA12_class _ h12).2.1
    · exact hV.1.2.le
    · rw [← hEq]; linarith [(hA3_props z₃ hz₃).1]
  · intro q
    rw [hAp_out q]
    have hz32 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        mem_sphere_zero_iff_norm.mp q.2, mem_closedBall_zero_iff.mp q.1.2.2] ; norm_num
    exact (hA3_props _ hz32).1
  · rintro _ ⟨z, hz, rfl⟩
    rcases hAp_sub ⟨z, hz, rfl⟩ with (h12 | hV) | ⟨z₃, hz₃, hEq⟩
    · exact (hA12_class _ h12).1
    · exact hV.1.1
    · rw [← hEq]; exact (hA3_props z₃ hz₃).2.1
  · rw [Set.disjoint_left]; rintro x hx ⟨w, hw, rfl⟩
    rcases hAp_open hx with (h12 | hV) | ⟨z₃, hz₃, hEq⟩
    · obtain ⟨hgt_w, hAgt_w⟩ := hKtail_snd_gt w hw
      rcases (hA12_class _ h12).2.2 with hlt_w | ⟨y, ξ, hy, hξ, hEq2⟩
      · linarith
      · have hm1 : euc2ProdToEuc4 (eA.symm y, ρ_w • ξ) ∈ Metric.ball (0 : Euc4) r_H := by
          rw [mem_ball_zero_iff]
          have h1 := sw04A_norm_prod (eA.symm y) (ρ_w • ξ)
          have h2 : ‖eA.symm y‖ ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * r_pole :=
            (eA.symm.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
          have h3 : ‖ρ_w • ξ‖ ≤ ρ_w := by rw [norm_smul, Real.norm_of_nonneg hρw0.le]; exact mul_le_of_le_one_right hρw0.le hξ
          have h4 : ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * r_pole ≤ r_H / 4 := by
            nlinarith [hrp_eA_H, hrp0, hR1, norm_nonneg (eA.symm : Euc 2 →L[ℝ] Euc 2)]
          linarith [hrlin_H4, hρw_rlin]
        have harg := hH_inj (hStail_ball hw) hm1 hEq2
        have hAeq := congrArg (fun u => ‖A (euc4FstCLM u)‖) harg
        change _ = ‖A (euc4ToEuc2Prod (euc2ProdToEuc4 (eA.symm y, ρ_w • ξ))).1‖ at hAeq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, show A (eA.symm y) = y from eA.apply_symm_apply y] at hAeq
        linarith
    · exact hV.2 ⟨w, hw, rfl⟩
    · have hz₃a : z₃ ∈ cdx25B_annulus := ⟨hz₃.1, hz₃.2.1.le, hz₃.2.2⟩
      have hlt_q : ‖(euc4ToEuc2Prod (A_unell.F z₃)).1‖ < R_round := (hUn_bd z₃ hz₃a).2.2.2.1 hz₃
      have hm1 : D3 (A_unell.F z₃) ∈ Metric.ball (0 : Euc4) r_H := (hUn_sub_U3 ⟨z₃, hz₃a, rfl⟩).1
      have harg := hH_inj hm1 (hStail_ball hw) hEq
      have hnorm1 := congrArg (fun u => ‖(euc4ToEuc2Prod u).1‖) harg
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (r_pole • euc4FstCLM (A_unell.F z₃),
        ρ_w • euc4SndCLM (A_unell.F z₃)))).1‖ = ‖(euc4ToEuc2Prod w).1‖ at hnorm1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrp0.le] at hnorm1
      have hlt_r1 : r_pole * ‖euc4FstCLM (A_unell.F z₃)‖ < r_1 := mul_lt_mul_of_pos_left hlt_q hrp0
      linarith [hw.1]

#print axioms swPosGenus04A_transverse_pole_to_donor_euc

end Poincare4DModern.Core
