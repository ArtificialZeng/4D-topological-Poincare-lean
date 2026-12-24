/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTubeGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_02A`: Parametric Uniform-in-`α` Radial Collar Match
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02A_UniformRadialCollarMatch4D`)

Upgrades `SwarmTorusTubeGlue4D.exists_radial_collar_match_4d` to a **1-parameter smooth family**
`H : ℝ → Euc4 → Euc4` near `α = 0`:
- Produces **uniform `α`-independent** `(α_cut, M, C_bd, r_max : ℝ)` (from `H 0` ONLY!) such that
  for EVERY `α ∈ Metric.ball 0 α_cut` and EVERY `r ∈ (0, r_max]`, there exists `ρ_max ∈ (0, r]`
  so that EVERY `ρ ∈ (0, ρ_max]` admits the smooth collar `Θ` matching `(r * exp(-M) • y, ρ • w)`
  on `‖y‖ ≤ 59/64` and `H α (r • y, ρ • w)` on `‖y‖ ≥ 63/64`, with uniform separation
  `r * exp(-M) * (58/64) < ‖(Θ z).1‖`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section UniformRadialCollarMatch

private lemma swP1MidJ_norm_split (x : Euc4) :
    ‖euc4FstCLM x‖ ≤ ‖x‖ ∧ ‖euc4SndCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  exact ⟨by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4FstCLM x), sq_nonneg ‖euc4SndCLM x‖],
    by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4SndCLM x), sq_nonneg ‖euc4FstCLM x‖]⟩

private lemma swP1MidJ_euc2ProdToEuc4CLM_apply (p : Euc 2 × Euc 2) :
    euc2ProdToEuc4CLM p = euc2ProdToEuc4 p := rfl

private lemma swP1MidJ_euc4FstCLM_apply (x : Euc4) :
    euc4FstCLM x = (euc4ToEuc2Prod x).1 := rfl

private lemma swP1MidJ_euc4SndCLM_apply (x : Euc4) :
    euc4SndCLM x = (euc4ToEuc2Prod x).2 := rfl

private lemma swP1MidJ_norm_prod (a b : Euc 2) : ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

/-- **Quantitative Hadamard `C¹` Rescaling Lemma (`swP1MidJ_hadamard_rescaled_of_bounds`)**:
Given ANY `H : Euc4 → Euc4` `C^∞` on `ball 0 r_H` with `H 0 = 0`, `H₂(u, 0) = 0`, and explicit
uniform bounds `‖fderiv H x - L₀‖ ≤ ε₀` (`‖x‖ ≤ δ_c`), `‖fderiv H x‖ ≤ M1`, `‖fderiv² H x‖ ≤ M2`
on `closedBall 0 (r_H / 2)` (measured against a FIXED reference linear map `L₀`!), the rescaled
map `H_sc(y, w) = (r⁻¹ • H₁(r y, ρ w), ρ⁻¹ • H₂(r y, ρ w))` is `ε`-close in `C¹` to the block
diagonal `(A₀ y, C₀ w)` of `L₀` on `closedBall 0 R_dom` for ALL `r ≤ min (δ_c/(4*(R_dom+1))) (ε₀/(2*M2*(R_dom+1)))`
and ALL `ρ ≤ min r (r * ε₀ / (2 * M1 * (R_dom + 1)))`! -/
theorem swP1MidJ_hadamard_rescaled_of_bounds
    {H : Euc4 → Euc4} {L₀ : Euc4 →L[ℝ] Euc4} {r_H δ_c M1 M2 R_dom ε : ℝ}
    (hrH : 0 < r_H) (hδc0 : 0 < δ_c) (hδc_half : δ_c ≤ r_H / 2)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hRdom : 0 < R_dom) (hε : 0 < ε)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H))
    (hH0 : H 0 = 0)
    (hH2_zero : ∀ u : Euc 2, ‖u‖ < r_H → (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hfd_close : ∀ x : Euc4, ‖x‖ ≤ δ_c → ‖fderiv ℝ H x - L₀‖ ≤ ε / (8 * (R_dom + 1)))
    (hB1 : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ H x‖ ≤ M1)
    (hB2 : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M2) :
    let ι₁ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    let ι₂ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    let A := euc4FstCLM.comp (L₀.comp ι₁)
    let C := euc4SndCLM.comp (L₀.comp ι₂)
    let L : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod (C.comp euc4SndCLM))
    let ε₀ := ε / (8 * (R_dom + 1))
    let r_max := min (δ_c / (4 * (R_dom + 1))) (ε₀ / (2 * M2 * (R_dom + 1)))
    ∀ r : ℝ, 0 < r → r ≤ r_max →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ min r (r * ε₀ / (2 * M1 * (R_dom + 1))) →
        let H_sc : Euc4 → Euc4 := fun z =>
          let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
          euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H z'), ρ⁻¹ • euc4SndCLM (H z'))
        (∀ z ∈ Metric.closedBall (0 : Euc4) (R_dom + 1),
          euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z) ∈ Metric.ball (0 : Euc4) r_H) ∧
        ContDiffOn ℝ ∞ H_sc (Metric.ball (0 : Euc4) (R_dom + 1)) ∧
        ∀ z ∈ Metric.closedBall (0 : Euc4) R_dom,
          ‖H_sc z - L z‖ < ε ∧ ‖fderiv ℝ H_sc z - L‖ < ε := by
  intro ι₁ ι₂ A C L ε₀ r_max r hr0 hrle ρ hρ0 hρle
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hι₁_norm (u : Euc 2) : ‖ι₁ u‖ = ‖u‖ := by
    change ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  have hι₂_norm (v : Euc 2) : ‖ι₂ v‖ = ‖v‖ := by
    change ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  have hf1_op : ‖euc4FstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using (swP1MidJ_norm_split x).1
  have hf2_op : ‖euc4SndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using (swP1MidJ_norm_split x).2
  have hι₁_op : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [hι₁_norm u]
  have hι₂_op : ‖ι₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [hι₂_norm v]
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ H) (Metric.ball (0 : Euc4) r_H) :=
    hH_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hH2_du_zero : ∀ u : Euc 2, ‖u‖ < r_H → euc4SndCLM.comp ((fderiv ℝ H (ι₁ u)).comp ι₁) = 0 := fun u hu => by
    have hm : ι₁ u ∈ Metric.ball (0 : Euc4) r_H := by rw [mem_ball_zero_iff, hι₁_norm]; exact hu
    have hc : HasFDerivAt (fun x : Euc 2 => euc4SndCLM (H (ι₁ x)))
        (euc4SndCLM.comp ((fderiv ℝ H (ι₁ u)).comp ι₁)) u :=
      euc4SndCLM.hasFDerivAt.comp u (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp u ι₁.hasFDerivAt)
    have hev : (fun x : Euc 2 => euc4SndCLM (H (ι₁ x))) =ᶠ[𝓝 u] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)) fun x hx =>
        hH2_zero x (mem_ball_zero_iff.mp hx)
    exact hc.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) u).congr_of_eventuallyEq hev)
  have hρ_le_r : ρ ≤ r := hρle.trans (min_le_left _ _)
  have hρ_div : ρ / r * M1 * (R_dom + 1) ≤ ε₀ / 2 := by
    have h1 : ρ * (2 * M1 * (R_dom + 1)) ≤ r * ε₀ :=
      (le_div_iff₀ (by positivity)).mp (hρle.trans (min_le_right _ _))
    rw [show (ρ / r) * M1 * (R_dom + 1) = (ρ * (2 * M1 * (R_dom + 1))) / (2 * r) by field_simp [hr0.ne'],
      div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr_M2 : r * M2 * (R_dom + 1) ≤ ε₀ / 2 := by
    have h1 : r * (2 * M2 * (R_dom + 1)) ≤ ε₀ :=
      (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_right _ _))
    linarith
  have hscale_in : ∀ z : Euc4, ‖z‖ ≤ R_dom + 1 →
      ‖euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)‖ ≤ δ_c := fun z hz => by
    have h1 := swP1MidJ_norm_prod (r • euc4FstCLM z) (ρ • euc4SndCLM z)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hρ0.le] at h1
    have hs := swP1MidJ_norm_split z
    have hle1 : r * ‖euc4FstCLM z‖ + ρ * ‖euc4SndCLM z‖ ≤ 2 * r * (R_dom + 1) := by
      nlinarith only [hr0, hρ0, hρ_le_r, hs.1, hs.2, hz, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
    have h2 : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_left _ _))
    linarith
  have hmem_ball : ∀ z ∈ Metric.closedBall (0 : Euc4) (R_dom + 1),
      euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z) ∈ Metric.ball (0 : Euc4) r_H := fun z hz => by
    rw [mem_ball_zero_iff]
    exact (hscale_in z (mem_closedBall_zero_iff.mp hz)).trans_lt (hδc_half.trans_lt (half_lt_self hrH))
  let D_in : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  let D_out : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
  let H_sc : Euc4 → Euc4 := fun z => D_out (H (D_in z))
  have hHsc_cd : ContDiffOn ℝ ∞ H_sc (Metric.ball (0 : Euc4) (R_dom + 1)) :=
    D_out.contDiff.comp_contDiffOn (hH_cd.comp D_in.contDiff.contDiffOn
      fun z hz => hmem_ball z (Metric.ball_subset_closedBall hz))
  refine ⟨hmem_ball, hHsc_cd, fun z hz => ?_⟩
  have hz_le : ‖z‖ ≤ R_dom := mem_closedBall_zero_iff.mp hz
  set y := euc4FstCLM z; set w := euc4SndCLM z
  have hy_le : ‖y‖ ≤ R_dom := (swP1MidJ_norm_split z).1.trans hz_le
  have hw_le : ‖w‖ ≤ R_dom := (swP1MidJ_norm_split z).2.trans hz_le
  have hDin_eq : D_in z = euc2ProdToEuc4 (r • y, ρ • w) := rfl
  have hι₁_apply (u : Euc 2) : ι₁ u = euc2ProdToEuc4 (u, 0) := rfl
  have hι₂_apply (v : Euc 2) : ι₂ v = euc2ProdToEuc4 (0, v) := rfl
  have hDin_norm : ‖D_in z‖ ≤ δ_c := hscale_in z (by linarith)
  have hru_norm : ‖r • y‖ ≤ δ_c := by
    have h1 := (swP1MidJ_norm_split (D_in z)).1
    have h2 : euc4FstCLM (D_in z) = r • y := by
      simp only [hDin_eq, swP1MidJ_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h2] at h1; exact h1.trans hDin_norm
  have hC0 : ‖H_sc z - L z‖ < ε := by
    have hsub1 : euc4FstCLM (H_sc z - L z) = r⁻¹ • (euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - A (r • y)) := by
      rw [map_sub]
      have hL1 : euc4FstCLM (L z) = A y := by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      have hH1 : euc4FstCLM (H_sc z) = r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) := by
        simp only [H_sc, D_out, hDin_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          smul_apply, swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply,
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hH1, hL1, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    have hsub2 : euc4SndCLM (H_sc z - L z) = ρ⁻¹ • (euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - C (ρ • w)) := by
      rw [map_sub]
      have hL2 : euc4SndCLM (L z) = C w := by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      have hH2 : euc4SndCLM (H_sc z) = ρ⁻¹ • euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) := by
        simp only [H_sc, D_out, hDin_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          smul_apply, swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4SndCLM_apply,
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hH2, hL2, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    have h1a : ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0)))‖ ≤ M1 * (ρ * ‖w‖) := by
      let g : Euc 2 → Euc 2 := fun v => euc4FstCLM (H (euc2ProdToEuc4 (r • y, v)))
      have hg_mv := (convex_segment (0 : Euc 2) (ρ • w)).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M1)
        (fun v hv => by
          have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
            rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
            rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
            exact mul_le_of_le_one_left (by positivity) (by linarith)
          have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.ball (0 : Euc4) r_H := by
            rw [mem_ball_zero_iff]
            have hpr := swP1MidJ_norm_prod (r • y) v
            rw [norm_smul, Real.norm_of_nonneg hr0.le] at hpr
            have h2 : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_left _ _))
            have hle : r * ‖y‖ + ρ * ‖w‖ ≤ 2 * r * (R_dom + 1) := by
              nlinarith only [hr0, hρ0, hρ_le_r, hy_le, hw_le, hRdom]
            exact (hpr.trans (by linarith)).trans_lt (hδc_half.trans_lt (half_lt_self hrH))
          exact euc4FstCLM.differentiableAt.comp v (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).comp v
            (euc2ProdToEuc4CLM.differentiableAt.comp v ((differentiableAt_const (r • y)).prodMk differentiableAt_id))))
        (fun v hv => by
          have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
            rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
            rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
            exact mul_le_of_le_one_left (by positivity) (by linarith)
          have hnorm_le : ‖euc2ProdToEuc4 (r • y, v)‖ ≤ r_H / 2 := by
            have hpr := swP1MidJ_norm_prod (r • y) v; rw [norm_smul, Real.norm_of_nonneg hr0.le] at hpr
            have h2 : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_left _ _))
            have hle : r * ‖y‖ + ρ * ‖w‖ ≤ 2 * r * (R_dom + 1) := by nlinarith only [hr0, hρ0, hρ_le_r, hy_le, hw_le, hRdom]
            linarith [hδc_half]
          have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.ball (0 : Euc4) r_H :=
            mem_ball_zero_iff.mpr (hnorm_le.trans_lt (half_lt_self hrH))
          have hin : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (r • y, x)) ι₂ v :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp v ((hasFDerivAt_const (r • y) v).prodMk (hasFDerivAt_id v))
          have hfd : HasFDerivAt g (euc4FstCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v))).comp ι₂)) v :=
            euc4FstCLM.hasFDerivAt.comp _ (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp v hin)
          rw [hfd.fderiv]
          calc ‖euc4FstCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v))).comp ι₂)‖
              ≤ ‖euc4FstCLM‖ * (‖fderiv ℝ H (euc2ProdToEuc4 (r • y, v))‖ * ‖ι₂‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ 1 * (M1 * 1) := mul_le_mul hf1_op (mul_le_mul (hB1 _ (mem_closedBall_zero_iff.mpr hnorm_le)) hι₂_op (norm_nonneg _) hM1.le) (by positivity) zero_le_one
            _ = M1 := by ring)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      simpa [g, norm_smul, Real.norm_of_nonneg hρ0.le] using hg_mv
    have h1b : ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0))) - A (r • y)‖ ≤ ε₀ * (r * ‖y‖) := by
      let g : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u)) - A u
      have hg0 : g 0 = 0 := by
        dsimp only [g]; rw [hι₁_apply]
        rw [show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 from euc2ProdToEuc4CLM.map_zero, hH0, map_zero, map_zero, sub_self]
      have hmv := (convex_segment (0 : Euc 2) (r • y)).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := ε₀)
        (fun u hu => by
          have hu_le : ‖u‖ ≤ δ_c := by
            rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
            rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
            exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hru_norm
          have hm : ι₁ u ∈ Metric.ball (0 : Euc4) r_H := by rw [mem_ball_zero_iff, hι₁_norm]; exact hu_le.trans_lt (hδc_half.trans_lt (half_lt_self hrH))
          exact (euc4FstCLM.differentiableAt.comp u (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).comp u ι₁.differentiableAt)).sub A.differentiableAt)
        (fun u hu => by
          have hu_le : ‖u‖ ≤ δ_c := by
            rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
            rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
            exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hru_norm
          have hm : ι₁ u ∈ Metric.ball (0 : Euc4) r_H := by rw [mem_ball_zero_iff, hι₁_norm]; exact hu_le.trans_lt (hδc_half.trans_lt (half_lt_self hrH))
          have hfd : HasFDerivAt g (euc4FstCLM.comp ((fderiv ℝ H (ι₁ u) - L₀).comp ι₁)) u :=
            ((euc4FstCLM.hasFDerivAt.comp u (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp u ι₁.hasFDerivAt)).sub A.hasFDerivAt).congr_fderiv
              (ContinuousLinearMap.ext fun v => by simp [A])
          rw [hfd.fderiv]
          calc ‖euc4FstCLM.comp ((fderiv ℝ H (ι₁ u) - L₀).comp ι₁)‖
              ≤ ‖euc4FstCLM‖ * (‖fderiv ℝ H (ι₁ u) - L₀‖ * ‖ι₁‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ 1 * (ε₀ * 1) := mul_le_mul hf1_op (mul_le_mul (hfd_close (ι₁ u) (by rw [hι₁_norm]; exact hu_le)) hι₁_op (norm_nonneg _) hε₀_pos.le) (by positivity) zero_le_one
            _ = ε₀ := by ring)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rw [hg0, sub_zero, sub_zero] at hmv
      simpa [g, hι₁_apply, norm_smul, Real.norm_of_nonneg hr0.le] using hmv
    have h2 : ‖euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - C (ρ • w)‖ ≤ ε₀ * (ρ * ‖w‖) := by
      let g : Euc 2 → Euc 2 := fun v => euc4SndCLM (H (euc2ProdToEuc4 (r • y, v))) - C v
      have hg0 : g 0 = 0 := by
        dsimp only [g]; rw [map_zero, sub_zero]
        exact hH2_zero (r • y) (hru_norm.trans_lt (hδc_half.trans_lt (half_lt_self hrH)))
      have hmv := (convex_segment (0 : Euc 2) (ρ • w)).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := ε₀)
        (fun v hv => by
          have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
            rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
            rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
            exact mul_le_of_le_one_left (by positivity) (by linarith)
          have hnorm_le : ‖euc2ProdToEuc4 (r • y, v)‖ ≤ δ_c := by
            have hpr := swP1MidJ_norm_prod (r • y) v; rw [norm_smul, Real.norm_of_nonneg hr0.le] at hpr
            have h2 : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_left _ _))
            have hle : r * ‖y‖ + ρ * ‖w‖ ≤ 2 * r * (R_dom + 1) := by nlinarith only [hr0, hρ0, hρ_le_r, hy_le, hw_le, hRdom]
            linarith
          have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.ball (0 : Euc4) r_H :=
            mem_ball_zero_iff.mpr (hnorm_le.trans_lt (hδc_half.trans_lt (half_lt_self hrH)))
          exact (euc4SndCLM.differentiableAt.comp v (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).comp v
            (euc2ProdToEuc4CLM.differentiableAt.comp v ((differentiableAt_const (r • y)).prodMk differentiableAt_id)))).sub C.differentiableAt)
        (fun v hv => by
          have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
            rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
            rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
            exact mul_le_of_le_one_left (by positivity) (by linarith)
          have hnorm_le : ‖euc2ProdToEuc4 (r • y, v)‖ ≤ δ_c := by
            have hpr := swP1MidJ_norm_prod (r • y) v; rw [norm_smul, Real.norm_of_nonneg hr0.le] at hpr
            have h2 : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_left _ _))
            have hle : r * ‖y‖ + ρ * ‖w‖ ≤ 2 * r * (R_dom + 1) := by nlinarith only [hr0, hρ0, hρ_le_r, hy_le, hw_le, hRdom]
            linarith
          have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.ball (0 : Euc4) r_H :=
            mem_ball_zero_iff.mpr (hnorm_le.trans_lt (hδc_half.trans_lt (half_lt_self hrH)))
          have hin : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (r • y, x)) ι₂ v :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp v ((hasFDerivAt_const (r • y) v).prodMk (hasFDerivAt_id v))
          have hfd : HasFDerivAt g (euc4SndCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v)) - L₀).comp ι₂)) v :=
            ((euc4SndCLM.hasFDerivAt.comp _ (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp v hin)).sub C.hasFDerivAt).congr_fderiv
              (ContinuousLinearMap.ext fun u => by simp only [C, ContinuousLinearMap.comp_apply, sub_apply, map_sub])
          rw [hfd.fderiv]
          calc ‖euc4SndCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v)) - L₀).comp ι₂)‖
              ≤ ‖euc4SndCLM‖ * (‖fderiv ℝ H (euc2ProdToEuc4 (r • y, v)) - L₀‖ * ‖ι₂‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ 1 * (ε₀ * 1) := mul_le_mul hf2_op (mul_le_mul (hfd_close _ hnorm_le) hι₂_op (norm_nonneg _) hε₀_pos.le) (by positivity) zero_le_one
            _ = ε₀ := by ring)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      simpa [g, hg0, norm_smul, Real.norm_of_nonneg hρ0.le] using hmv
    have htri1 : ‖euc4FstCLM (H_sc z - L z)‖ ≤ ε₀ * (R_dom + 1) + ε₀ / 2 := by
      rw [hsub1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
      have hsum : ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - A (r • y)‖ ≤ M1 * (ρ * ‖w‖) + ε₀ * (r * ‖y‖) := by
        have h := norm_add_le (euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0))))
          (euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0))) - A (r • y))
        rw [sub_add_sub_cancel] at h; linarith
      have ht1 : r⁻¹ * (M1 * (ρ * ‖w‖)) ≤ ε₀ / 2 := by
        have h1 : r⁻¹ * (M1 * (ρ * ‖w‖)) = (ρ / r * M1) * ‖w‖ := by field_simp [hr0.ne']
        rw [h1]; exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hρ_div
      have ht2 : r⁻¹ * (ε₀ * (r * ‖y‖)) ≤ ε₀ * (R_dom + 1) := by
        rw [show r⁻¹ * (ε₀ * (r * ‖y‖)) = ε₀ * ‖y‖ by field_simp [hr0.ne']]; nlinarith only [hε₀_pos, hy_le]
      calc r⁻¹ * ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - A (r • y)‖
          ≤ r⁻¹ * (M1 * (ρ * ‖w‖) + ε₀ * (r * ‖y‖)) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hr0.le)
        _ = r⁻¹ * (M1 * (ρ * ‖w‖)) + r⁻¹ * (ε₀ * (r * ‖y‖)) := by ring
        _ ≤ ε₀ * (R_dom + 1) + ε₀ / 2 := by linarith
    have htri2 : ‖euc4SndCLM (H_sc z - L z)‖ ≤ ε₀ * (R_dom + 1) := by
      rw [hsub2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
      calc ρ⁻¹ * ‖euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - C (ρ • w)‖
          ≤ ρ⁻¹ * (ε₀ * (ρ * ‖w‖)) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hρ0.le)
        _ = ε₀ * ‖w‖ := by field_simp [hρ0.ne']
        _ ≤ ε₀ * (R_dom + 1) := by nlinarith only [hε₀_pos, hw_le]
    have hfull : ‖H_sc z - L z‖ ≤ ‖euc4FstCLM (H_sc z - L z)‖ + ‖euc4SndCLM (H_sc z - L z)‖ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H_sc z - L z)]; exact swP1MidJ_norm_prod _ _
    have h8 : 8 * (R_dom + 1) * ε₀ = ε := by dsimp only [ε₀]; field_simp [show R_dom + 1 ≠ 0 by linarith]
    nlinarith only [hfull, htri1, htri2, h8, hε₀_pos, hRdom]
  have hC1 : ‖fderiv ℝ H_sc z - L‖ < ε := by
    have hH_d := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (hmem_ball z (mem_closedBall_zero_iff.mpr (by linarith))))).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ H_sc z = D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) :=
      (D_out.hasFDerivAt.comp _ (hH_d.hasFDerivAt.comp z D_in.hasFDerivAt)).fderiv
    rw [hfd_eq]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ 4 * ε₀) fun q => ?_) ?_
    · set q1 := euc4FstCLM q; set q2 := euc4SndCLM q
      have hq1_le : ‖q1‖ ≤ ‖q‖ := (swP1MidJ_norm_split q).1
      have hq2_le : ‖q2‖ ≤ ‖q‖ := (swP1MidJ_norm_split q).2
      have hDin_q : D_in q = ι₁ (r • q1) + ι₂ (ρ • q2) := by
        change euc2ProdToEuc4CLM (r • q1, ρ • q2) = euc2ProdToEuc4CLM (r • q1, 0) + euc2ProdToEuc4CLM (0, ρ • q2)
        rw [← map_add]; simp
      have hc1 : euc4FstCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q) =
          euc4FstCLM ((fderiv ℝ H (D_in z) - L₀) (ι₁ q1)) + (ρ / r) • euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2)) := by
        have h1 : euc4FstCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) =
            r⁻¹ • euc4FstCLM ((fderiv ℝ H (D_in z)) (D_in q)) := by
          simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            smul_apply, swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply,
            euc4ToEuc2Prod_euc2ProdToEuc4]
        have hL1 : euc4FstCLM (L q) = euc4FstCLM (L₀ (ι₁ q1)) := by
          simp only [L, A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
        rw [sub_apply, map_sub]
        change euc4FstCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) - euc4FstCLM (L q) = _
        rw [h1, hL1, hDin_q]; simp only [map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul,
          inv_mul_eq_div, sub_apply, map_sub]; abel
      have hc2 : euc4SndCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q) =
          (r / ρ) • euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1)) +
          euc4SndCLM ((fderiv ℝ H (D_in z) - L₀) (ι₂ q2)) := by
        have hzero_q1 : euc4SndCLM (fderiv ℝ H (ι₁ (r • y)) (ι₁ q1)) = 0 :=
          congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T q1) (hH2_du_zero (r • y) (hru_norm.trans_lt (hδc_half.trans_lt (half_lt_self hrH))))
        have h2 : euc4SndCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) =
            ρ⁻¹ • euc4SndCLM ((fderiv ℝ H (D_in z)) (D_in q)) := by
          simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            smul_apply, swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4SndCLM_apply,
            euc4ToEuc2Prod_euc2ProdToEuc4]
        have hL2 : euc4SndCLM (L q) = euc4SndCLM (L₀ (ι₂ q2)) := by
          simp only [L, C, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
        rw [sub_apply, map_sub]
        change euc4SndCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) - euc4SndCLM (L q) = _
        rw [h2, hL2, hDin_q]
        rw [map_smul] at hzero_q1
        simp only [map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul,
          inv_mul_eq_div, sub_apply, map_sub, hzero_q1, sub_zero]; abel
      have hfd_diff0 := hfd_close (D_in z) hDin_norm
      have hfd_B1 : ‖fderiv ℝ H (D_in z)‖ ≤ M1 := hB1 (D_in z) (mem_closedBall_zero_iff.mpr (hDin_norm.trans hδc_half))
      have hfd_lip : ‖fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))‖ ≤ M2 * (ρ * ‖w‖) := by
        have hmv := (convex_closedBall (0 : Euc4) (r_H / 2)).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ H) (C := M2)
          (fun x hx => (hfd_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (half_lt_self hrH) hx))).differentiableAt (by simp))
          hB2 (mem_closedBall_zero_iff.mpr (by rw [hι₁_norm]; exact hru_norm.trans hδc_half))
          (mem_closedBall_zero_iff.mpr (hDin_norm.trans hδc_half))
        have hsub : D_in z - ι₁ (r • y) = ι₂ (ρ • w) := by
          change euc2ProdToEuc4CLM (r • y, ρ • w) - euc2ProdToEuc4CLM (r • y, 0) = euc2ProdToEuc4CLM (0, ρ • w)
          rw [← map_sub]; simp
        rwa [hsub, hι₂_norm, norm_smul, Real.norm_of_nonneg hρ0.le] at hmv
      have ht1 : ‖euc4FstCLM ((fderiv ℝ H (D_in z) - L₀) (ι₁ q1))‖ ≤ ε₀ * ‖q‖ :=
        ((swP1MidJ_norm_split _).1.trans (ContinuousLinearMap.le_opNorm _ _)).trans
          (mul_le_mul hfd_diff0 (by rw [hι₁_norm]; exact hq1_le) (norm_nonneg _) hε₀_pos.le)
      have ht2 : ‖(ρ / r) • euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2))‖ ≤ (ε₀ / 2) * ‖q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le hr0.le)]
        have h1 : ‖euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2))‖ ≤ M1 * ‖q‖ :=
          ((swP1MidJ_norm_split _).1.trans (ContinuousLinearMap.le_opNorm _ _)).trans
            (mul_le_mul hfd_B1 (by rw [hι₂_norm]; exact hq2_le) (norm_nonneg _) hM1.le)
        have h2 : (ρ / r) * M1 ≤ ε₀ / 2 := by
          have hR1 : (1 : ℝ) ≤ R_dom + 1 := by linarith
          calc (ρ / r) * M1 = (ρ / r) * M1 * 1 := (mul_one _).symm
            _ ≤ (ρ / r) * M1 * (R_dom + 1) := mul_le_mul_of_nonneg_left hR1 (by positivity)
            _ ≤ ε₀ / 2 := hρ_div
        calc (ρ / r) * ‖euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2))‖
            ≤ (ρ / r) * (M1 * ‖q‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((ρ / r) * M1) * ‖q‖ := by ring
          _ ≤ (ε₀ / 2) * ‖q‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg q)
      have ht3 : ‖(r / ρ) • euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1))‖ ≤ (ε₀ / 2) * ‖q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hρ0.le)]
        have h1 : ‖euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1))‖ ≤ M2 * (ρ * ‖w‖) * ‖q‖ :=
          ((swP1MidJ_norm_split _).2.trans (ContinuousLinearMap.le_opNorm _ _)).trans
            (mul_le_mul hfd_lip (by rw [hι₁_norm]; exact hq1_le) (norm_nonneg _) (by positivity))
        have h2 : (r / ρ) * (M2 * (ρ * ‖w‖) * ‖q‖) = (r * M2 * ‖w‖) * ‖q‖ := by field_simp [hρ0.ne']
        have h3 : r * M2 * ‖w‖ ≤ ε₀ / 2 :=
          (mul_le_mul_of_nonneg_left (hw_le.trans (by linarith : R_dom ≤ R_dom + 1)) (by positivity)).trans hr_M2
        calc (r / ρ) * ‖euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1))‖
            ≤ (r / ρ) * (M2 * (ρ * ‖w‖) * ‖q‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (r * M2 * ‖w‖) * ‖q‖ := h2
          _ ≤ (ε₀ / 2) * ‖q‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg q)
      have ht4 : ‖euc4SndCLM ((fderiv ℝ H (D_in z) - L₀) (ι₂ q2))‖ ≤ ε₀ * ‖q‖ :=
        ((swP1MidJ_norm_split _).2.trans (ContinuousLinearMap.le_opNorm _ _)).trans
          (mul_le_mul hfd_diff0 (by rw [hι₂_norm]; exact hq2_le) (norm_nonneg _) hε₀_pos.le)
      have hfull : ‖(D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q‖ ≤
          ‖euc4FstCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ +
          ‖euc4SndCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)]
        exact swP1MidJ_norm_prod _ _
      have hb1 : ‖euc4FstCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ ≤ (3 / 2 : ℝ) * ε₀ * ‖q‖ := by
        rw [hc1]; exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
      have hb2 : ‖euc4SndCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ ≤ (3 / 2 : ℝ) * ε₀ * ‖q‖ := by
        rw [hc2]; exact (norm_add_le _ _).trans (by linarith only [ht3, ht4])
      nlinarith only [hfull, hb1, hb2, norm_nonneg q, hε₀_pos]
    · have h4 : 4 * ε₀ = ε / (2 * (R_dom + 1)) := by dsimp only [ε₀]; field_simp [show R_dom + 1 ≠ 0 by linarith]; ring
      rw [h4, div_lt_iff₀ (by positivity)]; nlinarith only [hε, hRdom]
  exact ⟨hC0, hC1⟩

private lemma swP1MidJ_param_derivs {H : ℝ → Euc4 → Euc4} {α_H r_H : ℝ}
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H)) :
    let U_prod : Set (ℝ × Euc4) := Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H
    let inr4 : Euc4 →L[ℝ] ℝ × Euc4 := ContinuousLinearMap.inr ℝ ℝ Euc4
    let D1 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H q.1 q.2) p).comp inr4
    let D2 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ D1 p).comp inr4
    ContDiffOn ℝ ∞ D1 U_prod ∧
    ContinuousOn D2 U_prod ∧
    (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (H α) x = D1 (α, x)) ∧
    (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (fderiv ℝ (H α)) x = D2 (α, x)) := by
  intro U_prod inr4 D1 D2
  have hmem_nhds : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H,
      U_prod ∈ 𝓝 (α, x) := fun α hα x hx => by
    have hα' : dist α 0 < α_H := mem_ball.mp hα
    have hx' : dist x 0 < r_H := mem_ball.mp hx
    let δ : ℝ := min (α_H - dist α 0) (r_H - dist x 0)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hα') (sub_pos.mpr hx')
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (α, x) hδ) fun q hq => ?_
    have hq1 : dist q.1 α < δ := (le_max_left _ _).trans_lt (mem_ball.mp hq)
    have hq2 : dist q.2 x < δ := (le_max_right _ _).trans_lt (mem_ball.mp hq)
    refine ⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩
    · exact (dist_triangle q.1 α 0).trans_lt (by linarith [min_le_left (α_H - dist α 0) (r_H - dist x 0)])
    · exact (dist_triangle q.2 x 0).trans_lt (by linarith [min_le_right (α_H - dist α 0) (r_H - dist x 0)])
  have hUprod_open : IsOpen U_prod := isOpen_iff_mem_nhds.mpr fun p hp => hmem_nhds p.1 hp.1 p.2 hp.2
  have hD1_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (H α) x = D1 (α, x) := fun α hα x hx => by
    have hd : DifferentiableAt ℝ (fun q : ℝ × Euc4 => H q.1 q.2) (α, x) :=
      (hH_cd.contDiffAt (hmem_nhds α hα x hx)).differentiableAt (by simp)
    have hmap : HasFDerivAt (fun y : Euc4 => (α, y)) inr4 x := (hasFDerivAt_const α x).prodMk (hasFDerivAt_id x)
    exact (hd.hasFDerivAt.comp x hmap).fderiv
  have hD1_cd : ContDiffOn ℝ ∞ D1 U_prod :=
    (hH_cd.fderiv_of_isOpen hUprod_open (by simp)).clm_comp contDiffOn_const
  have hD2_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (fderiv ℝ (H α)) x = D2 (α, x) := fun α hα x hx => by
    have hev : fderiv ℝ (H α) =ᶠ[𝓝 x] fun y => D1 (α, y) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy => hD1_eq α hα y hy
    rw [hev.fderiv_eq]
    have hd : DifferentiableAt ℝ D1 (α, x) :=
      (hD1_cd.contDiffAt (hmem_nhds α hα x hx)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp x ((hasFDerivAt_const α x).prodMk (hasFDerivAt_id x))).fderiv
  have hD2_cont : ContinuousOn D2 U_prod :=
    (hD1_cd.continuousOn_fderiv_of_isOpen hUprod_open (by simp)).clm_comp continuousOn_const
  exact ⟨hD1_cd, hD2_cont, hD1_eq, hD2_eq⟩

/-- **Parametric Uniform-in-`α` Radial Collar Match (`swP1MidJ_uniform_radial_collar_match_4d`)**:
Given a 1-parameter `C^∞` family `H : ℝ → Euc4 → Euc4` near `(0, 0)` with `H α 0 = 0`,
`H₂(α, u, 0) = 0`, and positive block determinants at `α = 0`, produces UNIFORM `α`-independent
`(α_cut, M, C_bd, r_max)` working identically for ALL `α ∈ ball 0 α_cut`! -/
theorem swP1MidJ_uniform_radial_collar_match_4d
    {H : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H p.1 p.2) (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H α 0 = 0)
    (hH2_zero : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H α (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hA_det : 0 < det2D (euc4FstCLM.comp ((fderiv ℝ (H 0) 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hC_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ (H 0) 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))))))) :
    ∃ (α_cut M C_bd r_max : ℝ), 0 < α_cut ∧ α_cut ≤ α_H ∧ 0 < M ∧ 0 < C_bd ∧ 0 < r_max ∧
      ∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ r : ℝ, 0 < r → r ≤ r_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_max →
            ∃ Θ : Euc4 → Euc4,
              let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
                ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
              let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
                ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
              ContDiffOn ℝ ∞ Θ U_col ∧
              (∀ y w : Euc 2, 1 / 2 < ‖y‖ → ‖y‖ ≤ 59 / 64 → ‖w‖ < 3 / 2 →
                Θ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 ((r * Real.exp (-M)) • y, ρ • w)) ∧
              (∀ y w : Euc 2, 63 / 64 ≤ ‖y‖ → ‖y‖ < 5 / 4 → ‖w‖ < 3 / 2 →
                Θ (euc2ProdToEuc4 (y, w)) = H α (euc2ProdToEuc4 (r • y, ρ • w))) ∧
              (∀ z ∈ K_col, Function.Bijective (fderiv ℝ Θ z)) ∧
              Set.InjOn Θ K_col ∧
              (∀ z ∈ K_col, 58 / 64 < ‖(euc4ToEuc2Prod z).1‖ →
                r * Real.exp (-M) * (58 / 64) < ‖(euc4ToEuc2Prod (Θ z)).1‖) ∧
              (∀ z ∈ K_col, ‖(euc4ToEuc2Prod (Θ z)).1‖ ≤ C_bd * r ∧
                ‖(euc4ToEuc2Prod (Θ z)).2‖ ≤ C_bd * ρ) := by
  let L₀ : Euc4 →L[ℝ] Euc4 := fderiv ℝ (H 0) 0
  let ι₁ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let A := euc4FstCLM.comp (L₀.comp ι₁)
  let C := euc4SndCLM.comp (L₀.comp ι₂)
  let L : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod (C.comp euc4SndCLM))
  obtain ⟨M, Φ, hM_pos, hΦ_cd, hΦ_lo, hΦ_hi, hΦ_bij, hΦ_inj, hΦ_sep58, hΦ_sep61⟩ :=
    exists_gl2PosRadial_embed A C hA_det hC_det
  let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hKcol_cpt : IsCompact K_col := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hpr := swP1MidJ_norm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr; linarith [hz.2.1, hz.2.2])
  have hKcol_sub : K_col ⊆ U_col := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hUcol_ne0 : U_col ⊆ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := fun z hz => norm_ne_zero_iff.mp (by linarith [hz.1])
  obtain ⟨ε_stab, δ_nbhd, hε_stab, hδ_nbhd, hK1_sub, hstab⟩ :=
    exists_c1_perturbation_injOn_bij hUcol_open hKcol_cpt hKcol_sub (hΦ_cd.mono hUcol_ne0)
      (fun z hz => hΦ_bij z (hUcol_ne0 (hKcol_sub hz))) (hΦ_inj.mono (hKcol_sub.trans hUcol_ne0))
  let χ4 : Euc4 → ℝ := fun z => radialCollarChi ‖euc4FstCLM z‖
  have hχ4_cd : ContDiffOn ℝ ∞ χ4 U_col := fun z hz =>
    (contDiff_radialCollarChi.contDiffAt.comp _ ((contDiffAt_norm ℝ (hUcol_ne0 hz)).comp z euc4FstCLM.contDiff.contDiffAt)).contDiffWithinAt
  obtain ⟨Bχ, hBχ⟩ := hKcol_cpt.cthickening.exists_bound_of_continuousOn ((hχ4_cd.continuousOn_fderiv_of_isOpen hUcol_open (by simp)).mono hK1_sub)
  let Mχ : ℝ := max 1 Bχ
  have hMχ : 0 < Mχ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨BΦ, hBΦ⟩ := hKcol_cpt.exists_bound_of_continuousOn (hΦ_cd.continuousOn.mono (hKcol_sub.trans hUcol_ne0))
  let C_bd : ℝ := max 1 BΦ + 1
  let ε_H : ℝ := min (min (ε_stab / (4 * Mχ)) (Real.exp (-M) / 128)) (1 / 2)
  have hεH_pos : 0 < ε_H := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  let ε₀ : ℝ := ε_H / (8 * (3 + 1))
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  -- Joint `C^∞` spatial derivatives `D_z H(α, z)` and `D_z² H(α, z)` on `ball 0 α_H ×ˢ ball 0 r_H`:
  let U_prod : Set (ℝ × Euc4) := Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H
  have hUprod_open : IsOpen U_prod := Metric.isOpen_ball.prod Metric.isOpen_ball
  let inr4 : Euc4 →L[ℝ] ℝ × Euc4 := ContinuousLinearMap.inr ℝ ℝ Euc4
  let D1 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H q.1 q.2) p).comp inr4
  let D2 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ D1 p).comp inr4
  obtain ⟨hD1_cd, hD2_cont, hD1_eq, hD2_eq⟩ := swP1MidJ_param_derivs hH_cd
  -- Continuity of `D1` at `(0, 0)` where `D1 (0, 0) = L₀`:
  have hD1_0 : D1 (0, 0) = L₀ := (hD1_eq 0 (mem_ball_self hαH) 0 (mem_ball_self hrH)).symm
  have hD1_cont0 : ContinuousAt D1 (0, 0) :=
    hD1_cd.continuousOn.continuousAt (hUprod_open.mem_nhds ⟨mem_ball_self hαH, mem_ball_self hrH⟩)
  obtain ⟨δ_p, hδp0, hδp_close⟩ := Metric.continuousAt_iff.mp hD1_cont0 ε₀ hε₀_pos
  let α_cut : ℝ := min (α_H / 2) (δ_p / 2)
  let δ_c : ℝ := min (r_H / 2) (δ_p / 2)
  have hαcut0 : 0 < α_cut := lt_min (half_pos hαH) (half_pos hδp0)
  have hδc0 : 0 < δ_c := lt_min (half_pos hrH) (half_pos hδp0)
  have hKprod_sub : Metric.closedBall (0 : ℝ) α_cut ×ˢ Metric.closedBall (0 : Euc4) (r_H / 2) ⊆ U_prod :=
    Set.prod_mono (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hαH)))
      (Metric.closedBall_subset_ball (half_lt_self hrH))
  have hKprod_cpt : IsCompact (Metric.closedBall (0 : ℝ) α_cut ×ˢ Metric.closedBall (0 : Euc4) (r_H / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B1, hB1⟩ := hKprod_cpt.exists_bound_of_continuousOn (hD1_cd.continuousOn.mono hKprod_sub)
  obtain ⟨B2, hB2'⟩ := hKprod_cpt.exists_bound_of_continuousOn
    (f := fun p => ‖D2 p‖) ((@ContinuousOn.norm (ℝ × Euc4) (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) _ _ D2 _ hD2_cont).mono hKprod_sub)
  let M1 : ℝ := max 1 B1; let M2 : ℝ := max 1 B2
  have hM1 : 0 < M1 := zero_lt_one.trans_le (le_max_left _ _)
  have hM2 : 0 < M2 := zero_lt_one.trans_le (le_max_left _ _)
  let r_max : ℝ := min (δ_c / (4 * (3 + 1))) (ε₀ / (2 * M2 * (3 + 1)))
  refine ⟨α_cut, M, C_bd, r_max, hαcut0, (min_le_left _ _).trans (half_le_self hαH.le), hM_pos,
    by dsimp only [C_bd]; positivity, lt_min (by positivity) (by positivity), ?_⟩
  intro α hα r hr0 hrle
  have hα_H : α ∈ Metric.ball (0 : ℝ) α_H :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hαH.le)) hα
  have hHα_cd : ContDiffOn ℝ ∞ (H α) (Metric.ball (0 : Euc4) r_H) :=
    hH_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hα_H, hx⟩
  have hfd_close_α : ∀ x : Euc4, ‖x‖ ≤ δ_c → ‖fderiv ℝ (H α) x - L₀‖ ≤ ε₀ := fun x hx => by
    have hxH : x ∈ Metric.ball (0 : Euc4) r_H :=
      mem_ball_zero_iff.mpr (hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrH)))
    rw [hD1_eq α hα_H x hxH, ← hD1_0]
    have hdist : dist (α, x) (0, 0) < δ_p := by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · rw [dist_zero_right]; exact (mem_ball_zero_iff.mp hα).trans_le ((min_le_right _ _).trans (by linarith))
      · rw [dist_zero_right]; exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδp0))
    have hlt := hδp_close hdist
    rw [dist_eq_norm] at hlt; exact hlt.le
  have hB1_α : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ (H α) x‖ ≤ M1 := fun x hx => by
    rw [hD1_eq α hα_H x (Metric.closedBall_subset_ball (half_lt_self hrH) hx)]
    exact (hB1 (α, x) ⟨Metric.ball_subset_closedBall hα, hx⟩).trans (le_max_right _ _)
  have hB2_α : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ (fderiv ℝ (H α)) x‖ ≤ M2 := fun x hx => by
    rw [hD2_eq α hα_H x (Metric.closedBall_subset_ball (half_lt_self hrH) hx)]
    have h1 := hB2' (α, x) ⟨Metric.ball_subset_closedBall hα, hx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_right _ _)
  let ρ_max : ℝ := min r (r * ε₀ / (2 * M1 * (3 + 1)))
  refine ⟨ρ_max, lt_min hr0 (by positivity), min_le_left _ _, fun ρ hρ0 hρle => ?_⟩
  obtain ⟨_, hHsc_cd, hHsc_close⟩ :=
    swP1MidJ_hadamard_rescaled_of_bounds (H := H α) (L₀ := L₀) (R_dom := 3) (ε := ε_H)
      hrH hδc0 (min_le_left _ _) hM1 hM2 (by norm_num) hεH_pos
      hHα_cd (hH0 α hα_H) (hH2_zero α hα_H) hfd_close_α hB1_α hB2_α r hr0 hrle ρ hρ0 hρle
  let H_sc : Euc4 → Euc4 := fun z =>
    let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
    euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H α z'), ρ⁻¹ • euc4SndCLM (H α z'))
  let Θ_sc : Euc4 → Euc4 := fun z => Φ z + χ4 z • (H_sc z - L z)
  let D_out : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  have hDout_bij : Function.Bijective D_out := by
    let D_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
    have hinj : Function.Injective D_out := Function.LeftInverse.injective (g := D_inv) fun x => by
      simp only [D_inv, D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply, swP1MidJ_euc4SndCLM_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr0.ne', inv_mul_cancel₀ hρ0.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Θ : Euc4 → Euc4 := fun z => D_out (Θ_sc z)
  have hUcol_ball3 : U_col ⊆ Metric.closedBall (0 : Euc4) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hpr := swP1MidJ_norm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr; linarith [hz.2.1, hz.2.2]
  have hUcol_ball4 : U_col ⊆ Metric.ball (0 : Euc4) (3 + 1) :=
    fun z hz => Metric.closedBall_subset_ball (by norm_num) (hUcol_ball3 hz)
  have hΘsc_cd : ContDiffOn ℝ ∞ Θ_sc U_col :=
    (hΦ_cd.mono hUcol_ne0).add (hχ4_cd.smul ((hHsc_cd.mono hUcol_ball4).sub L.contDiff.contDiffOn))
  have hΘsc_close : ∀ z ∈ Metric.cthickening δ_nbhd K_col,
      ‖Θ_sc z - Φ z‖ < ε_stab ∧ ‖fderiv ℝ Θ_sc z - fderiv ℝ Φ z‖ < ε_stab := fun z hz => by
    have hzU : z ∈ U_col := hK1_sub hz
    obtain ⟨h0, h1⟩ := hHsc_close z (hUcol_ball3 hzU)
    have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
    have hεH_le : ε_H ≤ ε_stab / (4 * Mχ) := (min_le_left _ _).trans (min_le_left _ _)
    have hMχ_ge1 : (1 : ℝ) ≤ Mχ := le_max_left _ _
    constructor
    · rw [show Θ_sc z - Φ z = χ4 z • (H_sc z - L z) by dsimp only [Θ_sc]; abel,
        norm_smul, Real.norm_of_nonneg hχ_mem.1]
      have hlt : ε_H < ε_stab := hεH_le.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hε_stab, hMχ_ge1]))
      nlinarith only [hχ_mem.1, hχ_mem.2, h0, hlt, norm_nonneg (H_sc z - L z)]
    · have hΦ_d := ((hΦ_cd.mono hUcol_ne0).contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hχ_d := (hχ4_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hE_fd : HasFDerivAt (fun x => H_sc x - L x) (fderiv ℝ H_sc z - L) z :=
        ((hHsc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hUcol_ball4 hzU))).differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt
      have hfd_Θ : HasFDerivAt Θ_sc (fderiv ℝ Φ z + (χ4 z • (fderiv ℝ H_sc z - L) + (fderiv ℝ χ4 z).smulRight (H_sc z - L z))) z :=
        hΦ_d.hasFDerivAt.add (hχ_d.hasFDerivAt.smul hE_fd)
      rw [hfd_Θ.fderiv, add_sub_cancel_left]
      have ht1 : ‖(fderiv ℝ χ4 z).smulRight (H_sc z - L z)‖ ≤ Mχ * ε_H := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul ((hBχ z hz).trans (le_max_right _ _)) h0.le (norm_nonneg _) hMχ.le
      have ht2 : ‖χ4 z • (fderiv ℝ H_sc z - L)‖ ≤ 1 * ε_H := by
        rw [norm_smul, Real.norm_of_nonneg hχ_mem.1]
        exact mul_le_mul hχ_mem.2 h1.le (norm_nonneg _) zero_le_one
      have h2m : 2 * Mχ * ε_H ≤ ε_stab / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Mχ)).mp hεH_le; linarith
      have htri := norm_add_le (χ4 z • (fderiv ℝ H_sc z - L)) ((fderiv ℝ χ4 z).smulRight (H_sc z - L z))
      nlinarith only [htri, ht1, ht2, h2m, hMχ_ge1, hεH_pos, hε_stab]
  obtain ⟨hΘsc_inj, hΘsc_bij⟩ := hstab Θ_sc hΘsc_cd hΘsc_close
  refine ⟨Θ, D_out.contDiff.comp_contDiffOn hΘsc_cd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y w hy1 hy59 hw
    have hχ0 : χ4 (euc2ProdToEuc4 (y, w)) = 0 :=
      radialCollarChi_eq_zero (by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1‖ ≤ 61 / 64; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    change D_out (Φ (euc2ProdToEuc4 (y, w)) + χ4 (euc2ProdToEuc4 (y, w)) • _) = _
    rw [hχ0, zero_smul, add_zero, hΦ_lo y w hy59]
    simp [D_out, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  · intro y w hy63 hy54 hw
    have hχ1 : χ4 (euc2ProdToEuc4 (y, w)) = 1 :=
      radialCollarChi_eq_one (by change 63 / 64 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1‖; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hy63)
    have hΦL : Φ (euc2ProdToEuc4 (y, w)) = L (euc2ProdToEuc4 (y, w)) := by
      rw [hΦ_hi y w (by linarith)]; simp [L, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    change D_out (Φ (euc2ProdToEuc4 (y, w)) + χ4 (euc2ProdToEuc4 (y, w)) • (H_sc (euc2ProdToEuc4 (y, w)) - L (euc2ProdToEuc4 (y, w)))) = _
    rw [hχ1, one_smul, hΦL, add_sub_cancel]
    dsimp only [H_sc, D_out]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply, swP1MidJ_euc4SndCLM_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hr0.ne', mul_inv_cancel₀ hρ0.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · intro z hz
    have hd := (hΘsc_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub hz))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (D_out ∘ Θ_sc) z)
    rw [(D_out.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]; exact hDout_bij.comp (hΘsc_bij z hz)
  · intro z₁ hz₁ z₂ hz₂ hEq; exact hΘsc_inj hz₁ hz₂ (hDout_bij.1 hEq)
  · intro z hz h58
    have hΘ_fst : (euc4ToEuc2Prod (Θ z)).1 = r • (euc4ToEuc2Prod (Θ_sc z)).1 := by
      simp only [Θ, D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 : ‖(euc4ToEuc2Prod (Θ z)).1‖ = r * ‖(euc4ToEuc2Prod (Θ_sc z)).1‖ := by
      rw [hΘ_fst, norm_smul, Real.norm_of_nonneg hr0.le]
    rw [h1, mul_assoc]; refine mul_lt_mul_of_pos_left ?_ hr0
    by_cases h61 : ‖(euc4ToEuc2Prod z).1‖ ≤ 61 / 64
    · have heq : Θ_sc z = Φ z := by
        dsimp only [Θ_sc, χ4]; rw [swP1MidJ_euc4FstCLM_apply, radialCollarChi_eq_zero h61, zero_smul, add_zero]
      rw [heq, ← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact hΦ_sep58 _ _ h58
    · push Not at h61
      have hsep := hΦ_sep61 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 h61.le
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hsep
      have h0 := (hHsc_close z (hUcol_ball3 (hKcol_sub hz))).1
      have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
      have hdiff : ‖(euc4ToEuc2Prod (Θ_sc z)).1 - (euc4ToEuc2Prod (Φ z)).1‖ < Real.exp (-M) / 128 := by
        have hsub : (euc4ToEuc2Prod (Θ_sc z)).1 - (euc4ToEuc2Prod (Φ z)).1 = euc4FstCLM (χ4 z • (H_sc z - L z)) := by
          change euc4FstCLM (Φ z + χ4 z • (H_sc z - L z)) - euc4FstCLM (Φ z) = _; rw [map_add, add_sub_cancel_left]
        rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg hχ_mem.1]
        have hfst_le := (swP1MidJ_norm_split (H_sc z - L z)).1
        have hε_exp : ε_H ≤ Real.exp (-M) / 128 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith only [hχ_mem.1, hχ_mem.2, hfst_le, h0, hε_exp, norm_nonneg (H_sc z - L z)]
      have htri := norm_sub_norm_le (euc4ToEuc2Prod (Φ z)).1 (euc4ToEuc2Prod (Θ_sc z)).1
      rw [norm_sub_rev] at htri; linarith [Real.exp_pos (-M)]
  · intro z hz
    have h0 := (hHsc_close z (hUcol_ball3 (hKcol_sub hz))).1
    have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
    have hΘ_bd : ‖Θ_sc z‖ ≤ C_bd := by
      have h1 : ‖Θ_sc z - Φ z‖ ≤ 1 := by
        rw [show Θ_sc z - Φ z = χ4 z • (H_sc z - L z) by dsimp only [Θ_sc]; abel, norm_smul, Real.norm_of_nonneg hχ_mem.1]
        have hεhalf : ε_H ≤ 1 / 2 := min_le_right _ _
        nlinarith only [hχ_mem.1, hχ_mem.2, h0, hεhalf, norm_nonneg (H_sc z - L z)]
      have htri := norm_add_le (Φ z) (Θ_sc z - Φ z); rw [add_sub_cancel] at htri
      have hΦb : ‖Φ z‖ ≤ max 1 BΦ := (hBΦ z hz).trans (le_max_right _ _)
      dsimp only [C_bd]; linarith
    have hΘ_fst : (euc4ToEuc2Prod (Θ z)).1 = r • (euc4ToEuc2Prod (Θ_sc z)).1 := by
      simp only [Θ, D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hΘ_snd : (euc4ToEuc2Prod (Θ z)).2 = ρ • (euc4ToEuc2Prod (Θ_sc z)).2 := by
      simp only [Θ, D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        swP1MidJ_euc2ProdToEuc4CLM_apply, swP1MidJ_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    constructor
    · rw [hΘ_fst, norm_smul, Real.norm_of_nonneg hr0.le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((swP1MidJ_norm_split (Θ_sc z)).1.trans hΘ_bd) hr0.le
    · rw [hΘ_snd, norm_smul, Real.norm_of_nonneg hρ0.le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((swP1MidJ_norm_split (Θ_sc z)).2.trans hΘ_bd) hρ0.le

end UniformRadialCollarMatch

#print axioms swP1MidJ_hadamard_rescaled_of_bounds
#print axioms swP1MidJ_uniform_radial_collar_match_4d

end Poincare4DModern.Core
