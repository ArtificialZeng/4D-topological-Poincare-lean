/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4A2_UniqueWallRoot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C4A3: Exact `dβ` Cancellation, `deriv ru_f u_star < 0`, & Real-Wall Neighborhood
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4A3_RuDerivAndNhd4D`)

Proves `swFinalA0C4_ru_deriv_neg_and_nhd`: exact cancellation of `dβ` in `deriv (ru ∘ V) u_star`,
giving `deriv ru_f u_star < 0` and an open interval `Icc (u_star - δ_u) (u_star + δ_u)` with
`ContDiffOn ℝ ∞`, `StrictAntiOn ru_f`, `|g₁| < 1/2`, and `u ≤ (5/4) * d_fade (z₂ u)`.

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

section RuDerivAndNhd

/-- Exact `dβ` cancellation yielding `deriv (ru ∘ V) u_star < 0` and an open real-wall chart neighborhood. -/
theorem swFinalA0C4_ru_deriv_neg_and_nhd {c_tot α ρ : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {u_star : ℝ} (hu : u_star ∈ Ioo (1 / 256 : ℝ) (3 / 256))
    (hz : swFinalA0C4Z2 u_star ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hroot : (swFinalA0C4V c_tot u_star) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot u_star) 1))
    (sgn : Bool) :
    let ru_f : ℝ → ℝ := fun u => swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot u)
    let g1_f : ℝ → ℝ := fun u => swFinalA0C3ParWallG1 α ρ sgn (swFinalA0C4V c_tot u)
    let vn_f : ℝ → Euc 2 := fun u => normalStripMap α ρ (swarmParFlipV1 sgn (swFinalA0C4V c_tot u))
    deriv ru_f u_star < 0 ∧
    ∃ δ_u : ℝ, 0 < δ_u ∧
      Icc (u_star - δ_u) (u_star + δ_u) ⊆ Ioo (1 / 256 : ℝ) (3 / 256) ∧
      ContDiffOn ℝ ∞ ru_f (Ioo (u_star - δ_u) (u_star + δ_u)) ∧
      ContDiffOn ℝ ∞ g1_f (Ioo (u_star - δ_u) (u_star + δ_u)) ∧
      StrictAntiOn ru_f (Icc (u_star - δ_u) (u_star + δ_u)) ∧
      (∀ u ∈ Icc (u_star - δ_u) (u_star + δ_u),
        swFinalA0C4Z2 u ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
        u ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 u) ∧
        1 / 2 < swFinalA0C4W3 u ∧ swFinalA0C4W3 u < swFinalA0C4Z2 u ∧
        -(vn_f u 0 + vn_f u 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64) ∧
        |-(vn_f u 0 + vn_f u 1) - (Real.cos α - Real.sin α)| ≤ 1 / 128 ∧
        deriv ru_f u < 0) := by
  intro ru_f g1_f vn_f
  obtain ⟨hw_gt, hw_lt, _, dP, _, hP_d, _, hdP_neg⟩ := swFinalA0C4_wallRoot_deriv_neg hc0 hc16 hu hz hroot
  have hvf_eq (u : ℝ) : (swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 0 = (swFinalA0C4V c_tot u) 0 ∧
      |(swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1| = |(swFinalA0C4V c_tot u) 1| := by
    cases sgn <;> simp [swarmParFlipV1]
  have hvf_cd : ContDiff ℝ ∞ (fun u => swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) := by
    cases sgn
    · change ContDiff ℝ ∞ (swFinalA0C4V c_tot); exact swFinalA0C4V_contDiff c_tot
    · have h1 : (fun u => swarmParFlipV1 true (swFinalA0C4V c_tot u)) =
          fun u => WithLp.toLp 2 ![(swFinalA0C4V c_tot u) 0, -((swFinalA0C4V c_tot u) 1)] := by
        funext u; simp [swarmParFlipV1]
      rw [h1]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (swFinalA0C4V_contDiff c_tot)
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (swFinalA0C4V_contDiff c_tot)).neg
  have hvn_cd : ContDiff ℝ ∞ vn_f := (contDiff_normalStripMap α ρ).comp hvf_cd
  have hβ_cd : ContDiff ℝ ∞ (fun u => α + ρ * stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_stripAngle.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hvf_cd)))
  set β₀ := α + ρ * stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u_star)) 1)
  have hv1_abs : |(swFinalA0C4V c_tot u_star) 1| < 1 := by
    have hrv_sq := Real.sq_sqrt (by positivity : 0 ≤ swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2)
    have hrv_gt1 : 1 < Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) := by
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2), hz.1, sq_nonneg (swFinalA0C4W3 u_star)]
    have hrv_lt2 : Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) < 2 := by
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2), hz.2, hw_lt, hw_gt]
    have hfac_le : 1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) - 1) ≤ 17 / 16 := by nlinarith
    have hw_div : swFinalA0C4W3 u_star / Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) < 4 / 5 := by
      rw [div_lt_iff₀ (by linarith)]
      have hsq : swFinalA0C4W3 u_star ^ 2 < (4 / 5 : ℝ) ^ 2 * (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) := by
        nlinarith [hw_lt, hz.1]
      nlinarith [Real.sqrt_nonneg (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2), hw_gt]
    have hfac_pos : 0 < 1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) - 1) := by nlinarith
    have hdiv_pos : 0 < swFinalA0C4W3 u_star / Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) :=
      div_pos (by linarith) (by linarith)
    change |(1 + c_tot * (Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2) - 1)) *
      (swFinalA0C4W3 u_star / Real.sqrt (swFinalA0C4Z2 u_star ^ 2 + swFinalA0C4W3 u_star ^ 2))| < 1
    rw [abs_of_pos (mul_pos hfac_pos hdiv_pos)]; nlinarith
  have hβ_close : |β₀ - α| < 1 / 400 := by
    have h1 : |β₀ - α| = ρ * |stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u_star)) 1)| := by
      dsimp [β₀]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ0]
    rw [h1]
    have h2 := abs_stripAngle_le ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u_star)) 1)
    rw [(hvf_eq u_star).2] at h2
    have hsq2 : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    nlinarith [abs_nonneg ((swFinalA0C4V c_tot u_star) 1), abs_nonneg (stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u_star)) 1))]
  have hβ_abs : |β₀| < 1 / 100 := by
    have htri := abs_sub_abs_le_abs_sub β₀ α
    rw [abs_of_pos hα0] at htri; linarith
  have hP0 : (swFinalA0C4V c_tot u_star) 0 * stripDeriv ((swFinalA0C4V c_tot u_star) 1) = -1 :=
    (swFinalA0C4_wall_equiv (u₁ := u_star) hc0).2.mpr hroot
  have hstrip_even (y : ℝ) : stripDeriv (-y) = stripDeriv y := by unfold stripDeriv; simp
  have hvn0_eq (u : ℝ) : vn_f u 0 =
      ((swFinalA0C4V c_tot u) 0 * stripDeriv ((swFinalA0C4V c_tot u) 1)) *
        Real.cos (α + ρ * stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1)) := by
    dsimp [vn_f, normalStripMap]; cases sgn <;> simp [swarmParFlipV1, hstrip_even] <;> ring
  have hvn1_eq (u : ℝ) : vn_f u 1 = Real.sin (α + ρ * stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1)) := rfl
  have hy0_eq : -(vn_f u_star 0 + vn_f u_star 1) = Real.cos β₀ - Real.sin β₀ := by
    rw [hvn0_eq u_star, hvn1_eq u_star, hP0]; ring
  have hy0_close : |-(vn_f u_star 0 + vn_f u_star 1) - (Real.cos α - Real.sin α)| < 1 / 128 := by
    rw [hy0_eq]
    have h1 : |(Real.cos β₀ - Real.sin β₀) - (Real.cos α - Real.sin α)| ≤ |Real.cos β₀ - Real.cos α| + |Real.sin β₀ - Real.sin α| := by
      have : (Real.cos β₀ - Real.sin β₀) - (Real.cos α - Real.sin α) = (Real.cos β₀ - Real.cos α) - (Real.sin β₀ - Real.sin α) := by ring
      rw [this]; exact abs_sub _ _
    have h2 : |Real.cos β₀ - Real.cos α| ≤ |β₀ - α| := by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul β₀ α
    have h3 : |Real.sin β₀ - Real.sin α| ≤ |β₀ - α| := by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul β₀ α
    linarith
  have hy0_Ioo : -(vn_f u_star 0 + vn_f u_star 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64) :=
    (swFinalA0C3_cos_add_sin_inv_close_neg_alpha hα0 hα hy0_close.le).1
  have htw0_eq : swFinalA0C3CosAddSinInv (-(vn_f u_star 0 + vn_f u_star 1)) = -β₀ := by
    rw [hy0_eq, show Real.cos β₀ - Real.sin β₀ = Real.cos (-β₀) + Real.sin (-β₀) by rw [Real.cos_neg, Real.sin_neg]; ring]
    exact swFinalA0C3_cos_add_sin_inv_left (by rw [abs_neg]; linarith)
  -- Differentiate `ru_f` at `u_star`: `dβ` cancels identically!
  have hβ_d := (hβ_cd.differentiable (by simp) u_star).hasDerivAt
  set dβ := deriv (fun u => α + ρ * stripAngle ((swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1)) u_star
  have hvn0_d : HasDerivAt (fun u => vn_f u 0) (dP * Real.cos β₀ + Real.sin β₀ * dβ) u_star := by
    have h1 := hP_d.mul ((Real.hasDerivAt_cos β₀).comp u_star hβ_d)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall hvn0_eq)).congr_deriv ?_; dsimp [Function.comp_def]; rw [hP0]; ring
  have hvn1_d : HasDerivAt (fun u => vn_f u 1) (Real.cos β₀ * dβ) u_star := by
    have h1 := (Real.hasDerivAt_sin β₀).comp u_star hβ_d
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall hvn1_eq)).congr_deriv ?_; ring
  have hy_d : HasDerivAt (fun u => -(vn_f u 0 + vn_f u 1)) (-(dP * Real.cos β₀ + (Real.sin β₀ + Real.cos β₀) * dβ)) u_star := by
    convert (hvn0_d.add hvn1_d).neg using 1; ring
  have htw_d : HasDerivAt (fun u => swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1)))
      ((Real.cos β₀ + Real.sin β₀)⁻¹ * (-(dP * Real.cos β₀ + (Real.sin β₀ + Real.cos β₀) * dβ))) u_star := by
    have h1 := (swFinalA0C3_cos_add_sin_inv_hasDerivAt ⟨by linarith [hy0_Ioo.1], by linarith [hy0_Ioo.2]⟩).comp u_star hy_d
    rw [htw0_eq, Real.cos_neg, Real.sin_neg, sub_neg_eq_add] at h1; exact h1
  set dtw := (Real.cos β₀ + Real.sin β₀)⁻¹ * (-(dP * Real.cos β₀ + (Real.sin β₀ + Real.cos β₀) * dβ))
  have hnum_d : HasDerivAt (fun u => 1 + (vn_f u 0 - vn_f u 1) / 64)
      ((dP * Real.cos β₀ + (Real.sin β₀ - Real.cos β₀) * dβ) / 64) u_star := by
    convert ((hvn0_d.sub hvn1_d).div_const 64).const_add 1 using 1; ring
  have hden_d : HasDerivAt (fun u =>
      1 - (Real.cos (swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1))) -
        Real.sin (swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1)))) / 64)
      ((Real.cos β₀ - Real.sin β₀) * dtw / 64) u_star := by
    have hcs1 : HasDerivAt (fun x => Real.cos x - Real.sin x) (-Real.sin (-β₀) - Real.cos (-β₀))
        (swFinalA0C3CosAddSinInv (-(vn_f u_star 0 + vn_f u_star 1))) := by
      rw [htw0_eq]; exact (Real.hasDerivAt_cos (-β₀)).sub (Real.hasDerivAt_sin (-β₀))
    have hcs := hcs1.comp u_star htw_d
    have h2 := (hcs.div_const 64).const_sub 1
    refine h2.congr_deriv ?_; rw [Real.cos_neg, Real.sin_neg]; ring
  have hcos_gt : 9 / 10 < Real.cos β₀ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := β₀)
    have h2 : β₀ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hβ_abs, abs_nonneg β₀]
    linarith
  have hsin_abs : |Real.sin β₀| < 1 / 100 := lt_of_le_of_lt Real.abs_sin_le_abs hβ_abs
  have hcs_pos : 0 < Real.cos β₀ + Real.sin β₀ := by linarith [(abs_lt.mp hsin_abs).1]
  have hden0_pos : 0 < 1 - (Real.cos β₀ + Real.sin β₀) / 64 := by linarith [Real.cos_le_one β₀, (abs_lt.mp hsin_abs).2]
  have hnum0_eq : 1 + (vn_f u_star 0 - vn_f u_star 1) / 64 = 1 - (Real.cos β₀ + Real.sin β₀) / 64 := by
    rw [hvn0_eq u_star, hvn1_eq u_star, hP0]; ring
  have hden0_eq : 1 - (Real.cos (swFinalA0C3CosAddSinInv (-(vn_f u_star 0 + vn_f u_star 1))) -
      Real.sin (swFinalA0C3CosAddSinInv (-(vn_f u_star 0 + vn_f u_star 1)))) / 64 =
      1 - (Real.cos β₀ + Real.sin β₀) / 64 := by
    rw [htw0_eq, Real.cos_neg, Real.sin_neg]; ring
  have hru_d : HasDerivAt ru_f (dP * Real.cos β₀ ^ 2 / (32 * (1 - (Real.cos β₀ + Real.sin β₀) / 64) * (Real.cos β₀ + Real.sin β₀))) u_star := by
    have hq : HasDerivAt ru_f _ u_star := hnum_d.div hden_d (by rw [hden0_eq]; exact hden0_pos.ne')
    refine hq.congr_deriv ?_
    rw [hnum0_eq, hden0_eq]; dsimp [dtw]; field_simp [hden0_pos.ne', hcs_pos.ne']; ring
  have hdru_neg : deriv ru_f u_star < 0 := by
    rw [hru_d.deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdP_neg (sq_pos_of_pos (by linarith))) (by positivity)
  -- Open neighborhood `O₀` around `u_star`:
  have htw_cd_on : ContDiffOn ℝ ∞ (fun u => swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1)))
      {u : ℝ | -(vn_f u 0 + vn_f u 1) ∈ Ioo (-(6 / 5 : ℝ)) (6 / 5)} :=
    swFinalA0C3_cos_add_sin_inv_contDiffOn.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hvn_cd).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hvn_cd)).neg.contDiffOn)
      fun _ h => h
  let O₀ : Set ℝ := {u : ℝ | u ∈ Ioo (1 / 256 : ℝ) (3 / 256) ∧
      swFinalA0C4Z2 u ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
      1 / 2 < swFinalA0C4W3 u ∧ swFinalA0C4W3 u < swFinalA0C4Z2 u ∧
      -(vn_f u 0 + vn_f u 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64) ∧
      |-(vn_f u 0 + vn_f u 1) - (Real.cos α - Real.sin α)| < 1 / 128}
  have hO0_open : IsOpen O₀ :=
    isOpen_Ioo.inter ((isOpen_Ioo.preimage swFinalA0C4Z2_contDiff.continuous).inter
      ((isOpen_lt continuous_const swFinalA0C4W3_contDiff.continuous).inter
        ((isOpen_lt swFinalA0C4W3_contDiff.continuous swFinalA0C4Z2_contDiff.continuous).inter
          ((isOpen_Ioo.preimage ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvn_cd.continuous).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvn_cd.continuous)).neg)).inter
            (isOpen_lt (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvn_cd.continuous).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvn_cd.continuous)).neg.sub continuous_const).abs) continuous_const)))))
  have hu_O0 : u_star ∈ O₀ := ⟨hu, hz, hw_gt, hw_lt, hy0_Ioo, hy0_close⟩
  have hO0_sub : O₀ ⊆ {u : ℝ | -(vn_f u 0 + vn_f u 1) ∈ Ioo (-(6 / 5 : ℝ)) (6 / 5)} := fun u h =>
    ⟨by linarith [h.2.2.2.2.1.1], by linarith [h.2.2.2.2.1.2]⟩
  have hru_cd_O0 : ContDiffOn ℝ ∞ ru_f O₀ := by
    have htw_O0 := htw_cd_on.mono hO0_sub
    have hnum_cd : ContDiffOn ℝ ∞ (fun u => 1 + (vn_f u 0 - vn_f u 1) / 64) O₀ :=
      (contDiff_const.add ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hvn_cd).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hvn_cd)).div_const 64)).contDiffOn
    have hden_cd : ContDiffOn ℝ ∞ (fun u => 1 - (Real.cos (swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1))) -
        Real.sin (swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1)))) / 64) O₀ :=
      contDiffOn_const.sub (((Real.contDiff_cos.comp_contDiffOn htw_O0).sub (Real.contDiff_sin.comp_contDiffOn htw_O0)).div_const 64)
    refine hnum_cd.div hden_cd fun u _ => ?_
    have h1 := Real.abs_cos_le_one (swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1)))
    have h2 := Real.abs_sin_le_one (swFinalA0C3CosAddSinInv (-(vn_f u 0 + vn_f u 1)))
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hg1_cd_O0 : ContDiffOn ℝ ∞ g1_f O₀ := by
    have htw_O0 := htw_cd_on.mono hO0_sub
    refine contDiffOn_const.mul ((ContDiffOn.comp (t := Ioo (-1 : ℝ) 1)
      (fun x hx => (Real.contDiffAt_arcsin hx.1.ne' hx.2.ne).contDiffWithinAt)
      (contDiffOn_const.mul htw_O0) fun u huO => ?_).sub contDiffOn_const)
    have hlt := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo huO.2.2.2.2.1
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hdru_cont : ContinuousAt (deriv ru_f) u_star :=
    ((hru_cd_O0.deriv_of_isOpen hO0_open (m := 0) (by norm_cast)).continuousOn).continuousAt (hO0_open.mem_nhds hu_O0)
  have hO1_nhd : {u : ℝ | u ∈ O₀ ∧ deriv ru_f u < 0} ∈ 𝓝 u_star :=
    Filter.inter_mem (hO0_open.mem_nhds hu_O0) (hdru_cont.preimage_mem_nhds (Iio_mem_nhds hdru_neg))
  obtain ⟨r₁, hr10, hr1⟩ := Metric.mem_nhds_iff.mp hO1_nhd
  have hmem_Icc (u : ℝ) (huI : u ∈ Icc (u_star - r₁ / 2) (u_star + r₁ / 2)) : u ∈ O₀ ∧ deriv ru_f u < 0 :=
    hr1 (by rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [huI.1], by linarith [huI.2]⟩)
  refine ⟨hdru_neg, r₁ / 2, half_pos hr10,
    fun u huI => (hmem_Icc u huI).1.1,
    hru_cd_O0.mono fun u huI => (hmem_Icc u ⟨huI.1.le, huI.2.le⟩).1,
    hg1_cd_O0.mono fun u huI => (hmem_Icc u ⟨huI.1.le, huI.2.le⟩).1, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hru_cd_O0.continuousOn.mono fun u huI => (hmem_Icc u huI).1) fun u huI => ?_
    rw [interior_Icc] at huI; exact (hmem_Icc u ⟨huI.1.le, huI.2.le⟩).2
  · intro u huI
    have hmem := hmem_Icc u huI
    have hu_le : u ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 u) := by
      have hd0 : 0 < swFinalA0C4DFade (swFinalA0C4Z2 u) :=
        lt_of_lt_of_le (by unfold swFinalA0C4RhoS; norm_num) (swFinalA0C4DFade_pos _)
      have hw : u / swFinalA0C4DFade (swFinalA0C4Z2 u) < 5 / 4 := lt_trans hmem.1.2.2.2.1 (by linarith [hmem.1.2.1.2])
      exact ((div_lt_iff₀ hd0).mp hw).le
    exact ⟨hmem.1.2.1, hu_le, hmem.1.2.2.1, hmem.1.2.2.2.1, hmem.1.2.2.2.2.1, hmem.1.2.2.2.2.2.le, hmem.2⟩

end RuDerivAndNhd

#print axioms Poincare4DModern.Core.swFinalA0C4_ru_deriv_neg_and_nhd

end Poincare4DModern.Core
