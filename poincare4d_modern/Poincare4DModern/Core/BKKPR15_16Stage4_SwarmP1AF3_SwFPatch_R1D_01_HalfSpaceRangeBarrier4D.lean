/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_06A_BPartnerDockWithSeamAndFormula4D

/-!
# R1-D Slice 1: Opposite-Half-Space Range Barrier (`SwFPatch_R1D_01_HalfSpaceRangeBarrier4D`)
Compact (`≤ 20 KB`) core obstruction:
1. `swFPatchR1D_realWallModel_fst0_pos`: `0 < swCaseAAltRealWallModel θ θ₀ e ![r_u, w, n₀, n₁] 0`
   for all `|θ| ≤ 3/4, |w| ≤ 2` and arbitrary `θ₀, e, r_u, n₀, n₁ : ℝ` (covering both frozen `SwFinal_98B`
   and `SwFinal_GroupA0C2.swFinalA0CShiftedRealWallChart`).
2. `swFPatchR1D_parTorus_w1_upperBand_not_mem_realWallChart`: every `.parallelTorus` dock point at
   `69/200 ≤ w₁ ≤ 3/8` (e.g. `w₁ = 9/25`, strictly inside `|w₁| < 3/8`) has strictly negative `0`-th
   coordinate inside `Metric.ball 0 4`, hence cannot equal `swCaseAAltRealWallChart Qv l' θ_c θ₀ e ![ru, ww, n₀, n₁]`
   for ANY corner `l'`, `|θ_c| ≤ 3/4`, `θ₀, e`, `0 < ru ≤ 3/2`, `|ww| ≤ 2`, and `n₀, n₁ : ℝ`.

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

section HalfSpaceObstruction

/-- Every point of `swCaseAAltRealWallModel` with `|θ| ≤ 3/4, |w| ≤ 2` has strictly positive `0`-th coordinate. -/
theorem swFPatchR1D_realWallModel_fst0_pos
    {θ θ₀ e r_u w n₀ n₁ : ℝ} (hθ : |θ| ≤ 3 / 4) (hw : |w| ≤ 2) :
    0 < swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![r_u, w, n₀, n₁]) 0 := by
  let z : Euc4 := WithLp.toLp 2 ![r_u, w, n₀, n₁]
  let w₀ : ℝ := w * (Real.cos (θ + e * n₁) / Real.cos θ)
  let w₁ : ℝ := Real.sin (θ + e * n₁)
  have hcosθ : (23 / 32 : ℝ) ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith
  have hw₀_lt : |w₀| < 3 := by
    dsimp only [w₀]; rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.cos θ)]
    have hdiv : |Real.cos (θ + e * n₁)| / Real.cos θ ≤ 1 / (23 / 32) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.abs_cos_le_one (θ + e * n₁)]
    linarith [mul_le_mul hw hdiv (div_nonneg (abs_nonneg _) (by linarith)) (by norm_num)]
  have harg_lt : |w₀ / 8| < 3 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsh_lt : |swarmShiftAngle (w₀ / 8)| < Real.pi / 2 := by
    unfold swarmShiftAngle
    have h1 := abs_add_le (w₀ / 8 + 1 / 16) (-((7 / 8 : ℝ) * Real.sin (w₀ / 8)))
    have h2 := abs_add_le (w₀ / 8) (1 / 16)
    have hsin : |(7 / 8 : ℝ) * Real.sin (w₀ / 8)| < (7 / 8) * (3 / 8) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]; nlinarith [Real.abs_sin_le_abs (x := w₀ / 8)]
    rw [abs_neg] at h1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at h2
    have hsub : w₀ / 8 + 1 / 16 - 7 / 8 * Real.sin (w₀ / 8) = w₀ / 8 + 1 / 16 + -(7 / 8 * Real.sin (w₀ / 8)) := by ring
    rw [hsub]; linarith [Real.pi_gt_three]
  have hrad_pos : 0 < 1 - (Real.cos (w₁ / 8) + Real.sin (w₁ / 8)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (w₁ / 8))).2, (abs_le.mp (Real.abs_sin_le_one (w₁ / 8))).2]
  have h0_eq : swCaseAAltRealWallModel θ θ₀ e z 0 =
      (1 - (Real.cos (w₁ / 8) + Real.sin (w₁ / 8)) / 64) * Real.cos (swarmShiftAngle (w₀ / 8)) := by
    simp [swCaseAAltRealWallModel, swarmMeridianBExt, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod, rotAngle2D, torusBaseE0, z, w₀, w₁]
  rw [h0_eq]; exact mul_pos hrad_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hsh_lt))

private lemma swFPatchR1D_stepAngle_iter_upperArc {α₀ : ℝ} (hlo : 1 / 4 ≤ α₀) (hhi : α₀ ≤ 3 / 8) :
    ∀ k ≤ swarmStepCount, (swarmStepAngleC 1)^[k] (Real.pi + α₀) = Real.pi + α₀ + (k : ℝ) * swarmStepT := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk; rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
    set a : ℝ := Real.pi + α₀ + (k : ℝ) * swarmStepT
    have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
      unfold swarmStepT; field_simp [(Nat.cast_pos.mpr swarmStepCount_pos).ne']
    have hkt_lt : (k : ℝ) * swarmStepT < swarmParBeta := by
      rw [← hNT]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) swarmStepT_pos
    have hkt_nn : 0 ≤ (k : ℝ) * swarmStepT := mul_nonneg (Nat.cast_nonneg k) swarmStepT_pos.le
    set t : ℝ := 2 * Real.pi - a
    have ht_lo : 0 ≤ t := by dsimp only [t, a]; linarith [swarmParBeta_bounds.2]
    have ht_hi : t ≤ Real.pi - 1 / 4 := by dsimp only [t, a]; linarith
    have hcos_a : Real.cos a = Real.cos t := by
      rw [show a = 2 * Real.pi - t by dsimp only [t]; ring, Real.cos_two_pi_sub]
    have hcos_ge : -(974 / 1000 : ℝ) ≤ Real.cos a := by
      rw [hcos_a]
      have hmono := Real.strictAntiOn_cos.antitoneOn
        ⟨ht_lo, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
      rw [Real.cos_pi_sub] at hmono; linarith [cos_quarter_lt]
    unfold swarmStepAngleC; rw [mul_one, swarmStepBump_one_of_ge hcos_ge, mul_one]; dsimp only [a]; push_cast; ring

private lemma swFPatchR1D_parTorusMap_upperBand_fst0_neg
    (sgn : Bool) {α ρ w₁ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hw1_lo : 69 / 200 ≤ w₁) (hw1_hi : w₁ ≤ 3 / 8)
    (φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    let θ := rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0
    swarmParTorusMap sgn α ρ (torusThickMap θ φ.1 v) 0 < 0 ∧
    swarmParTorusMap sgn α ρ (torusThickMap θ φ.1 v) ∈ Metric.ball (0 : Euc4) 4 := by
  intro θ; set α₀ : ℝ := swV3BGlue06ThetaAng w₁
  have hα₀_lo : 1 / 4 ≤ α₀ := by dsimp only [α₀]; unfold swV3BGlue06ThetaAng; linarith
  have hα₀_hi : α₀ ≤ 3 / 8 := by dsimp only [α₀]; unfold swV3BGlue06ThetaAng; linarith
  have hθn : ‖θ‖ = 1 := by dsimp only [θ]; rw [norm_rotAngle2D, norm_torusAntiE0]
  obtain ⟨happ, hp1, hp2, hθ''n, hφ''n⟩ := r2b_swarmParTorusMap_apply_open sgn hα hρ0 hρ
    hθn (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hθ_base : θ = rotAngle2D (Real.pi + α₀) torusBaseE0 := by
    change rotAngle2D α₀ torusAntiE0 = _; rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  have hθ0_le : θ 0 ≤ 0 := by
    have hcp : 0 < Real.cos α₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    change (rotAngle2D α₀ torusAntiE0) 0 ≤ 0; rw [rotAngle2D_torusAntiE0]; simp; linarith
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT; field_simp [(Nat.cast_pos.mpr swarmStepCount_pos).ne']
  set α₁ : ℝ := α₀ + swarmParZeroAngle
  have hα₁_lo : -(1 / 4 : ℝ) < α₁ := by dsimp only [α₁]; linarith [swarmParZeroAngle_bounds.1]
  have hα₁_hi : α₁ < -(1 / 40 : ℝ) := by dsimp only [α₁]; linarith [swarmParZeroAngle_bounds.2]
  have hpunc_eq : swarmPuncDiskDiffeo2D.toEquiv θ = rotAngle2D α₁ torusBaseE0 := by
    change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv (swarmPinchAtE0Disk2D θ) = _
    rw [swarmPinchAtE0Disk2D_eq_id_of_nonpos hθ0_le, SmoothEucDiffeo.iterate_apply, hθ_base,
      r2b_swarmStepDisk2D_iter_sphere, swFPatchR1D_stepAngle_iter_upperArc hα₀_lo hα₀_hi _ le_rfl, hNT,
      show Real.pi + α₀ + swarmParBeta = α₁ + 2 * Real.pi by dsimp only [α₁]; unfold swarmParBeta; ring,
      rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpinch_id : ∀ lam : ℝ, swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv θ) =
      rotAngle2D α₁ torusBaseE0 := fun lam => by
    rw [hpunc_eq]; exact swarmNarrowPinchMap_eq_id_of_nonneg (by
      rw [rotAngle2D_torusBaseE0]
      simpa using (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le)
  have hneg_eq : -(rotAngle2D α₁ torusBaseE0) = rotAngle2D (Real.pi + α₁) torusBaseE0 := by
    rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  have hsh_neg : Real.cos (swarmShiftAngle (Real.pi + α₁)) < 0 := by
    have hsin_abs : |Real.sin α₁| ≤ 1 / 4 := (Real.abs_sin_le_abs).trans (by rw [abs_of_neg (by linarith)]; linarith)
    set ψ : ℝ := α₁ + 1 / 16 + (7 / 8 : ℝ) * Real.sin α₁
    have hsh_eq : swarmShiftAngle (Real.pi + α₁) = ψ + Real.pi := by
      unfold swarmShiftAngle; rw [Real.sin_add]; simp; dsimp only [ψ]; ring
    have hψ_abs : |ψ| < Real.pi / 2 := by
      have hs1 := abs_le.mp hsin_abs; rw [abs_lt]; constructor <;> dsimp only [ψ] <;> linarith [Real.pi_gt_three]
    rw [hsh_eq, Real.cos_add_pi]; linarith [Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ_abs)]
  constructor
  · rw [happ, hpinch_id, hneg_eq, swarmAngleShift2D_rotBase]
    have h0_eq : (euc2ProdToEuc4
        ((1 + ((normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 + (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1) / 64) •
          rotAngle2D (swarmShiftAngle (Real.pi + α₁)) torusBaseE0,
         (1 + ((normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 - (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1) / 64) •
          swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgn v))
            (swarmPuncDiskDiffeo2D.toEquiv φ.1)))) 0 =
        (1 + ((normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 + (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1) / 64) *
          Real.cos (swarmShiftAngle (Real.pi + α₁)) := by simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    rw [h0_eq]; exact mul_neg_of_pos_of_neg hp1 hsh_neg
  · rw [happ, mem_ball_zero_iff]
    set vf := swarmParFlipV1 sgn v; set vn := normalStripMap α ρ vf
    have hvf0 : |vf 0| < 5 / 4 := by dsimp only [vf]; rwa [swarmParFlipV1_apply0]
    have hsd := stripDeriv_bounds (vf 1)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hvn0 : |vn 0| < 2 := by
      change |vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1)| < 2
      have hsd_pos : 0 < stripDeriv (vf 1) := lt_of_lt_of_le zero_lt_one hsd.1
      rw [abs_mul, abs_mul, abs_of_pos hsd_pos]
      have h1 := mul_le_of_le_one_right (abs_nonneg (vf 0)) (Real.abs_cos_le_one (α + ρ * stripAngle (vf 1)))
      nlinarith [hsd.2, hsq2, hvf0, abs_nonneg (vf 0), hsd_pos]
    have hvn1 : |vn 1| ≤ 1 := Real.abs_sin_le_one _
    set a_v : Euc 2 := (1 + (vn 0 + vn 1) / 64) •
      swarmAngleShift2D (-swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ))
    set b_v : Euc 2 := (1 + (vn 0 - vn 1) / 64) •
      swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ.1))
    have ha_n : ‖a_v‖ < 2 := by
      dsimp only [a_v]; rw [norm_smul, Real.norm_of_nonneg hp1.le, norm_swarmAngleShift2D, norm_neg, hθ''n, mul_one]
      linarith [(abs_lt.mp hvn0).2, (abs_le.mp hvn1).2]
    have hb_n : ‖b_v‖ < 2 := by
      dsimp only [b_v]; rw [norm_smul, Real.norm_of_nonneg hp2.le, norm_swarmAngleShift2D, norm_neg, hφ''n, mul_one]
      linarith [(abs_lt.mp hvn0).2, (abs_le.mp hvn1).1]
    have hsq : ‖euc2ProdToEuc4 (a_v, b_v)‖ ^ 2 = ‖a_v‖ ^ 2 + ‖b_v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]; simp [euc2ProdToEuc4]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a_v, b_v)), norm_nonneg a_v, norm_nonneg b_v]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Real-Wall-Chart Range Obstruction**: no `.parallelTorus` dock point at `w₁ ∈ [69/200, 3/8]` lies in
`swCaseAAltRealWallChart` for any `l', |θ_c| ≤ 3/4, θ₀, e, 0 < ru ≤ 3/2, |ww| ≤ 2, n₀, n₁ : ℝ`. -/
theorem swFPatchR1D_parTorus_w1_upperBand_not_mem_realWallChart
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    {w₁ : ℝ} (hw1_lo : 69 / 200 ≤ w₁) (hw1_hi : w₁ ≤ 3 / 8)
    (φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hLift_eq : (S1.t k).torusMap j (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v) =
      (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
        (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v)) :
    ∀ (l' : Qv.Q.S.κ) (θ_c θ₀ e ru ww n₀ n₁ : ℝ), |θ_c| ≤ 3 / 4 → 0 < ru → ru ≤ 3 / 2 → |ww| ≤ 2 →
      (S1.t k).torusMap j (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v) ≠
        swCaseAAltRealWallChart Qv l' θ_c θ₀ e (WithLp.toLp 2 ![ru, ww, n₀, n₁]) := by
  intro l' θ_c θ₀ e ru ww n₀ n₁ hθ hru0 hru32 hww hEq; rw [hLift_eq] at hEq
  set θ := rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0
  set zL : Euc4 := swarmParTorusMap sgn α ρ (torusThickMap θ φ.1 v)
  set zR : Euc4 := swCaseAAltRealWallModel θ_c θ₀ e (WithLp.toLp 2 ![ru, ww, n₀, n₁])
  change (Qv.Q.cornerChart l).chart.scaledEmbed zL = (Qv.Q.cornerChart l').chart.scaledEmbed zR at hEq
  obtain ⟨hL0_neg, hL_b4⟩ := swFPatchR1D_parTorusMap_upperBand_fst0_neg sgn hα hρ0 hρ hw1_lo hw1_hi φ hv0 hv1
  have hR0_pos : 0 < zR 0 := swFPatchR1D_realWallModel_fst0_pos hθ hww
  have hR_b4 : zR ∈ Metric.ball (0 : Euc4) 4 :=
    swCaseAAltRealWallModel_mem_ball4 θ_c θ₀ e _ (by change |ru| ≤ 3 / 2; rw [abs_of_pos hru0]; exact hru32)
  have hImgL := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
    ⟨zL, Metric.ball_subset_closedBall hL_b4, rfl⟩
  have hImgR := (Qv.Q.cornerChart l').chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l').scale_four.le
    ⟨zR, Metric.ball_subset_closedBall hR_b4, rfl⟩
  have hll' : l = l' := by by_contra hne; exact Set.disjoint_left.mp (hCorner_pw hne) hImgL (hEq ▸ hImgR)
  subst hll'
  have hz_eq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    (Metric.ball_subset_closedBall hL_b4) (Metric.ball_subset_closedBall hR_b4) hEq
  linarith [congrArg (fun q : Euc4 => q 0) hz_eq]

end HalfSpaceObstruction

#print axioms Poincare4DModern.Core.swFPatchR1D_realWallModel_fst0_pos
#print axioms Poincare4DModern.Core.swFPatchR1D_parTorus_w1_upperBand_not_mem_realWallChart

end Poincare4DModern.Core
