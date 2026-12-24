/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B3_FourRegionParBDocks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# R1-D Forbidden-Band Wall Clearance (`SwFPatch_R1D_02_ForbiddenBandWallClear4D`)
(`CLAUDE-CMD-42` `#559` Item 1, `≤ 30 KB`)

Resolves whether the punctured base of concrete `C` in the `w₁ ∈ [69/200, 3/8]` forbidden band
(`SwFPatch_R1D_01_HalfSpaceRangeBarrier4D`) hits `v6StepDKbB Qv`: **NO** (strictly wall-clear).

Exports:
1. `swFPatchR1D_goodTheta_forbiddenBand`: for every `69/200 ≤ w₁ ≤ 3/8`,
   `rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0 ∉ s31cParTorusBadThetaCl`.
2. `swFPatchR1D_parTorus_forbiddenBand_not_mem_v6StepDKbB`: direct half-space clearance (from
   `hCorner_pw` and `hLift_eq` alone, no `hNec` or `t_p`/`lam` bounds) showing every `.parallelTorus`
   point at `69/200 ≤ w₁ ≤ 3/8` with `|v 0|, |v 1| < 5/4` avoids `v6StepDKbB Qv`.
3. `swFPatchR1D_parB_5region_wallClear`: direct upgrade of `SwFinal_GroupA0B3.swFinalGroupA0B_parB_4region_wallClear`
   extending `3/8 ≤ |w 1|` to `w 1 ≤ -(3/8) ∨ 69/200 ≤ w 1`.
4. `swFPatchR1D_concreteC_forbiddenBand_wallClear`: for any concrete cap family `C`, any B-partner
   crossing `p`, and any punctured-base point `(u', v)` landing in `Φ_sub w` with `w ∈ swFinalGroupA4Usub`,
   `69/200 ≤ w 1 ≤ 3/8`, and `3/4 ≤ ‖euc4SndCLM w‖`, `(C x).disc.extMap (euc2ProdToEuc4 (u', v)) ∉ v6StepDKbB Qv`
   (and for `v = 0`, `(C x).disc.core u' ∉ v6StepDKbB Qv`).
5. `swFPatchR1D_unified_AB_docks_5region`: unconditional upgrade of
   `SwFinal_GroupA0B3.swFinalGroupA0B_unified_AB_docks_4region` from `(hFull, h04A)` alone, exporting
   explicit `hΦ_eval` (A and B) plus full 5-region wall clearance covering `w₁ ∈ [69/200, 3/8]`.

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

section ForbiddenBandThetaAndHalfSpace

private lemma swFPatchR1D02_stepAngle_iter_upperArc {α₀ : ℝ} (hlo : 1 / 4 ≤ α₀) (hhi : α₀ ≤ 3 / 8) :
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
      have hmono := Real.strictAntiOn_cos.antitoneOn ⟨ht_lo, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
      rw [Real.cos_pi_sub] at hmono; linarith [cos_quarter_lt]
    unfold swarmStepAngleC; rw [mul_one, swarmStepBump_one_of_ge hcos_ge, mul_one]; dsimp only [a]; push_cast; ring

private lemma swFPatchR1D02_puncDiskDiffeo_upperBand {w₁ : ℝ} (hlo : 69 / 200 ≤ w₁) (hhi : w₁ ≤ 3 / 8) :
    let θ := rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0
    let α₁ := swV3BGlue06ThetaAng w₁ + swarmParZeroAngle
    swarmPuncDiskDiffeo2D.toEquiv θ = rotAngle2D α₁ torusBaseE0 ∧ -(1 / 4 : ℝ) < α₁ ∧ α₁ < -(1 / 40) := by
  intro θ α₁; set α₀ : ℝ := swV3BGlue06ThetaAng w₁
  have hα₀_lo : 1 / 4 ≤ α₀ := by dsimp only [α₀]; unfold swV3BGlue06ThetaAng; linarith
  have hα₀_hi : α₀ ≤ 3 / 8 := by dsimp only [α₀]; unfold swV3BGlue06ThetaAng; linarith
  have hθ_base : θ = rotAngle2D (Real.pi + α₀) torusBaseE0 := by
    change rotAngle2D α₀ torusAntiE0 = _; rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  have hθ0_le : θ 0 ≤ 0 := by
    have hcp : 0 < Real.cos α₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    change (rotAngle2D α₀ torusAntiE0) 0 ≤ 0; rw [rotAngle2D_torusAntiE0]; simp; linarith
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT; field_simp [(Nat.cast_pos.mpr swarmStepCount_pos).ne']
  refine ⟨?_, by dsimp only [α₁]; linarith [swarmParZeroAngle_bounds.1],
    by dsimp only [α₁]; linarith [swarmParZeroAngle_bounds.2]⟩
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv (swarmPinchAtE0Disk2D θ) = _
  rw [swarmPinchAtE0Disk2D_eq_id_of_nonpos hθ0_le, SmoothEucDiffeo.iterate_apply, hθ_base,
    r2b_swarmStepDisk2D_iter_sphere, swFPatchR1D02_stepAngle_iter_upperArc hα₀_lo hα₀_hi _ le_rfl, hNT,
    show Real.pi + α₀ + swarmParBeta = α₁ + 2 * Real.pi by dsimp only [α₁, α₀]; unfold swarmParBeta; ring,
    rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every `w₁ ∈ [69/200, 3/8]` lies strictly outside `s31cParTorusBadThetaCl` (`(swarmPuncDiskDiffeo2D θ) 0 > 0`). -/
theorem swFPatchR1D_goodTheta_forbiddenBand {w₁ : ℝ} (hlo : 69 / 200 ≤ w₁) (hhi : w₁ ≤ 3 / 8) :
    (⟨rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉
      s31cParTorusBadThetaCl := by
  intro hmem
  obtain ⟨heq, hα_lo, hα_hi⟩ := swFPatchR1D02_puncDiskDiffeo_upperBand hlo hhi
  have hle : (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0)) 0 ≤ 0 := hmem.1
  rw [heq, rotAngle2D_torusBaseE0] at hle
  have hcp : 0 < Real.cos (swV3BGlue06ThetaAng w₁ + swarmParZeroAngle) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  simp at hle; linarith

private lemma swFPatchR1D02_meridianB_fst0_pos (q : attachingRegion) :
    0 < swarmModelMeridianB.framing q.1 0 := by
  set w0 : ℝ := (q.1.2 : Euc 2) 0; set w1 : ℝ := (q.1.2 : Euc 2) 1
  have hw0 : |w0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans
    (mem_closedBall_zero_iff.mp q.1.2.2)
  have harg : |w0 / 8| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsh : |swarmShiftAngle (w0 / 8)| < Real.pi / 2 := by
    unfold swarmShiftAngle
    have h1 := abs_add_le (w0 / 8 + 1 / 16) (-((7 / 8 : ℝ) * Real.sin (w0 / 8)))
    have h2 := abs_add_le (w0 / 8) (1 / 16)
    have hsin : |(7 / 8 : ℝ) * Real.sin (w0 / 8)| ≤ (7 / 8) * (1 / 8) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]; nlinarith [Real.abs_sin_le_abs (x := w0 / 8)]
    rw [abs_neg] at h1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at h2
    have hsub : w0 / 8 + 1 / 16 - 7 / 8 * Real.sin (w0 / 8) = w0 / 8 + 1 / 16 + -(7 / 8 * Real.sin (w0 / 8)) := by ring
    rw [hsub]; linarith [Real.pi_gt_three]
  have hrad : 0 < 1 - (Real.cos (w1 / 8) + Real.sin (w1 / 8)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (w1 / 8))).2, (abs_le.mp (Real.abs_sin_le_one (w1 / 8))).2]
  have h0_eq : swarmModelMeridianB.framing q.1 0 =
      (1 - (Real.cos (w1 / 8) + Real.sin (w1 / 8)) / 64) * Real.cos (swarmShiftAngle (w0 / 8)) := by
    simp [swarmModelMeridianB, swarmMeridianBExt, handleToEuc4, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod, rotAngle2D, torusBaseE0, w0, w1]
  rw [h0_eq]; exact mul_pos hrad (Real.cos_pos_of_mem_Ioo (abs_lt.mp hsh))

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Direct Half-Space Forbidden-Band Wall Clearance**: on any Stage-1 `.parallelTorus` handle with
`hLift_eq`, every point at `69/200 ≤ w₁ ≤ 3/8` with `|v 0|, |v 1| < 5/4` strictly avoids `v6StepDKbB Qv`. -/
theorem swFPatchR1D_parTorus_forbiddenBand_not_mem_v6StepDKbB
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    {w₁ : ℝ} (hw1_lo : 69 / 200 ≤ w₁) (hw1_hi : w₁ ≤ 3 / 8)
    (φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hLift_eq : (S1.t k).torusMap j (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v) =
      (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
        (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v)) :
    (S1.t k).torusMap j (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v) ∉
      v6StepDKbB Qv := by
  intro hmem; rw [hLift_eq] at hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, q, hq⟩
  set θ := rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0
  have hθn : ‖θ‖ = 1 := by dsimp only [θ]; rw [norm_rotAngle2D, norm_torusAntiE0]
  obtain ⟨happ, hp1, hp2, hθ''n, hφ''n⟩ :=
    r2b_swarmParTorusMap_apply_open sgn hα hρ0 hρ hθn (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  obtain ⟨hpunc_eq, hα₁_lo, hα₁_hi⟩ := swFPatchR1D02_puncDiskDiffeo_upperBand hw1_lo hw1_hi
  set α₁ : ℝ := swV3BGlue06ThetaAng w₁ + swarmParZeroAngle
  set zL : Euc4 := swarmParTorusMap sgn α ρ (torusThickMap θ φ.1 v)
  have hL0_neg : zL 0 < 0 := by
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
    rw [happ, hpinch_id, hneg_eq, swarmAngleShift2D_rotBase]
    have h0_eq : (euc2ProdToEuc4
        ((1 + ((normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 + (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1) / 64) •
          rotAngle2D (swarmShiftAngle (Real.pi + α₁)) torusBaseE0,
         (1 + ((normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 - (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1) / 64) •
          swarmAngleShift2D (-swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgn v))
            (swarmPuncDiskDiffeo2D.toEquiv φ.1)))) 0 =
        (1 + ((normalStripMap α ρ (swarmParFlipV1 sgn v)) 0 + (normalStripMap α ρ (swarmParFlipV1 sgn v)) 1) / 64) *
          Real.cos (swarmShiftAngle (Real.pi + α₁)) := by simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    rw [h0_eq]; exact mul_neg_of_pos_of_neg hp1 hsh_neg
  have hL_b4 : zL ∈ Metric.ball (0 : Euc4) 4 := by
    rw [happ, mem_ball_zero_iff]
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
  have hq_b4 : swarmModelMeridianB.framing q.1 ∈ Metric.ball (0 : Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩)
  have hq_eq : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q.1) =
      (Qv.Q.cornerChart l).chart.scaledEmbed zL := by
    rw [hLift.basisB_map_eq m q, ← swarmModelMeridianB.agrees_boundary q] at hq; exact hq
  have hImgL := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
    ⟨zL, Metric.ball_subset_closedBall hL_b4, rfl⟩
  have hImgM := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
    ⟨swarmModelMeridianB.framing q.1, Metric.ball_subset_closedBall hq_b4, rfl⟩
  have hml : m = l := by by_contra hne; exact Set.disjoint_left.mp (hCorner_pw hne) hImgM (hq_eq ▸ hImgL)
  subst hml
  have hz_eq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
    (Metric.ball_subset_closedBall hq_b4) (Metric.ball_subset_closedBall hL_b4) hq_eq
  linarith [congrArg (fun p : Euc4 => p 0) hz_eq, swFPatchR1D02_meridianB_fst0_pos q]

end ForbiddenBandThetaAndHalfSpace

section ConcreteCapAndFiveRegionDocks

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **5-Region B-Partner Wall Clearance**: direct upgrade of `SwFinal_GroupA0B3.swFinalGroupA0B_parB_4region_wallClear`
extending `3/8 ≤ |w 1|` to `w 1 ≤ -(3/8) ∨ 69/200 ≤ w 1` (covering the entire `[69/200, 3/8]` forbidden band). -/
theorem swFPatchR1D_parB_5region_wallClear
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {ε₀ c_new t_p lam : ℝ}
    (hNec : ∀ (θ φ : BoundaryS1) (v : Euc 2), (θ, φ) ∈ torusPunctured2D → ‖v‖ ≤ 1 + 2 * ε₀ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
        θ ∈ s31cParTorusBadThetaCl ∧
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
        v 0 = s31cParTorusStripG (v 1))
    (hc0 : 0 < c_new) (hc16 : c_new ≤ 1 / 16) (hcε : c_new ≤ ε₀)
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p - lam / 4) (htp_hi : t_p + lam / 4 ≤ -(3 / 4))
    (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    {w : Euc4} (hw : w ∈ swFinalGroupA4Usub) (hgt1 : 1 < ‖euc4SndCLM w‖)
    (h5 : w 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ w 1 ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) :
    let r_v := ‖euc4SndCLM w‖
    let u := r_v⁻¹ • euc4SndCLM w
    (S1.t k).torusMap j (torusThickMap
      (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
      (rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0))
      ((1 + c_new * (r_v - 1)) • tgReflX2D false u)) ∉ v6StepDKbB Qv := by
  rcases h5 with hneg | hpos | h2 | h3 | h4
  · exact swFinalGroupA0B_parB_4region_wallClear hNec hc0 hc16 hcε htp_lo htp_hi hlam0 hlam4 hw hgt1
      (Or.inl (by rw [abs_of_nonpos (by linarith)]; linarith))
  · by_cases hge : 3 / 8 ≤ w 1
    · exact swFinalGroupA0B_parB_4region_wallClear hNec hc0 hc16 hcε htp_lo htp_hi hlam0 hlam4 hw hgt1
        (Or.inl (by rw [abs_of_nonneg (by linarith)]; exact hge))
    · push Not at hge
      intro r_v u hmem
      have hr_pos : 0 < r_v := by linarith
      have hu_n : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
      let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0),
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
      let v : Euc 2 := (1 + c_new * (r_v - 1)) • tgReflX2D false u
      have hvn : ‖v‖ = 1 + c_new * (r_v - 1) := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith), tgReflX2D_norm, hu_n, mul_one]
      have hφ_eq : φ.1 = rotAngle2D (t_p + lam * w 0) torusBaseE0 := by
        ext i; fin_cases i <;> simp [φ, rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
      have hpunc : (θ, φ) ∈ torusPunctured2D := by
        have ha_lo : -(11 / 8 : ℝ) ≤ t_p + lam * w 0 := by nlinarith [(abs_lt.mp hw.1).1]
        have ha_hi : t_p + lam * w 0 ≤ -(5 / 8 : ℝ) := by nlinarith [(abs_lt.mp hw.1).2]
        have hsin_le : Real.sin (t_p + lam * w 0) ≤ -(1 / 2 : ℝ) := by
          have h1 : (5 / 8 : ℝ) - (5 / 8) ^ 3 / 6 < Real.sin (5 / 8) := Real.sin_gt_sub_cube (by norm_num)
          have h2 := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (show (5 / 8 : ℝ) ≤ -(t_p + lam * w 0) by linarith)
          rw [Real.sin_neg] at h2; linarith
        have h1 : (φ.1 - torusBaseE0) 1 = Real.sin (t_p + lam * w 0) := by rw [hφ_eq]; simp [rotAngle2D, torusBaseE0]
        have hsq := EuclideanSpace.norm_sq_eq (φ.1 - torusBaseE0)
        rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
        change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
        nlinarith [sq_nonneg ((φ.1 - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
      exact swFPatchR1D_goodTheta_forbiddenBand hpos hge.le
        (hNec θ φ v hpunc (by rw [hvn]; nlinarith [hw.2.2]) hmem).1
  · exact swFinalGroupA0B_parB_4region_wallClear hNec hc0 hc16 hcε htp_lo htp_hi hlam0 hlam4 hw hgt1 (Or.inr (Or.inl h2))
  · exact swFinalGroupA0B_parB_4region_wallClear hNec hc0 hc16 hcε htp_lo htp_hi hlam0 hlam4 hw hgt1 (Or.inr (Or.inr (Or.inl h3)))
  · exact swFinalGroupA0B_parB_4region_wallClear hNec hc0 hc16 hcε htp_lo htp_hi hlam0 hlam4 hw hgt1 (Or.inr (Or.inr (Or.inr h4)))

/-- **`CLAUDE-CMD-42` `#559` #1 (`swFPatchR1D_concreteC_forbiddenBand_wallClear`)**:
For ANY concrete cap family `C`, ANY B-partner crossing `p` with dock `(c_tot, Φ_sub)`, and ANY
base/fiber point `(u', v)` landing in `Φ_sub w` inside the forbidden band `69/200 ≤ w 1 ≤ 3/8`
with `3/4 ≤ ‖euc4SndCLM w‖ < 2`, `(C x).disc.extMap (euc2ProdToEuc4 (u', v)) ∉ v6StepDKbB Qv`
(and at `v = 0`, `(C x).disc.core u' ∉ v6StepDKbB Qv`). -/
theorem swFPatchR1D_concreteC_forbiddenBand_wallClear
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (p : S2BPuncIdx Sel)
    {Φ_sub : Euc4 → M} {c_tot t_p lam : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_dir : Euc 2), 3 / 4 ≤ r_v → ‖u_dir‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_dir)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_dir)))
    (hExt_c : ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
      {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB},
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (w₁ : ℝ), 69 / 200 ≤ w₁ → w₁ ≤ 3 / 8 →
      ∀ (φ : BoundaryS1) (v : Euc 2), ‖v‖ < 1 + c_tot →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v) =
        (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
          (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0) φ.1 v))
    (u' v : ClosedD2) (w : Euc4) (hw_lo : 69 / 200 ≤ w 1) (hw_hi : w 1 ≤ 3 / 8)
    (hr_lo : 3 / 4 ≤ ‖euc4SndCLM w‖) (hr_hi : ‖euc4SndCLM w‖ < 2)
    (hHit : (C (swFinalGroupF_owner Sel (true, p))).disc.extMap (euc2ProdToEuc4 (u'.1, v.1)) = Φ_sub w) :
    (C (swFinalGroupF_owner Sel (true, p))).disc.extMap (euc2ProdToEuc4 (u'.1, v.1)) ∉ v6StepDKbB Qv := by
  rw [hHit]
  let t_idx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  cases hk : S1.kind t_idx.1 t_idx.2.1 with
  | localFill =>
    have hpar := t_idx.2.2; simp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    have hk' : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB := hk
    set rv : ℝ := ‖euc4SndCLM w‖
    have hrv_pos : 0 < rv := by linarith
    set u_dir : Euc 2 := rv⁻¹ • euc4SndCLM w
    have hu_n : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hrv_pos.le, inv_mul_cancel₀ hrv_pos.ne']
    have hw_eq : w = euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], rv • u_dir) := by
      have hsm : rv • u_dir = euc4SndCLM w := by dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hrv_pos.ne', one_smul]
      rw [hsm]; ext i; fin_cases i <;> rfl
    rw [hw_eq, hΦ_eval (w 0) (w 1) rv u_dir hr_lo hu_n]
    let φ_w : BoundaryS1 := ⟨rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0),
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
    set v_tor : Euc 2 := (1 + c_tot * (rv - 1)) • tgReflX2D false u_dir
    have hvn : ‖v_tor‖ = 1 + c_tot * (rv - 1) := by
      dsimp only [v_tor]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith), tgReflX2D_norm, hu_n, mul_one]
    have hv0 : |v_tor 0| < 5 / 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_tor 0).trans_eq hvn).trans_lt (by nlinarith)
    have hv1 : |v_tor 1| < 5 / 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_tor 1).trans_eq hvn).trans_lt (by nlinarith)
    exact swFPatchR1D_parTorus_forbiddenBand_not_mem_v6StepDKbB hCorner_pw S1
      (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn hw_lo hw_hi φ_w hv0 hv1
      (hExt_c l sgn hk' (w 1) hw_lo hw_hi φ_w v_tor (by rw [hvn]; nlinarith))

end ConcreteCapAndFiveRegionDocks

#print axioms Poincare4DModern.Core.swFPatchR1D_goodTheta_forbiddenBand
#print axioms Poincare4DModern.Core.swFPatchR1D_parTorus_forbiddenBand_not_mem_v6StepDKbB
#print axioms Poincare4DModern.Core.swFPatchR1D_parB_5region_wallClear
#print axioms Poincare4DModern.Core.swFPatchR1D_concreteC_forbiddenBand_wallClear

end Poincare4DModern.Core
