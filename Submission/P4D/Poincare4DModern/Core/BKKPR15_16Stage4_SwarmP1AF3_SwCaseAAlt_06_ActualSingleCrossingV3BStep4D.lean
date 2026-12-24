/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01_ActualCrossingToRealWallPatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03_CloseEnrichedV3BSupplyToHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwCaseAAlt_06`: Narrow-`1/512` Shell `P₁`/`P₂` Obstacle Clearance for `swCaseAAltRealWallChart` & Self-Hit-Safe Source-Local `V3B` Wall-Patch Assembly
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_06_ActualSingleCrossingV3BStep4D`)

Zero-overlap upstream bridge extending compiled `SwCaseAAlt_05`, `CdxSolUltra_01`, `CdxSolUltra_03`,
and `SwM1Donor_01A` (`SwM1DonorSepExtra sep`):

1. **Exact Narrow-`1/512` Shell Inclusion at `r_u = 1` (`swCaseAAlt06_realWallModel_mem_narrowShellC_512`)**:
   For ANY actual Stage-1 `.parallelTorus` B-partner offset `0 < α_y ≤ 1/200`,
   `θ = Real.arcsin (-(8 * α_y))`, `|e| ≤ 4 * α_y`, ANY `θ₀ w : ℝ`, and ANY `n : ClosedD2`,
   proves that the real-chart signed-wall slice `z = swCaseAAltRealWallModel θ θ₀ e ![1, w, n 0, n 1]`
   satisfies `‖euc4SndCLM z‖ < 63/64 < ‖euc4FstCLM z‖`, `cliffRhoSq z = cliffR0 ^ 2`, and
   `‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1/512`, landing verbatim inside `sub24ModelNarrowClosedShellC (1 / 512)`!
2. **Automatic `P₁` + `P₂` Obstacle Clearance on `[1 - δ_r, 1 + δ_r] × [-W, W] × ClosedD2`
   (`swCaseAAlt06_realWallChart_slice_avoids_P1WallObstacles`,
   `swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles`)**:
   Uses `SwM1DonorSepExtra.hM1_inner_clear_narrow512_global`, `s24cParTorusShell_sub_carrier`,
   `v0ModelArchedCrescent_bounds`, `swarmBlendNeckShifted_core_norms`, `swarm_round2Prod_modelMeridianB_w1Zero_fst_norm`,
   and `swarmModelMeridianA_snd_norm_gt_one` to prove that the ENTIRE `r_u = 1` slice clears
   `stage3WhitneyObstacle`, ALL own & foreign `outerCollar`, ALL `v0ModelArchedCrescent`,
   ALL `swarmRound2ExactDualCore Qv m (sep.M_B1 m)`, and ALL `Set.range (sep.M_A1 m).disc.core` —
   and lifts this by compactness (`generalized_tube_lemma`) to a full 4D box
   `[1 - δ_r, 1 + δ_r] × [-W, W] × ClosedD2` (`0 < δ_r < 1/4`) plus any extra closed `Z_extra`!
3. **100% Self-Hit-Safe Source-Local Real-Wall Patch Assembly (`swCaseAAlt06_sourceLocal_realWall_patches_v3b_and_P1_clear`)**:
   Built directly on compiled `CdxSolUltra_01.cdxSolUltra_source_real_wall_patches_of_compatible_diffeos`
   (source-local `CdxAstraV3B_02P` patching — zero ambient-support self-hit obstruction!) together with
   linear wall coordinates `ru(u) = 1 + δ_r * ((u - c) 0 / a)`, `w(u) = 2 * ((u - c) 1 / a)`,
   deriving exact pointwise `swCaseAAltRealWallChart`, global `ClosedD2` `hFiber_iff`, `{1/2 ≤ ‖u‖}`
   invariance, `{3/4 ≤ ‖u‖ < 1}` `v6StepDKbB`-clearance, AND automatic clearance of every wall patch
   from ALL `P₁` + `P₂` obstacles!
4. **Zero-`hExit` Convex `CdxAstraV3BStagePaths` Discharge (`swCaseAAlt06_realChart_actualParB_linearWall_to_v3bStagePaths`)**:
   Proves convexity of the affine wall footprint and invokes compiled
   `CdxSolUltra_03.cdxSolUltra_stagePaths_of_convexRealPatches` to discharge all 4 fields of
   `CdxAstraV3BStagePaths st (v6StepDKbB Qv)` with ZERO `hExit`, `hru_pos`, `hru_le`, `hw_le`, `hθ_of` hypotheses!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact Narrow-`1/512` Shell Inclusion for `swCaseAAltRealWallModel` -/

section NarrowShell512Inclusion

private lemma swCaseAAlt06_norm_rotAngle2D_base (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]

private lemma swCaseAAlt06_arcsin_neg_eight_bounds {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) :
    let θ := Real.arcsin (-(8 * α));
    -(9 * α) ≤ θ ∧ θ ≤ -(8 * α) ∧ |θ| ≤ 3 / 4 := by
  intro θ
  have hpi := Real.pi_gt_three
  have hsinθ : Real.sin θ = -(8 * α) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have h8_mem : -(8 * α) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h9_mem : -(9 * α) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hle : θ ≤ -(8 * α) := by
    by_contra! hgt
    have h1 := Real.strictMonoOn_sin h8_mem hθ_mem hgt
    have h2 : Real.sin (8 * α) ≤ 8 * α := Real.sin_le (by linarith)
    rw [hsinθ, Real.sin_neg] at h1
    linarith
  have hge : -(9 * α) ≤ θ := by
    by_contra! hlt
    have h1 := Real.strictMonoOn_sin hθ_mem h9_mem hlt
    have h2 := Real.sin_gt_sub_cube (show (0 : ℝ) < 9 * α by positivity)
    have h3 : (9 * α) ^ 3 / 6 < α := by
      have hα2 : (9 * α) ^ 2 ≤ (9 / 200 : ℝ) ^ 2 := by nlinarith
      nlinarith
    rw [hsinθ, Real.sin_neg] at h1
    linarith
  exact ⟨hge, hle, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Exact Narrow-`1/512` Shell Inclusion at `r_u = 1`**:
For ANY `0 < α ≤ 1 / 200`, `θ = Real.arcsin (-(8 * α))`, `|e| ≤ 4 * α`, `θ₀ w : ℝ`, and `n : ClosedD2`,
the real-chart signed-wall model slice `z = swCaseAAltRealWallModel θ θ₀ e ![1, w, n 0, n 1]` satisfies
`‖snd z‖ < 63/64 < ‖fst z‖`, `cliffRhoSq z = cliffR0 ^ 2`, `‖fst z‖ - ‖snd z‖ ≤ 1 / 512`, and
belongs verbatim to `sub24ModelNarrowClosedShellC (1 / 512)`! -/
theorem swCaseAAlt06_realWallModel_mem_narrowShellC_512
    {α θ₀ e w : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (he : |e| ≤ 4 * α) (n : ClosedD2) :
    let θ := Real.arcsin (-(8 * α));
    let z := swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1]);
    (63 / 64 : ℝ) < ‖euc4FstCLM z‖ ∧
      ‖euc4SndCLM z‖ < (63 / 64 : ℝ) ∧
      ‖euc4SndCLM z‖ < ‖euc4FstCLM z‖ ∧
      SwarmV5Geom.cliffRhoSq z = SwarmV5Geom.cliffR0 ^ 2 ∧
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 512 ∧
      z ∈ sub24ModelNarrowClosedShellC (1 / 512) := by
  intro θ z
  have hθb := swCaseAAlt06_arcsin_neg_eight_bounds hα0 hα
  have hn1 : |n.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans (mem_closedBall_zero_iff.mp n.2)
  have hen : |e * n.1 1| ≤ 4 * α := by
    rw [abs_mul]; nlinarith [abs_nonneg e, abs_nonneg (n.1 1)]
  set ψ : ℝ := θ + e * n.1 1
  have hψ_lo : -(13 * α) ≤ ψ := by linarith [(abs_le.mp hen).1, hθb.1]
  have hψ_hi : ψ ≤ -(4 * α) := by linarith [(abs_le.mp hen).2, hθb.2.1]
  have hpi := Real.pi_gt_three
  have hsinψ_neg : Real.sin ψ < 0 := by
    have hlt := Real.strictMonoOn_sin (a := ψ) (b := 0) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    simpa [Real.sin_zero] using hlt
  have hsinψ_abs : |Real.sin ψ| ≤ 13 / 200 :=
    Real.abs_sin_le_abs.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  set y : ℝ := Real.sin ψ / 8
  have hy_neg : y < 0 := by dsimp only [y]; linarith
  have hy_lo : -(13 / 1600 : ℝ) ≤ y := by
    dsimp only [y]; linarith [(abs_le.mp hsinψ_abs).1]
  have hsiny_neg : Real.sin y < 0 := by
    have hlt := Real.strictMonoOn_sin (a := y) (b := 0) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hy_neg
    simpa [Real.sin_zero] using hlt
  have hcs_add_lt : Real.cos y + Real.sin y < 1 := by linarith [Real.cos_le_one y]
  have hcs_sub_gt : 1 < Real.cos y - Real.sin y := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := y)
    have hny : 0 < -y := by linarith
    have hs := Real.sin_gt_sub_cube hny
    rw [Real.sin_neg] at hs
    have hy2 : y ^ 2 ≤ (-y) / 100 := by nlinarith
    have hy3 : (-y) ^ 3 ≤ (-y) / 10000 := by nlinarith
    linarith
  have ha_pos : 0 < 1 - (Real.cos y + Real.sin y) / 64 := by
    linarith [Real.cos_le_one y, Real.sin_le_one y]
  have hb_pos : 0 < 1 - (Real.cos y - Real.sin y) / 64 := by
    linarith [Real.cos_le_one y, (abs_le.mp (Real.abs_sin_le_one y)).1]
  have hz_eq : z = euc2ProdToEuc4
      ((1 - (Real.cos y + Real.sin y) / 64) •
          rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0,
        (1 - (Real.cos y - Real.sin y) / 64) •
          swarmDiskShift2D (-((1 : ℝ) • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0))) := by
    dsimp only [z, swCaseAAltRealWallModel, y, ψ, θ]
    unfold swarmMeridianBExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hfst_norm : ‖euc4FstCLM z‖ = 1 - (Real.cos y + Real.sin y) / 64 := by
    rw [hz_eq]
    have h1 : euc4FstCLM (euc2ProdToEuc4
        ((1 - (Real.cos y + Real.sin y) / 64) •
            rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0,
          (1 - (Real.cos y - Real.sin y) / 64) •
            swarmDiskShift2D (-((1 : ℝ) • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0)))) =
        (1 - (Real.cos y + Real.sin y) / 64) •
          rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0 := by
      simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, norm_smul, Real.norm_of_nonneg ha_pos.le, swCaseAAlt06_norm_rotAngle2D_base, mul_one]
  have hsnd_norm : ‖euc4SndCLM z‖ = 1 - (Real.cos y - Real.sin y) / 64 := by
    rw [hz_eq]
    have h2 : euc4SndCLM (euc2ProdToEuc4
        ((1 - (Real.cos y + Real.sin y) / 64) •
            rotAngle2D (swarmShiftAngle (w * (Real.cos ψ / Real.cos θ) / 8)) torusBaseE0,
          (1 - (Real.cos y - Real.sin y) / 64) •
            swarmDiskShift2D (-((1 : ℝ) • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0)))) =
        (1 - (Real.cos y - Real.sin y) / 64) •
          swarmDiskShift2D (-((1 : ℝ) • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0)) := by
      simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h2, norm_smul, Real.norm_of_nonneg hb_pos.le, norm_swarmDiskShift2D, norm_neg,
      one_smul, swCaseAAlt06_norm_rotAngle2D_base, mul_one]
  have hfst_gt : (63 / 64 : ℝ) < ‖euc4FstCLM z‖ := by rw [hfst_norm]; linarith
  have hsnd_lt : ‖euc4SndCLM z‖ < (63 / 64 : ℝ) := by rw [hsnd_norm]; linarith
  have hdiff_le : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 512 := by
    rw [hfst_norm, hsnd_norm]
    have hsabs : |Real.sin y| ≤ 13 / 1600 :=
      Real.abs_sin_le_abs.trans (abs_le.mpr ⟨hy_lo, by linarith⟩)
    linarith [(abs_le.mp hsabs).1]
  have hrho : SwarmV5Geom.cliffRhoSq z = SwarmV5Geom.cliffR0 ^ 2 := by
    unfold SwarmV5Geom.cliffRhoSq SwarmV5Geom.cliffR0
    rw [hfst_norm, hsnd_norm, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs2 := Real.cos_sq_add_sin_sq y
    nlinarith
  exact ⟨hfst_gt, hsnd_lt, hsnd_lt.trans hfst_gt, hrho, hdiff_le,
    ⟨⟨hrho.le, (hsnd_lt.trans hfst_gt).le, hfst_gt.le⟩, hdiff_le⟩⟩

end NarrowShell512Inclusion

/-! ## Section 2: Unconditional `P₁` + `P₂` Obstacle Clearance on the `r_u = 1` Slice & 4D Box -/

section P1WallObstacleClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Unified closed `P₁` + `P₂` obstacle set cleared automatically by every real-chart signed-wall patch:
Whitney obstacle, ALL own & foreign outer collars, ALL arched crescents, ALL `M_A1` cores, and ALL
`swarmRound2ExactDualCore Qv m (sep.M_B1 m)`. -/
def swCaseAAlt06P1WallObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
    extra05E_crescentUnion Qv ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

lemma swCaseAAlt06_isClosed_P1WallObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :
    IsClosed (swCaseAAlt06P1WallObstacles sep) := by
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnnulus : IsCompact outerCollarAnnulus :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  exact ((Qv.Q.S.isClosed_obstacleW.union hCol_cl).union
    (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
    (s2b_isClosed_iUnion_MA1_exactDualCore sep)

/-- **Unconditional `P₁` + `P₂` Obstacle Avoidance on the `r_u = 1` Real-Chart Wall Slice**:
Under `SwM1DonorSepExtra sep`, EVERY point `swCaseAAltRealWallChart Qv l_y θ θ₀ e ![1, w, n 0, n 1]`
(`0 < α ≤ 1/200`, `θ = arcsin(-8 α)`, `|e| ≤ 4 α`, ANY `θ₀ w : ℝ`, `n : ClosedD2`) automatically avoids
`swCaseAAlt06P1WallObstacles sep` (Whitney obstacle, ALL own & foreign outer collars, ALL arched
crescents, ALL `M_A1` cores, and ALL `swarmRound2ExactDualCore Qv m (sep.M_B1 m)`)! -/
theorem swCaseAAlt06_realWallChart_slice_avoids_P1WallObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (l_y : Qv.Q.S.κ) {α θ₀ e w : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (he : |e| ≤ 4 * α) (n : ClosedD2) :
    swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α))) θ₀ e
        (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1]) ∉
      swCaseAAlt06P1WallObstacles sep := by
  let θ := Real.arcsin (-(8 * α))
  let z := swCaseAAltRealWallModel θ θ₀ e (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1])
  let x := (Qv.Q.cornerChart l_y).chart.scaledEmbed z
  obtain ⟨hfst_gt, hsnd_lt, hsnd_lt_fst, _, _, hz_nar⟩ :=
    swCaseAAlt06_realWallModel_mem_narrowShellC_512 (θ₀ := θ₀) (w := w) hα0 hα he n
  have hz_ball2 : z ∈ Metric.ball (0 : Euc4) 2 := s24cModelParTorusShell_subset_ball2 hz_nar.1
  have hz_ball4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_ball2)
  have hx_nar : x ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) :=
    Set.mem_iUnion.mpr ⟨l_y, z, hz_nar, rfl⟩
  have hx_car : x ∈ Qv.swarmClosedTorusCarrier l_y :=
    s24cParTorusShell_sub_carrier Qv hLift l_y ⟨z, hz_nar.1, rfl⟩
  have hx_img : x ∈ (Qv.Q.cornerChart l_y).chart.imgBall :=
    (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
      ⟨z, hz_ball4, rfl⟩
  have hInj4 := (Qv.Q.cornerChart l_y).chart.scaledEmbed_injOn (Qv.Q.cornerChart l_y).scale_four.le
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  change x ∉ swCaseAAlt06P1WallObstacles sep
  rintro (((hK | hCol) | hCr) | hM1)
  · exact Set.disjoint_left.mp
      (Disjoint.union_left (Qv.Q.transverseSurface l_y).body.disjoint_K
        (Qv.Q.torusPuncture l_y).disjoint_K) hx_car hK
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    exact Set.disjoint_left.mp
      (Disjoint.union_left
        ((Qv.Q.transverse_full_collar_clear l_y m).mono_left (subset_union_left.trans subset_union_left))
        (Qv.torusPuncture_collar_clear l_y m)) hx_car hm
  · rcases Set.mem_iUnion.mp hCr with ⟨m, w_c, hw_c, hEq⟩
    have hwc4 : w_c ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelArchedCrescent_bounds hw_c).2.2.2.2.2.1)
    by_cases hml : m = l_y
    · subst hml
      have hzw := hInj4 hwc4 hz_ball4 hEq
      have hle := (v0ModelArchedCrescent_bounds hw_c).2.1
      rw [hzw] at hle; linarith
    · exact Set.disjoint_left.mp (hCorner_pw hml)
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨w_c, hwc4, rfl⟩) (hEq ▸ hx_img)
  · rcases Set.mem_iUnion.mp hM1 with ⟨m, hMA | hMB⟩
    · rcases hMA with ⟨u, huEq⟩
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global m).1
          ⟨u, hu_half, huEq⟩ hx_nar
      · have hu_ge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := le_of_not_gt hu_half
        have hcol : (sep.M_A1 m).disc.core u = (oc.toF3S2.clean.capA m).disc.core u :=
          sep.hMA1_collar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu_ge
        rw [hcol] at huEq
        by_cases hu_open : (u : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (m, false) l_y)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, huEq⟩ hx_car
        · have hu1 : ‖(u : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2)
              (le_of_not_gt fun h => hu_open (mem_ball_zero_iff.mpr h))
          by_cases hml : m = l_y
          · subst hml
            let pa : attachingRegion :=
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
            have hcore_eq : (oc.toF3S2.clean.capA m).disc.core u =
                (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianA.framing pa.1) := by
              change (oc.toF3S2.clean.capA m).disc.framing pa.1 = _
              rw [(oc.toF3S2.clean.capA m).disc.agrees_boundary pa,
                hLift.basisA_map_eq m pa, swarmModelMeridianA.agrees_boundary pa]
            rw [hcore_eq] at huEq
            have hm4 : swarmModelMeridianA.framing pa.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianA_framing_subset_ball2 ⟨pa.1, rfl⟩))
            have hzw := hInj4 hm4 hz_ball4 huEq
            have hgt1 : 1 < ‖euc4SndCLM z‖ := by
              have h0 := swarmModelMeridianA_snd_norm_gt_one pa.1
              rw [hzw] at h0; exact h0
            linarith
          · rcases hx_car with hB | hP
            · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_foreign_body m l_y hml)
                ((oc.toF3S2.clean.capA m).disc.range_core_subset ⟨u, huEq⟩) hB
            · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_punc m l_y)
                ((oc.toF3S2.clean.capA m).disc.range_core_subset ⟨u, huEq⟩) hP
    · have hSlab_elim : x ∉ (sep.M_B1 m).disc.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
        rintro ⟨p, ⟨hp_half, hp_w1⟩, hpEq⟩
        by_cases hml : m = l_y
        · subst hml
          rw [sep.validMB1.hCollar m p hp_half] at hpEq
          have hm4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
          have hzw := hInj4 hm4 hz_ball4 hpEq
          have h63 := SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp_w1
          rw [hzw] at h63; linarith
        · let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
            Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
          rw [sep.validMB1.hCollar m p hp_half, ← Qv.capB_matches_model_collar m p hp_half] at hpEq
          exact Set.disjoint_left.mp
            (Disjoint.union_left (Qv.cap_foreign_body_clear m l_y hml jB).symm
              (Qv.cap_puncture_clear m l_y jB).symm) hx_car ⟨p, hpEq⟩
      rcases hMB with (hNeck | hSlab) | hCore
      · rcases hNeck with ⟨u, hu, huEq⟩
        by_cases hml : m = l_y
        · subst hml
          have hm4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
            · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelStage_thickening_subset_ball2 hB))
            · rw [← hp, ← swarmModelPuncture.extMap_eq]
              exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)))
          have hzw := hInj4 hm4 hz_ball4 huEq
          have hneck := swarmBlendNeckShifted_core_norms (1 / 16) hu
          have hle := swarmR1_le_swarmR2 hu
          rw [hzw] at hneck; linarith [hneck.1, hneck.2]
        · have hx_m : x ∈ Qv.swarmClosedTorusCarrier m := by
            rw [← huEq]
            rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
            · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hB, rfl⟩
            · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
          have hBP : Disjoint (Qv.swarmClosedTorusCarrier l_y) (Qv.swarmClosedTorusCarrier m) :=
            Disjoint.union_left
              (Disjoint.union_right (Qv.Q.body_pw (Ne.symm hml))
                ((Qv.torusPuncture_foreign_clear m l_y hml).mono_right subset_union_left).symm)
              (Qv.torusPuncture_foreign_clear l_y m (Ne.symm hml))
          exact Set.disjoint_left.mp hBP hx_car hx_m
      · exact hSlab_elim hSlab
      · rcases hCore with ⟨u, huEq⟩
        by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
        · exact Set.disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global m).2
            ⟨u, hu_half, huEq⟩ hx_nar
        · exact hSlab_elim ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨le_of_not_gt hu_half, rfl⟩, huEq⟩

private lemma swCaseAAlt06_tube_box_of_slice
    {X : Type} [TopologicalSpace X]
    (F : ℝ × (ℝ × (ℝ × ℝ)) → X) {U : Set X} (hU : IsOpen U) (W : ℝ)
    (hF_cont : ContinuousOn F (Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.univ))
    (hSlice : ∀ w ∈ Set.Icc (-W) W, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 → F (1, (w, v)) ∈ U) :
    ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < 1 / 4 ∧
      ∀ r_u ∈ Set.Icc (1 - δ_r) (1 + δ_r), ∀ w ∈ Set.Icc (-W) W,
        ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 1 → F (r_u, (w, v)) ∈ U := by
  let S_dom : Set (ℝ × (ℝ × (ℝ × ℝ))) := Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.univ
  have hS_open : IsOpen S_dom := isOpen_Ioo.prod isOpen_univ
  have hPre_open : IsOpen (S_dom ∩ F ⁻¹' U) := hF_cont.isOpen_inter_preimage hS_open hU
  let D2 : Set (ℝ × ℝ) := {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1}
  have hD2_cpt : IsCompact D2 :=
    ((isCompact_Icc (a := -(1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun v hv => by
        change v.1 ^ 2 + v.2 ^ 2 ≤ 1 at hv
        exact ⟨⟨by nlinarith [sq_nonneg v.2], by nlinarith [sq_nonneg v.2]⟩,
          ⟨by nlinarith [sq_nonneg v.1], by nlinarith [sq_nonneg v.1]⟩⟩)
  let K_sl : Set (ℝ × (ℝ × ℝ)) := Set.Icc (-W) W ×ˢ D2
  have hK_cpt : IsCompact K_sl := isCompact_Icc.prod hD2_cpt
  have hSub : ({(1 : ℝ)} : Set ℝ) ×ˢ K_sl ⊆ S_dom ∩ F ⁻¹' U := by
    rintro ⟨r_u, w, v⟩ ⟨hr1, hw, hv⟩
    rw [Set.mem_singleton_iff] at hr1
    subst hr1
    exact ⟨⟨⟨by norm_num, by norm_num⟩, trivial⟩, hSlice w hw v hv⟩
  obtain ⟨V, _, hV_open, _, h1V, hK_sub, hProd_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_cpt hPre_open hSub
  obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hV_open (1 : ℝ) (h1V rfl)
  let δ_r : ℝ := min (ε / 2) (1 / 8)
  refine ⟨δ_r, by dsimp only [δ_r]; positivity,
    by dsimp only [δ_r]; linarith [min_le_right (ε / 2) (1 / 8)], ?_⟩
  intro r_u hru w hw v hv
  have hr_V : r_u ∈ V := hε_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    have hδ_le : δ_r ≤ ε / 2 := min_le_left _ _
    exact abs_lt.mpr ⟨by linarith [hru.1], by linarith [hru.2]⟩)
  have hkv : (w, v) ∈ K_sl := ⟨hw, hv⟩
  exact (hProd_sub (a := (r_u, (w, v))) ⟨hr_V, hK_sub hkv⟩).2

/-- **Compact 4D Box `P₁` + `P₂` Obstacle Avoidance (`swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles`)**:
Lifts the `r_u = 1` slice clearance by compactness (`generalized_tube_lemma`) to a positive wall-crossing
half-width `δ_r ∈ (0, 1/4)` such that EVERY point in `[1 - δ_r, 1 + δ_r] × [-W, W] × ClosedD2` under
`swCaseAAltRealWallChart Qv l_y (arcsin(-8 α)) θ₀ e` avoids `swCaseAAlt06P1WallObstacles sep ∪ Z_extra`! -/
theorem swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (l_y : Qv.Q.S.κ) {α θ₀ e W : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (he : |e| ≤ 4 * α)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_slice : ∀ w ∈ Set.Icc (-W) W, ∀ n : ClosedD2,
      swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α))) θ₀ e
        (WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1]) ∉ Z_extra) :
    ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < 1 / 4 ∧
      ∀ r_u ∈ Set.Icc (1 - δ_r) (1 + δ_r), ∀ w ∈ Set.Icc (-W) W, ∀ n : ClosedD2,
        swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α))) θ₀ e
          (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∉
          swCaseAAlt06P1WallObstacles sep ∪ Z_extra := by
  let θ := Real.arcsin (-(8 * α))
  let argMap : ℝ × (ℝ × (ℝ × ℝ)) → Euc4 := fun p =>
    WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  have harg_cont : Continuous argMap := by
    have hEq : argMap = fun p => (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![p.1, p.2.1, p.2.2.1, p.2.2.2] := by
      funext p; ext i; fin_cases i <;> rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  let F : ℝ × (ℝ × (ℝ × ℝ)) → M := fun p =>
    swCaseAAltRealWallChart Qv l_y θ θ₀ e (argMap p)
  have hF_contOn : ContinuousOn F (Set.Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Set.univ) := by
    have hmod := (swCaseAAltRealWallModel_contDiff θ θ₀ e).continuous.comp harg_cont
    refine ((Qv.Q.cornerChart l_y).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l_y).scale_four.le).comp
      hmod.continuousOn fun p hp => ?_
    exact Metric.ball_subset_closedBall (swCaseAAltRealWallModel_mem_ball4 θ θ₀ e (argMap p) (by
      have h0 : argMap p 0 = p.1 := by simp [argMap]
      rw [h0, abs_of_pos (by linarith [hp.1.1])]; exact hp.1.2.le))
  obtain ⟨δ_r, hδ0, hδ14, hBox⟩ :=
    swCaseAAlt06_tube_box_of_slice F
      ((swCaseAAlt06_isClosed_P1WallObstacles hFull sep).union hZ_cl).isOpen_compl W hF_contOn
      (fun w hw v hv => by
        have hv_norm : ‖(WithLp.toLp 2 ![v.1, v.2] : Euc 2)‖ ≤ 1 := by
          have hsq : ‖(WithLp.toLp 2 ![v.1, v.2] : Euc 2)‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![v.1, v.2] : Euc 2)]
        let n : ClosedD2 := ⟨WithLp.toLp 2 ![v.1, v.2], mem_closedBall_zero_iff.mpr hv_norm⟩
        have harg : argMap (1, (w, v)) = WithLp.toLp 2 ![(1 : ℝ), w, n.1 0, n.1 1] := rfl
        change swCaseAAltRealWallChart Qv l_y (Real.arcsin (-(8 * α))) θ₀ e
          (argMap (1, (w, v))) ∉ swCaseAAlt06P1WallObstacles sep ∪ Z_extra
        rw [harg]
        rintro (hP1 | hZ)
        · exact swCaseAAlt06_realWallChart_slice_avoids_P1WallObstacles hFull hExtra l_y hα0 hα he n hP1
        · exact hZ_slice w hw n hZ)
  refine ⟨δ_r, hδ0, hδ14, fun r_u hru w hw n => ?_⟩
  have hn_sq : (n.1 0) ^ 2 + (n.1 1) ^ 2 ≤ 1 := by
    have h1 : ‖n.1‖ ≤ 1 := mem_closedBall_zero_iff.mp n.2
    have hsq : ‖n.1‖ ^ 2 = (n.1 0) ^ 2 + (n.1 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg n.1]
  exact hBox r_u hru w hw (n.1 0, n.1 1) hn_sq

end P1WallObstacleClearance

/-! ## Section 3: Self-Hit-Safe Source-Local Real-Wall Patches & Convex `V3B` StagePaths -/

section SourceLocalV3BPatches

/-- Linear real-chart wall radial coordinate `ru(u) = 1 + δ_r * ((u - c) 0 / a)`. -/
def swCaseAAlt06LinRuAt (c : Euc 2) (a δ_r : ℝ) (u : Euc 2) : ℝ :=
  1 + δ_r * ((u - c) 0 / a)

/-- Linear real-chart wall flank coordinate `w(u) = 2 * ((u - c) 1 / a)`. -/
def swCaseAAlt06LinW (c : Euc 2) (a : ℝ) (u : Euc 2) : ℝ :=
  2 * ((u - c) 1 / a)

lemma swCaseAAlt06_linearWall_bounds (c : Euc 2) {a δ_r : ℝ} (ha : 0 < a) (hδ0 : 0 < δ_r)
    {u : Euc 2} (hu : u ∈ closedBall c a) :
    swCaseAAlt06LinRuAt c a δ_r u ∈ Set.Icc (1 - δ_r) (1 + δ_r) ∧
      |swCaseAAlt06LinW c a u| ≤ 2 := by
  have hnorm : ‖u - c‖ ≤ a := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have h0 : |(u - c) 0| ≤ a := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) 0).trans hnorm
  have h1 : |(u - c) 1| ≤ a := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) 1).trans hnorm
  have hd0 : |(u - c) 0 / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]; exact h0
  have hd1 : |(u - c) 1 / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]; exact h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [swCaseAAlt06LinRuAt]; nlinarith [(abs_le.mp hd0).1]
  · dsimp only [swCaseAAlt06LinRuAt]; nlinarith [(abs_le.mp hd0).2]
  · dsimp only [swCaseAAlt06LinW]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

/-- Convexity of the affine real-chart signed-wall footprint inside `closedBall c a`. -/
lemma swCaseAAlt06_linearWall_footprint_convex (c : Euc 2) {a δ_r : ℝ}
    (ha : 0 < a) (hδ0 : 0 < δ_r) (θ : ℝ) :
    Convex ℝ {u : Euc 2 | u ∈ closedBall c a ∧
      swCaseAAlt06LinRuAt c a δ_r u = 1 ∧
      swCaseAAlt06LinW c a u ^ 2 + Real.sin θ ^ 2 ≤ 1} := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_closedBall c a hx.1 hy.1 hs ht hst, ?_, ?_⟩
  · have hx0 : (x - c) 0 = 0 := by
      have h1 : δ_r * ((x - c) 0 / a) = 0 := by
        have h2 : 1 + δ_r * ((x - c) 0 / a) = 1 := hx.2.1
        linarith
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hδ0.ne')).resolve_right ha.ne'
    have hy0 : (y - c) 0 = 0 := by
      have h1 : δ_r * ((y - c) 0 / a) = 0 := by
        have h2 : 1 + δ_r * ((y - c) 0 / a) = 1 := hy.2.1
        linarith
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hδ0.ne')).resolve_right ha.ne'
    have hcomb0 : ((s • x + t • y) - c) 0 = s * (x - c) 0 + t * (y - c) 0 := by
      change s * x 0 + t * y 0 - c 0 = s * (x 0 - c 0) + t * (y 0 - c 0)
      calc s * x 0 + t * y 0 - c 0 = s * x 0 + t * y 0 - (s + t) * c 0 := by rw [hst, one_mul]
        _ = s * (x 0 - c 0) + t * (y 0 - c 0) := by ring
    dsimp only [swCaseAAlt06LinRuAt]
    rw [hcomb0, hx0, hy0]; simp
  · have hlin : swCaseAAlt06LinW c a (s • x + t • y) =
        s * swCaseAAlt06LinW c a x + t * swCaseAAlt06LinW c a y := by
      have hcomb1 : ((s • x + t • y) - c) 1 = s * (x - c) 1 + t * (y - c) 1 := by
        change s * x 1 + t * y 1 - c 1 = s * (x 1 - c 1) + t * (y 1 - c 1)
        calc s * x 1 + t * y 1 - c 1 = s * x 1 + t * y 1 - (s + t) * c 1 := by rw [hst, one_mul]
          _ = s * (x 1 - c 1) + t * (y 1 - c 1) := by ring
      dsimp only [swCaseAAlt06LinW]; rw [hcomb1]; ring
    rw [hlin]
    have hsq_le : (s * swCaseAAlt06LinW c a x + t * swCaseAAlt06LinW c a y) ^ 2 ≤
        s * swCaseAAlt06LinW c a x ^ 2 + t * swCaseAAlt06LinW c a y ^ 2 := by
      have hdiff : s * swCaseAAlt06LinW c a x ^ 2 + t * swCaseAAlt06LinW c a y ^ 2 -
          (s * swCaseAAlt06LinW c a x + t * swCaseAAlt06LinW c a y) ^ 2 =
          s * t * (swCaseAAlt06LinW c a x - swCaseAAlt06LinW c a y) ^ 2 := by
        have h1 : s = 1 - t := by linarith
        rw [h1]; ring
      nlinarith [mul_nonneg hs ht, sq_nonneg (swCaseAAlt06LinW c a x - swCaseAAlt06LinW c a y)]
    have h1 : s * (swCaseAAlt06LinW c a x ^ 2 + Real.sin θ ^ 2) +
        t * (swCaseAAlt06LinW c a y ^ 2 + Real.sin θ ^ 2) ≤ s * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hs) (mul_le_mul_of_nonneg_left hy.2.2 ht)
    have h2 : s * Real.sin θ ^ 2 + t * Real.sin θ ^ 2 = Real.sin θ ^ 2 := by
      calc s * Real.sin θ ^ 2 + t * Real.sin θ ^ 2 = (s + t) * Real.sin θ ^ 2 := by ring
        _ = Real.sin θ ^ 2 := by rw [hst, one_mul]
    nlinarith

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Self-Hit-Safe Source-Local Real-Wall Patch Assembly + Automatic `P₁`/`P₂` Obstacle Avoidance**:
Uses compiled source-local `CdxSolUltra_01.cdxSolUltra_source_real_wall_patches_of_compatible_diffeos`
(100% self-hit safe!) together with our compact narrow-`1/512` obstacle boxes `δ_r_of i` to assemble
`C' : SmoothCap4D b` with exact pointwise `swCaseAAltRealWallChart`, global `ClosedD2` `hFiber_iff`,
`{1/2 ≤ ‖u‖}` invariance, `{3/4 ≤ ‖u‖ < 1}` `v6StepDKbB`-clearance, AND automatic clearance of EVERY
wall patch `closedBall (c i) (a i) × ClosedD2` from ALL of `swCaseAAlt06P1WallObstacles sep`! -/
theorem swCaseAAlt06_sourceLocal_realWall_patches_v3b_and_P1_clear
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc 2) (a d : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (had : ∀ i, a i < d i)
    (hInt : ∀ i, closedBall (c i) (d i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (d i)) (ball (c j) (d j)))
    (hHalf : ∀ i, ball (c i) (d i) ⊆ ball (0 : Euc 2) (1 / 2))
    (Φ : Fin m → SmoothDiffeo4D M)
    (hAnn : ∀ i (z : Euc4), a i < ‖(euc4ToEuc2Prod z).1 - c i‖ →
      ‖(euc4ToEuc2Prod z).1 - c i‖ < d i → Φ i (C.disc.extMap z) = C.disc.extMap z)
    (hAvoid : ∀ i, Disjoint ((Φ i) '' (C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c i) (d i)})) (K_obs ∪ range b.map))
    (l_of : Fin m → Qv.Q.S.κ) (α_of θ₀_of e_of δ_r_of : Fin m → ℝ)
    (hα0 : ∀ i, 0 < α_of i) (hα200 : ∀ i, α_of i ≤ 1 / 200)
    (he_of : ∀ i, |e_of i| ≤ 4 * α_of i)
    (hδ0 : ∀ i, 0 < δ_r_of i) (hδ14 : ∀ i, δ_r_of i < 1 / 4)
    (hBox_P1 : ∀ i, ∀ r_u ∈ Set.Icc (1 - δ_r_of i) (1 + δ_r_of i),
      ∀ w ∈ Set.Icc (-(2 : ℝ)) 2, ∀ n : ClosedD2,
      swCaseAAltRealWallChart Qv (l_of i) (Real.arcsin (-(8 * α_of i))) (θ₀_of i) (e_of i)
        (WithLp.toLp 2 ![r_u, w, n.1 0, n.1 1]) ∉ swCaseAAlt06P1WallObstacles sep)
    (hExact : ∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) =
        swCaseAAltRealWallChart Qv (l_of i) (Real.arcsin (-(8 * α_of i))) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![swCaseAAlt06LinRuAt (c i) (a i) (δ_r_of i) u,
            swCaseAAlt06LinW (c i) (a i) u, v.1 0, v.1 1]))
    (hTransition : ∀ i u, u ∈ ball (c i) (d i) →
      u ∉ closedBall (c i) (a i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∉ v6StepDKbB Qv)
    (hOutside : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ ball (c i) (d i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    ∃ C' : SmoothCap4D b,
      (∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (Real.arcsin (-(8 * α_of i))) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![swCaseAAlt06LinRuAt (c i) (a i) (δ_r_of i) u,
              swCaseAAlt06LinW (c i) (a i) u, v.1 0, v.1 1])) ∧
      (∀ i u, u ∈ closedBall (c i) (a i) → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ swCaseAAlt06P1WallObstacles sep) ∧
      (∀ u, ‖u‖ < 1 → (∀ i, u ∉ closedBall (c i) (a i)) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = C.disc.framing p) ∧
      (∀ u, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) ∧
      (∀ u, (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  have hθ_of : ∀ i, |Real.arcsin (-(8 * α_of i))| ≤ 3 / 4 :=
    fun i => (swCaseAAlt06_arcsin_neg_eight_bounds (hα0 i) (hα200 i)).2.2
  have he_14 : ∀ i, |e_of i| ≤ 1 / 4 := fun i => (he_of i).trans (by linarith [hα200 i])
  have hBds (i : Fin m) (u : Euc 2) (hu : u ∈ closedBall (c i) (a i)) :=
    swCaseAAlt06_linearWall_bounds (c i) (ha i) (hδ0 i) hu
  obtain ⟨C', hPatch, hClear, hHalfFix, hFiber, hOuter⟩ :=
    cdxSolUltra_source_real_wall_patches_of_compatible_diffeos Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint C c a d ha had hInt hSep hHalf
      Φ hAnn hAvoid l_of (fun i => Real.arcsin (-(8 * α_of i))) θ₀_of e_of hθ_of he_14
      (fun i => swCaseAAlt06LinRuAt (c i) (a i) (δ_r_of i)) (fun i => swCaseAAlt06LinW (c i) (a i))
      (fun i u hu => by linarith [(hBds i u hu).1.1, hδ14 i])
      (fun i u hu => by linarith [(hBds i u hu).1.2, hδ14 i])
      (fun i u hu => (hBds i u hu).2) hExact hTransition hOutside
  refine ⟨C', hPatch, ?_, hClear, hHalfFix, hFiber, hOuter⟩
  intro i u hu v
  rw [hPatch i u hu v]
  exact hBox_P1 i _ (hBds i u hu).1 _ (abs_le.mp (hBds i u hu).2) v

/-- **Zero-`hExit` Actual-B-Partner Linear Wall Patches → `CdxAstraV3BStagePaths` (via `CdxSolUltra_03`)**:
Discharges ALL 4 fields of compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st (v6StepDKbB Qv)`
from affine `swCaseAAltRealWallChart` patches at ANY `0 < δ_r_of i < 1/4`, `0 < α_of i ≤ 1/200`,
`|e_of i| ≤ 4 * α_of i` — eliminating `hExit`, `hConvex`, `hru_pos`, `hru_le`, `hw_le`, and `hθ_of`! -/
theorem swCaseAAlt06_realChart_actualParB_linearWall_to_v3bStagePaths
    {η : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P') (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    (hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hIn34 : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ))
    (hOutside_full : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      (∀ i, u ∉ closedBall (c i) (d i)) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (l_of : Fin n → Qv.Q.S.κ) (α_of θ₀_of e_of δ_r_of : Fin n → ℝ)
    (hα0 : ∀ i, 0 < α_of i) (hα200 : ∀ i, α_of i ≤ 1 / 200)
    (he_of : ∀ i, |e_of i| ≤ 4 * α_of i)
    (hδ0 : ∀ i, 0 < δ_r_of i) (hδ14 : ∀ i, δ_r_of i < 1 / 4)
    (hPatch_lin : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (Real.arcsin (-(8 * α_of i))) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![swCaseAAlt06LinRuAt (c i) (d i) (δ_r_of i) u,
            swCaseAAlt06LinW (c i) (d i) u, v.1 0, v.1 1])) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  have hBds (i : Fin n) (u : Euc 2) (hu : u ∈ closedBall (c i) (d i)) :=
    swCaseAAlt06_linearWall_bounds (c i) (hd i) (hδ0 i) hu
  refine cdxSolUltra_stagePaths_of_convexRealPatches hLift hCorner_pw {
    n := n, c := c, d := d, D := D
    hd := fun i => (hd i).le, hD := hD, hRoom := hRoom, hSep := hSep, hIn34 := hIn34
    hTor_clear := hTor_clear, hOutside_full := hOutside_full
    l_of := l_of, θ_of := fun i => Real.arcsin (-(8 * α_of i)), θ₀_of := θ₀_of, e_of := e_of
    hθ_of := fun i => (swCaseAAlt06_arcsin_neg_eight_bounds (hα0 i) (hα200 i)).2.2
    he_of := fun i => (he_of i).trans (by linarith [hα200 i])
    ru_of := fun i => swCaseAAlt06LinRuAt (c i) (d i) (δ_r_of i)
    w_of := fun i => swCaseAAlt06LinW (c i) (d i)
    hru_pos := fun i u hu => by linarith [(hBds i u hu).1.1, hδ14 i]
    hru_le := fun i u hu => by linarith [(hBds i u hu).1.2, hδ14 i]
    hw_le := fun i u hu => (hBds i u hu).2
    hPatch_realChart := hPatch_lin
    hConvex := fun i => swCaseAAlt06_linearWall_footprint_convex (c i) (hd i) (hδ0 i) _ }

end SourceLocalV3BPatches

#print axioms swCaseAAlt06_realWallModel_mem_narrowShellC_512
#print axioms swCaseAAlt06_isClosed_P1WallObstacles
#print axioms swCaseAAlt06_realWallChart_slice_avoids_P1WallObstacles
#print axioms swCaseAAlt06_realWallChart_box_avoids_P1WallObstacles
#print axioms swCaseAAlt06_sourceLocal_realWall_patches_v3b_and_P1_clear
#print axioms swCaseAAlt06_realChart_actualParB_linearWall_to_v3bStagePaths

end Poincare4DModern.Core
