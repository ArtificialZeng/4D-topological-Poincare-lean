/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_05_AffineCleanChordOnPartnerCap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08C1_ParSubCapPrimitives4D

/-!
# Frontier #3 Path Alpha — `SwM1Donor_04A`: Offset Contact-Chart Bundles & Negative-Meridian Collar Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_04A_OffsetCollarClearance4D`)

Compact (`≤16 KB`) foundation for `SwM1Donor_04` built strictly on ALREADY-COMPILED `.olean`s
(`Sub24Seal_06`, `SwRootWire_06`, `SwAlphaBody_05`, `Sub25BInj_08C1`), reusing `Sub24Seal_06`'s
`sub24Seal06_realWallChart_regular_embedding` with zero duplicated `realWallChart` regularity proof:

1. **`swM1Donor04_halfOffset_contactChart_bundle`**:
   Packages the `GPT-V3B-39` half-offset B-partner contact chart (`α' = α / 2`, `θ = arcsin(-4 α)`,
   any signed `e ≠ 0` with `|e| ≤ α`) with `Sub24Seal_06` `ContMDiffOn ∞`, `Bijective fderiv`,
   global `Set.InjOn`, `imgBall` on `sub24Seal06WallBox`, literal full-width `v6StepDKbB Qv` iff,
   full `ClosedD2` `hFiber_iff`, and `open_disj_bdy`-safe own B-branch attachment avoidance.
2. **`swM1Donor04_cleanOffset_contactChart_bundle`**:
   Same full `Sub24Seal_06` regular embedding + `v6StepDKbB Qv` iff + own B-branch attachment
   avoidance for ANY `0 < α_end < 3 * α / 4` and ANY signed `e ≠ 0` with `|e| ≤ α / 4`.
3. **`swM1Donor04_negMeridianB_openCollar_clear`**:
   Every negative-`w₁` open-collar point (`1/2 ≤ ‖u‖ < 1, ‖w‖ ≤ 1, w 1 < 0`) in
   `(cornerChart l_y).scaledEmbed ∘ swarmMeridianBExt` avoids `v6StepDKbB Qv`, `s2bZopen Qv S1`,
   and `v5cStage1ExtObstacle S1 k_y`.
4. **`swM1Donor04_negMeridianB_wall_clear_M1_and_caps`**:
   At the limiting wall (`‖u‖ = 1, ‖w‖ ≤ 1/2, -1/2 ≤ w 1 < 0`), avoids ALL `M_A1` +
   `exactDualCore M_B1`, and whenever `w 0 ≠ 0` avoids EVERY cap core `G.C w_idx` (and characterizes
   any cap core hit as a Stage-1 B-branch at `l_y` with `w 0 = 0 ∧ w 1 = -(8 * α_w)`).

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

/-! ## Section 1: `GPT-V3B-39` Half-Offset & Clean-Offset Contact Chart Bundles (via `Sub24Seal_06` + `SwRootWire_06`) -/

section OffsetContactBundles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Full `GPT-V3B-39` Half-Offset Contact Chart Bundle (`α' = α / 2`, `θ = arcsin(-4 α)`,
any signed `e ≠ 0` with `|e| ≤ α`)** combining `Sub24Seal_06` + `SwRootWire_06`. -/
theorem swM1Donor04_halfOffset_contactChart_bundle
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (k : Qv.Q.S.κ) (j_t : Fin (S1.T k).stage.toThickened.genus)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k (j_t.cast (hG_eq k)) = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    (hpar : S1.isParTorus k (j_t.cast (hG_eq k)))
    (θ₀ : ℝ) {e : ℝ} (he0 : e ≠ 0) (he : |e| ≤ α) :
    let θ := Real.arcsin (-(8 * (α / 2)))
    0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧ |θ| ≤ 3 / 4 ∧ Real.sin θ = -(4 * α) ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swCaseAAltRealWallChart Qv l θ θ₀ e) sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e z) ∘
        swCaseAAltRealWallChart Qv l θ θ₀ e) z)) ∧
    Set.InjOn (swCaseAAltRealWallChart Qv l θ θ₀ e) sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox,
      swCaseAAltRealWallChart Qv l θ θ₀ e z ∈ (Qv.Q.cornerChart l).chart.imgBall) ∧
    (∀ {ru w : ℝ} (_hr : 0 < ru) (_hr' : ru ≤ 3 / 2) (_hw : |w| ≤ 2) (n : ClosedD2),
      let z := swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
      (z ∈ v6StepDKbB Qv ↔ ru = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) ∧
      (∀ n' : ClosedD2,
        z ∈ v6StepDKbB Qv ↔
          swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n'.1 0, n'.1 1]) ∈ v6StepDKbB Qv) ∧
      z ∉ range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inr j_t, hpar⟩).map) := by
  intro θ
  obtain ⟨hαpos, hα200, hρ8, hθ34, he14, hsinθ⟩ :=
    swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k (j_t.cast (hG_eq k)) l sgn hk hClear he
  obtain ⟨hcd, hbij, hinj, himg, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l hθ34 he0 he14
  exact ⟨hαpos, hα200, hρ8, hθ34, hsinθ, hcd, hbij, hinj, himg, fun hr hr' hw n =>
    swRootWire_halfOffset_fullFiber_avoids_parBdry_B Qv hLift hCorner S1 k j_t l sgn hk hClear
      he hr hr' hw n hpar⟩

/-- **Clean-Offset Contact Chart Bundle (`0 < α_end < 3 * α / 4`, any signed `e ≠ 0` with
`|e| ≤ α / 4`)**: full `Sub24Seal_06` regular embedding + literal full-width `v6StepDKbB Qv` iff +
strict own B-branch attachment avoidance across all of `ClosedD2`. -/
theorem swM1Donor04_cleanOffset_contactChart_bundle
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (k : Qv.Q.S.κ) (j_t : Fin (S1.T k).stage.toThickened.genus)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k (j_t.cast (hG_eq k)) = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    (hpar : S1.isParTorus k (j_t.cast (hG_eq k)))
    {α_end θ₀ e : ℝ} (hαe0 : 0 < α_end) (hαe_lt : α_end < 3 * α / 4)
    (he0 : e ≠ 0) (he : |e| ≤ α / 4) :
    let θ := Real.arcsin (-(8 * α_end))
    |θ| ≤ 3 / 4 ∧ Real.sin θ = -(8 * α_end) ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (swCaseAAltRealWallChart Qv l θ θ₀ e) sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e z) ∘
        swCaseAAltRealWallChart Qv l θ θ₀ e) z)) ∧
    Set.InjOn (swCaseAAltRealWallChart Qv l θ θ₀ e) sub24Seal06WallBox ∧
    (∀ z ∈ sub24Seal06WallBox,
      swCaseAAltRealWallChart Qv l θ θ₀ e z ∈ (Qv.Q.cornerChart l).chart.imgBall) ∧
    (∀ {ru w : ℝ} (_hr : 0 < ru) (_hr' : ru ≤ 3 / 2) (_hw : |w| ≤ 2) (n : ClosedD2),
      let z := swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![ru, w, n.1 0, n.1 1])
      (z ∈ v6StepDKbB Qv ↔ ru = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1) ∧
      z ∉ range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inr j_t, hpar⟩).map) := by
  intro θ
  have hb := hClear.1 ⟨k, j_t.cast (hG_eq k), hpar⟩
  obtain ⟨_, _, hαeq, hρeq⟩ := S1.parTorus_eq_of_kind k (j_t.cast (hG_eq k)) hk hpar
  have hαpos : 0 < α := hαeq ▸ hb.1
  have hα200 : α ≤ 1 / 200 := hαeq ▸ hb.2.1
  have hρ8 : ρ ≤ α / 8 := by rw [← hαeq, ← hρeq]; exact hb.2.2.1
  have hsinθ : Real.sin θ = -(8 * α_end) := Real.sin_arcsin (by linarith) (by linarith)
  have hθ14 : |θ| ≤ 1 / 4 := by
    have hsin14 : (3 / 100 : ℝ) < Real.sin (1 / 4) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hpi := Real.pi_gt_three
    have hmem : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · by_contra! hlt
      have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ hlt
      rw [Real.sin_neg, hsinθ] at ht; linarith
    · by_contra! hgt
      have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem hgt
      rw [hsinθ] at ht; linarith
  have hθ34 : |θ| ≤ 3 / 4 := hθ14.trans (by norm_num)
  have he14 : |e| ≤ 1 / 4 := he.trans (by linarith)
  obtain ⟨hcd, hbij, hinj, himg, hmem⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l hθ34 he0 he14
  refine ⟨hθ34, hsinθ, hcd, hbij, hinj, himg, fun {ru w} hr hr' hw n => ⟨hmem ru w n hr hr' hw, ?_⟩⟩
  intro ⟨p, hp⟩
  let q := swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half hα) hρ hρ' p
  have hcast : (j_t.cast (hG_eq k)).cast (S1.stage1_basis_props k).1.symm = j_t := Fin.ext rfl
  have hAtt : (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq) ⟨k, .inr j_t, hpar⟩).map p =
      (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map q := by
    change ((S1.T k).stage.toThickened.basisB j_t).map p = _
    rw [← hcast, (S1.stage1_basis_props k).2.2.2 (j_t.cast (hG_eq k)) p, hB p,
      ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn
        (extra05E_abs_neg_eight_le_half hα) hρ hρ').disc.agrees_boundary p]
    rfl
  have hcoord (v : ClosedD2) : |v.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  have hq : (q.1.2 : Euc 2) 1 ≤ -(8 * α) + ρ := by
    have hqcoord : (q.1.2 : Euc 2) 1 = -(8 * α) + (if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1 := rfl
    have hs : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ]
    have hp1 : |(if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1| ≤ ρ := by
      rw [abs_mul, hs]; exact mul_le_of_le_one_right hρ.le (hcoord p.1.2)
    rw [hqcoord]; linarith [(abs_le.mp hp1).2]
  let β := θ + e * n.1 1
  have hβdiff : |Real.sin β - Real.sin θ| ≤ α / 4 :=
    (Real.abs_sin_sub_sin_le β θ).trans (by
      simpa [β, abs_mul] using (mul_le_of_le_one_right (abs_nonneg e) (hcoord n)).trans he)
  have hsin_gt : -(8 * α) + ρ < Real.sin β := by linarith [(abs_le.mp hβdiff).1]
  let uVec := ru • rotAngle2D (θ₀ + e * n.1 0) torusBaseE0
  let wVec : Euc 2 := WithLp.toLp 2 ![w * (Real.cos β / Real.cos θ), Real.sin β]
  let z0 : Euc4 := WithLp.toLp 2 ![ru, w, n.1 0, n.1 1]
  have hmod : swCaseAAltRealWallModel θ θ₀ e z0 = swarmMeridianBExt (euc2ProdToEuc4 (uVec, wVec)) := by
    simp [swCaseAAltRealWallModel, z0, uVec, wVec, β]
  rw [hAtt, hLift.basisB_map_eq l q, ← swarmModelMeridianB.agrees_boundary q] at hp
  have hz := swCaseAAltRealWallModel_mem_ball4 θ θ₀ e z0 (show |z0 0| ≤ 3 / 2 by
    change |ru| ≤ 3 / 2; rwa [abs_of_pos hr])
  have hpBall := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
    (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩)
  have hmodel := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    (Metric.ball_subset_closedBall hz) (Metric.ball_subset_closedBall hpBall) hp.symm
  rw [hmod] at hmodel
  have hcos : 1 / 2 < Real.cos θ := by
    have ht : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h0 : |wVec 0| ≤ 4 := by
    change |w * (Real.cos β / Real.cos θ)| ≤ 4
    rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < Real.cos θ)]
    have hrat : |Real.cos β| / Real.cos θ ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.cos θ)]; linarith [Real.abs_cos_le_one β]
    exact (mul_le_mul hw hrat (div_nonneg (abs_nonneg _) (by linarith)) (by norm_num)).trans (by norm_num)
  have habs := (swCaseAAlt_swarmMeridianBExt_eq_handle_iff uVec wVec h0 (Real.abs_sin_le_one _) q.1).mp hmodel
  have hv : Real.sin β = (q.1.2 : Euc 2) 1 := congrArg (fun v : Euc 2 => v 1) habs.2
  linarith

end OffsetContactBundles

/-! ## Section 2: Open-Collar & Limiting-Wall Obstacle Clearance in `swarmMeridianBExt` -/

section CollarAndWallClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

lemma swM1Donor04_meridianB_mem_imgBall (m : Qv.Q.S.κ) (p : StandardHandle) :
    (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈ (Qv.Q.cornerChart m).chart.imgBall :=
  (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
    ⟨swarmModelMeridianB.framing p, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩

/-- Every open-collar point `(cornerChart l_y).scaledEmbed (swarmMeridianBExt (u, w))` with
`1/2 ≤ ‖u‖ < 1`, `‖w‖ ≤ 1`, and `w 1 < 0` unconditionally avoids `v6StepDKbB Qv`, ALL of
`s2bZopen Qv S1`, and ALL of `v5cStage1ExtObstacle S1 k_y` (and lies in `range capB.framing`). -/
theorem swM1Donor04_negMeridianB_openCollar_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (k_y l_y : Qv.Q.S.κ) {u w : Euc 2}
    (hu_lo : 1 / 2 ≤ ‖u‖) (hu_lt : ‖u‖ < 1) (hw : ‖w‖ ≤ 1) (hw1 : w 1 < 0) :
    let q := (Qv.Q.cornerChart l_y).chart.scaledEmbed (swarmMeridianBExt (euc2ProdToEuc4 (u, w)))
    q ∉ v6StepDKbB Qv ∧ q ∉ s2bZopen Qv S1 ∧ q ∉ SwarmV5Close.v5cStage1ExtObstacle S1 k_y ∧
      q ∈ Set.range (outCaps.toF3S2.clean.capB l_y).disc.framing := by
  intro q
  have hCorner := hFull.cornerChart_imgBall_pairwise_disjoint
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩)
  have hq_eq : q = (outCaps.toF3S2.clean.capB l_y).disc.framing p :=
    (outCaps.toF3S2.clean.capB_outer_eq l_y p hu_lo).symm
  have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr hu_lt
  have hq_img : q ∈ (Qv.Q.cornerChart l_y).chart.imgBall := swM1Donor04_meridianB_mem_imgBall l_y p
  have hq_car : q ∈ outCaps.toF3S2.clean.carrierUnion :=
    Set.mem_iUnion.mpr ⟨l_y, Or.inr ⟨p, hq_eq.symm⟩⟩
  have hq_Zex : q ∈ Z_extra := hCar_sub hq_car
  have hNot_bB : q ∉ v6StepDKbB Qv := by
    rintro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨m, a, ha⟩
    have hml : m = l_y := by
      by_contra hne
      rw [hLift.basisB_map_eq m a, ← swarmModelMeridianB.agrees_boundary a] at ha
      exact disjoint_left.mp (hCorner hne) (ha ▸ swM1Donor04_meridianB_mem_imgBall m a.1) hq_img
    subst hml
    rw [hLift.basisB_map_eq m a, ← swarmModelMeridianB.agrees_boundary a] at ha
    have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨a.1, rfl⟩)))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))) ha
    have hp_eq := swarmMeridianB_handle_injective hmod
    have h1 : ‖(a.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
    have h2 : (a.1.1 : Euc 2) = u := congrArg (fun r : StandardHandle => (r.1 : Euc 2)) hp_eq
    rw [h2] at h1; linarith
  have hNot_bdy : ∀ m, q ∉ Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
    intro m hmem
    rcases hmem with ⟨a, ha⟩ | ⟨a, ha⟩
    · have ha_eq : (outCaps.toF3S2.clean.capA m).disc.framing a.1 = q := by
        rw [(outCaps.toF3S2.clean.capA m).disc.agrees_boundary a]; exact ha
      have ha_ge : (1 / 2 : ℝ) ≤ ‖(a.1.1 : Euc 2)‖ := by
        rw [mem_sphere_zero_iff_norm.mp a.2]; norm_num
      by_cases hml : m = l_y
      · subst hml
        exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB m)
          ⟨a.1, ha_ge, ha_eq⟩ ⟨p, hq_eq.symm⟩
      · exact disjoint_left.mp (hCorner hml)
          (ha_eq ▸ outCaps.toF3S2.capA_outer_mem_imgBall m a.1 ha_ge) hq_img
    · exact hNot_bB (Set.mem_iUnion.mpr ⟨m, a, ha⟩)
  have hNot_ns : ∀ m, q ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
    intro m hm
    by_cases hml : m = l_y
    · subst hml
      rcases hm with ⟨z, hz, hzEq⟩ | ⟨_, ⟨r_p, hrp, rfl⟩, hrEq⟩
      · rcases sub25BInj_exactNeck_sub_body_union_punc hLift m ⟨_, ⟨z, hz, rfl⟩, hzEq⟩ with hB | hP
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body m) ⟨p, hp_open, hq_eq.symm⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc m m) ⟨p, hq_eq.symm⟩ hP
      · have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨r_p, rfl⟩)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))) hrEq
        have hpeq := swarmMeridianB_handle_injective hmod
        have hw1_eq := congrArg (fun x : StandardHandle => (x.2 : Euc 2) 1) hpeq
        rw [hrp.2] at hw1_eq
        exact hw1.ne hw1_eq.symm
    · exact disjoint_left.mp (hCorner hml) (sub25BInj_neckSlab_sub_imgBall m hm) hq_img
  have hNot_tor : ∀ k j, q ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
    intro k j htor
    have hEx := hClear.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      rw [hk] at hEx
      exact disjoint_left.mp hEx.2 htor (Or.inl (Or.inl hq_Zex))
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      rcases hsub htor with hKn | hPar
      · exact disjoint_left.mp hKn_disj hKn (Or.inl (Or.inl hq_Zex))
      · rcases (SwarmV5.swarmLiftParTorus Qv hLift m sgn hα' hρ0' hρ').subset_body_union_puncture hPar with hB | hP
        · by_cases hml : l_y = m
          · subst hml
            exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l_y) ⟨p, hp_open, hq_eq.symm⟩ hB
          · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l_y m hml) ⟨p, hq_eq.symm⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l_y m) ⟨p, hq_eq.symm⟩ hP
  have hNot_S1 : ∀ k, q ∉ (S1.T k).stage.toThickened.thickening := by
    intro k hS1
    rw [S1.stage1_thickening_eq] at hS1
    rcases hS1 with hRet | hTor
    · exact disjoint_left.mp (hClear.2.2.2.2.1 k) hRet hq_Zex
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      exact hNot_tor k j hj
  have hNot_col : ∀ m, q ∉ Set.range (Qv.Q.S.outerCollar m).collarMap := fun m hm =>
    disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l_y m) ⟨p, hq_eq.symm⟩ hm
  refine ⟨hNot_bB, ?_, ?_, ⟨p, hq_eq.symm⟩⟩
  · rintro ((hS1 | (((hW | hCol) | hBdy) | hNS)) | hCres)
    · rcases Set.mem_iUnion.mp hS1 with ⟨k, hk⟩; exact hNot_S1 k hk
    · exact disjoint_left.mp (outCaps.toF3S2.clean.capB l_y).disc.disjoint_K ⟨p, hq_eq.symm⟩ hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, x, _, hx⟩; exact hNot_col m ⟨x, hx⟩
    · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩; exact hNot_bdy m hm
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩; exact hNot_ns m hm
    · rcases Set.mem_iUnion.mp hCres with ⟨m, z, hz, hzEq⟩
      rcases extra05E_crescent_sub_body_union_punc Qv hLift m ⟨z, hz, hzEq⟩ with hB | hP
      · by_cases hml : l_y = m
        · subst hml
          exact disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l_y) ⟨p, hp_open, hq_eq.symm⟩ hB
        · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l_y m hml) ⟨p, hq_eq.symm⟩ hB
      · exact disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l_y m) ⟨p, hq_eq.symm⟩ hP
  · rintro ((hS1 | hLoc) | (hOwn | hFor))
    · rcases Set.mem_iUnion.mp hS1 with ⟨⟨k, _⟩, hk⟩; exact hNot_S1 k hk
    · rcases Set.mem_iUnion.mp hLoc with ⟨k₂, h2⟩
      rcases Set.mem_iUnion.mp h2 with ⟨j₂, hj₂⟩
      have hEx := hClear.2.2.2.1 k₂ j₂
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => simp only [hk] at hj₂; exact hj₂.elim
      | localFill =>
        simp only [hk] at hj₂; rw [hk] at hEx
        exact disjoint_left.mp hEx.1 hj₂ (Or.inl (Or.inl hq_Zex))
    · rcases hOwn with ⟨x, _, hx⟩; exact hNot_col k_y ⟨x, hx⟩
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, _⟩, hm⟩; exact hNot_col m hm

/-- At the limiting wall `‖u‖ = 1` with `‖w‖ ≤ 1/2` and `-1/2 ≤ w 1 < 0`, the point
`q_wall = (cornerChart l_y).scaledEmbed (swarmMeridianBExt (u, w))` ALWAYS avoids ALL `M_A1` cores
and ALL `exactDualCore M_B1`; and whenever `w 0 ≠ 0`, it ALSO avoids EVERY generic cap core `G.C w_idx`! -/
theorem swM1Donor04_negMeridianB_wall_clear_M1_and_caps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (l_y : Qv.Q.S.κ) {u w : Euc 2}
    (hu1 : ‖u‖ = 1) (hw : ‖w‖ ≤ 1 / 2) (hw1_lo : -(1 / 2 : ℝ) ≤ w 1) (hw1_neg : w 1 < 0) :
    let q := (Qv.Q.cornerChart l_y).chart.scaledEmbed (swarmMeridianBExt (euc2ProdToEuc4 (u, w)))
    q ∉ (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    (w 0 ≠ 0 → ∀ w_idx, q ∉ Set.range (G.C w_idx).disc.core) ∧
    (∀ w_idx, q ∈ Set.range (G.C w_idx).disc.core →
      ∃ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
        (hpar : S1.isParTorus k (j.cast (sep.hG_eq k))),
        w_idx = ⟨k, .inr j, hpar⟩ ∧
        S1.parTorusLabel k (j.cast (sep.hG_eq k)) hpar = l_y ∧
        w 0 = 0 ∧ w 1 = -(8 * S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar)) := by
  intro q
  have hCorner := hFull.cornerChart_imgBall_pairwise_disjoint
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩,
    ⟨w, mem_closedBall_zero_iff.mpr (hw.trans (by norm_num))⟩)
  let a_q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu1⟩
  have hq_bB : q = (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map a_q := by
    rw [hLift.basisB_map_eq l_y a_q, ← swarmModelMeridianB.agrees_boundary a_q]; rfl
  have hq_img : q ∈ (Qv.Q.cornerChart l_y).chart.imgBall := swM1Donor04_meridianB_mem_imgBall l_y p
  have hq_capB : q = (outCaps.toF3S2.clean.capB l_y).disc.framing p :=
    (outCaps.toF3S2.clean.capB_outer_eq l_y p (by change 1 / 2 ≤ ‖u‖; linarith)).symm
  have hq_Zopen : q ∈ s2bZopen Qv S1 :=
    Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l_y, Or.inr ⟨a_q, hq_bB.symm⟩⟩))))
  have hNot_M1 : q ∉ ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
    intro hm
    rcases Set.mem_iUnion.mp hm with ⟨m, ⟨v, hv⟩ | hDual⟩
    · by_cases hv_lt : ‖(v : Euc 2)‖ < 1 / 2
      · exact disjoint_left.mp (sep.hMA1_inner_clear_capBdy m l_y) ⟨v, hv_lt, hv⟩ (Or.inr ⟨a_q, hq_bB.symm⟩)
      · have hv_ge : 1 / 2 ≤ ‖(v : Euc 2)‖ := not_lt.mp hv_lt
        let pv : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEqA : (outCaps.toF3S2.clean.capA m).disc.framing pv = q :=
          (sep.hMA1_collar m pv hv_ge).symm.trans hv
        by_cases hml : m = l_y
        · subst hml
          exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB m) ⟨pv, hv_ge, hEqA⟩ ⟨p, hq_capB.symm⟩
        · exact disjoint_left.mp (hCorner hml) (hEqA ▸ outCaps.toF3S2.capA_outer_mem_imgBall m pv hv_ge) hq_img
    · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hDual
      rcases hDual with hNS | ⟨v, hv_lt, hv⟩
      · by_cases hml : m = l_y
        · subst hml
          rcases hNS with ⟨z, hz, hzEq⟩ | ⟨_, ⟨r_p, hrp, rfl⟩, hrEq⟩
          · have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (v0ModelExactNeck_fst_snd hz).2.2.2.2.2))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))) hzEq
            have h1 : 63 / 64 ≤ ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (z.1, 0))‖ := by
              rw [(v0ModelExactNeck_fst_snd hz).2.2.1]; exact (v0ModelExactNeck_fst_snd hz).2.2.2.1
            let x : ℝ := -w 1 / 8
            have hx0 : 0 < x := by dsimp [x]; linarith
            have hx16 : x ≤ 1 / 16 := by dsimp [x]; linarith
            have hcs : 1 < Real.cos x + Real.sin x := by
              have hc := Real.one_sub_sq_div_two_le_cos (x := x)
              have hs := Real.sin_gt_sub_cube hx0
              have hx2 : x ^ 2 ≤ x / 16 := by nlinarith
              have hx3 : x ^ 3 ≤ x / 256 := by nlinarith
              linarith
            have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ < 63 / 64 := by
              change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p))‖ < _
              unfold swarmMeridianBExt
              simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                euc4ToEuc2Prod_euc2ProdToEuc4, handleToEuc4, p]
              have hw_eq : w 1 / 8 = -x := by dsimp [x]; ring
              rw [hw_eq, Real.cos_neg, Real.sin_neg, sub_neg_eq_add, norm_smul,
                Real.norm_of_nonneg (by linarith [Real.cos_le_one x, Real.sin_le_one x]),
                norm_swarmDiskShift2D, norm_neg, hu1, mul_one]
              linarith
            rw [hmod] at h1; linarith
          · have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨r_p, rfl⟩)))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))) hrEq
            have hw1_eq := congrArg (fun r : StandardHandle => (r.2 : Euc 2) 1) (swarmMeridianB_handle_injective hmod)
            rw [hrp.2] at hw1_eq; exact hw1_neg.ne hw1_eq.symm
        · exact disjoint_left.mp (hCorner hml) (sub25BInj_neckSlab_sub_imgBall m hNS) hq_img
      · exact disjoint_left.mp (sep.hMB1_inner_clear_capBdy m l_y) ⟨v, hv_lt, hv⟩ (Or.inr ⟨a_q, hq_bB.symm⟩)
  have hCapChar : ∀ w_idx, q ∈ Set.range (G.C w_idx).disc.core →
      ∃ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
        (hpar : S1.isParTorus k (j.cast (sep.hG_eq k))),
        w_idx = ⟨k, .inr j, hpar⟩ ∧
        S1.parTorusLabel k (j.cast (sep.hG_eq k)) hpar = l_y ∧
        w 0 = 0 ∧ w 1 = -(8 * S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar) := by
    rintro ⟨k, ⟨j | j, hpar⟩⟩ ⟨v, hv⟩
    · have hv_not_open : (v : Euc 2) ∉ OpenD2 := fun hopen => G.open_disj ⟨k, ⟨.inl j, hpar⟩⟩ v hopen (hv.symm ▸ hq_Zopen)
      have hv1 : ‖(v : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2)
        (le_of_not_gt fun h => hv_not_open (mem_ball_zero_iff.mpr h))
      have hv_ge : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ := by linarith
      let pv : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hGeq : (G.C ⟨k, ⟨.inl j, hpar⟩⟩).disc.core v =
          ((outCaps.toF3S2.clean.capA (S1.parTorusLabel k (j.cast (sep.hG_eq k)) hpar)).swarmParSubCap
            (S1.parTorusSgn k (j.cast (sep.hG_eq k)) hpar)
            (extra05E_abs_eight_le_half (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).1)
            (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.1
            (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.2).disc.framing pv := by
        change (G.C ⟨k, ⟨.inl j, hpar⟩⟩).disc.framing pv = _
        rw [G.collar ⟨k, ⟨.inl j, hpar⟩⟩ pv (by
          have hr : G.r_col ⟨k, ⟨.inl j, hpar⟩⟩ < 1 := (G.hr_col _).2
          change G.r_col _ ≤ ‖(v : Euc 2)‖; linarith)]
        exact (sep.hCpar_collar k j hpar pv hv_ge).1
      rw [hGeq] at hv
      obtain ⟨u', w', _, _, hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem
        (outCaps.toF3S2.clean.capA (S1.parTorusLabel k (j.cast (sep.hG_eq k)) hpar))
        (S1.parTorusSgn k (j.cast (sep.hG_eq k)) hpar)
        (extra05E_abs_eight_le_half (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).1)
        (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.1
        (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.2 pv
      rw [hF] at hv
      let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hpar
      by_cases hml : m = l_y
      · exfalso
        exact disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB m)
          ⟨(u', w'), by change 1 / 2 ≤ ‖(u' : Euc 2)‖; rw [hn]; exact hv_ge, hv⟩ ⟨p, hml ▸ hq_capB.symm⟩
      · exfalso
        exact disjoint_left.mp (hCorner hml)
          (hv ▸ outCaps.toF3S2.capA_outer_mem_imgBall m (u', w') (by change 1 / 2 ≤ ‖(u' : Euc 2)‖; rw [hn]; exact hv_ge)) hq_img
    · have hv_not_open : (v : Euc 2) ∉ OpenD2 := fun hopen => G.open_disj ⟨k, ⟨.inr j, hpar⟩⟩ v hopen (hv.symm ▸ hq_Zopen)
      have hv1 : ‖(v : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2)
        (le_of_not_gt fun h => hv_not_open (mem_ball_zero_iff.mpr h))
      have hv_ge : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ := by linarith
      let pv : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hpar
      let α_w := S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hpar
      have hGeq : (G.C ⟨k, ⟨.inr j, hpar⟩⟩).disc.core v =
          ((outCaps.toF3S2.clean.capB m).swarmParSubCap
            (S1.parTorusSgn k (j.cast (sep.hG_eq k)) hpar)
            (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).1)
            (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.1
            (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.2).disc.framing pv := by
        change (G.C ⟨k, ⟨.inr j, hpar⟩⟩).disc.framing pv = _
        rw [G.collar ⟨k, ⟨.inr j, hpar⟩⟩ pv (by
          have hr : G.r_col ⟨k, ⟨.inr j, hpar⟩⟩ < 1 := (G.hr_col _).2
          change G.r_col _ ≤ ‖(v : Euc 2)‖; linarith)]
        exact (sep.hCpar_collar k j hpar pv hv_ge).2
      rw [hGeq] at hv
      obtain ⟨u', w', _, hw', hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem
        (outCaps.toF3S2.clean.capB m)
        (S1.parTorusSgn k (j.cast (sep.hG_eq k)) hpar)
        (extra05E_abs_neg_eight_le_half (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).1)
        (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.1
        (S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hpar).2.2 pv
      rw [hF, outCaps.toF3S2.clean.capB_outer_eq m (u', w') (by change 1 / 2 ≤ ‖(u' : Euc 2)‖; rw [hn]; exact hv_ge)] at hv
      have hml : m = l_y := by
        by_contra hne
        exact disjoint_left.mp (hCorner hne) (hv ▸ swM1Donor04_meridianB_mem_imgBall m (u', w')) hq_img
      subst hml
      have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨(u', w'), rfl⟩)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))) hv
      have hpeq := swarmMeridianB_handle_injective hmod
      have hw_eq : w'.1 = w := congrArg (fun r : StandardHandle => (r.2 : Euc 2)) hpeq
      have hw0 : w 0 = 0 := by
        have h := congrArg (fun x : Euc 2 => x 0) (hw'.symm.trans hw_eq)
        simp only [pv, PiLp.zero_apply, mul_zero, Matrix.cons_val_zero] at h
        exact h.symm
      have hw1 : w 1 = -(8 * α_w) := by
        have h := congrArg (fun x : Euc 2 => x 1) (hw'.symm.trans hw_eq)
        simp only [pv, PiLp.zero_apply, mul_zero, add_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero] at h
        exact h.symm
      exact ⟨k, j, hpar, rfl, rfl, hw0, hw1⟩
  refine ⟨hNot_M1, fun hw0 w_idx hmem => ?_, hCapChar⟩
  obtain ⟨_, _, _, _, _, h0, _⟩ := hCapChar w_idx hmem
  exact hw0 h0

end CollarAndWallClearance

#print axioms swM1Donor04_halfOffset_contactChart_bundle
#print axioms swM1Donor04_cleanOffset_contactChart_bundle
#print axioms swM1Donor04_negMeridianB_openCollar_clear
#print axioms swM1Donor04_negMeridianB_wall_clear_M1_and_caps

end Poincare4DModern.Core
