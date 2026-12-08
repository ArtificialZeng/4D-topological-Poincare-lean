/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_07_EmptyBandRealWallDocks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D

/-!
# Pre-Wall `capB` Collar 4D Underpass Tubes & Global Slide Diffeomorphisms to Empty-Band Docks (`Sub24Seal_08`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_08_CapBCollarUnderpassDock4D`)

Upgrades `GPT-V3B-40` (`CollarDockAudit.lean`) from a continuous path to explicit **`C^∞`, `Bijective fderiv`,
globally `Set.InjOn` 4D embedded pre-wall underpass tubes + compactly-supported global `SmoothDiffeo4D M`
slides** inside `(oc.toF3S2.clean.capB l).disc.extMap`, bridging any B-partner collar point `u_stop`
(`max (G.r_col y) (1 - δ_pre) ≤ ‖u_stop‖ < 1`) directly to the front door `![r_lane, 0, 0, 0]` of any
`Sub24Seal_07` empty-band real-wall dock `B_dock p` (`α_dock < α_old`) while clearing EVERY obstacle:

1. **`sub24Seal08_capB_openCollar_clear_staticObs_wall_and_donors`**:
   Every open-disk point `p_cap : StandardHandle` (`‖p_cap.1‖ < 1`) of `oc.toF3S2.clean.capB l`
   algebraically avoids full-width `v6StepDKbB Qv`, `swM1Donor_staticObs Qv S1` (ALL Stage-1
   thickenings `⋃ m, (S1.T m)`, ALL `.localFill`, ALL own & foreign `outerCollar`),
   `stage3WhitneyObstacle`, `extra05E_crescentUnion`, AND EVERY lifted parallel torus (both donor
   banks `D & E`)!
2. **`sub24Seal08_capB_preWallBand_clear_all`**:
   Compactness (`generalized_tube_lemma`) on `{r_u = 1, w₀ = 0, w₁ ∈ [-w_max, -w_min], φ ∈ [0, 2π]}`
   produces `δ_pre ∈ (0, 1 / 4)` such that EVERY point of the pre-wall collar band
   `1 - δ_pre ≤ r_u < 1, |w₀| ≤ δ_pre, w₁ ∈ [-w_max - δ_pre, -w_min + δ_pre]` simultaneously clears
   `v6StepDKbB Qv`, ALL of `sub24Seal07AllDockObstacles sep` (incl. `M_A1` & `swarmRound2ExactDualCore`!),
   AND EVERY reserved donor!
3. **`sub24Seal08_underpassCoord_regular_injOn`**:
   Explicit 4D underpass coordinate map `(t, w₀, n₀, n₁) ↦ ((r_lane + ε_r n₁) e^{i((1-t)φ₀ + t θ₀ + ε_φ n₀)}, (w₀, (1-t)(-8α_old) + t(-8α_dock)))`
   (`α_dock < α_old`): `ContDiff ℝ ∞`, globally `Set.InjOn`, and `Bijective fderiv` (exact 4-row lower-triangular
   Jacobian, zero `audit_opposite_label_collision`!).
4. **`sub24Seal08_bPartner_underpass_tube_and_slide_diffeo`**:
   Composes `(oc.toF3S2.clean.capB l).disc.extMap ∘ sub24Seal08UnderpassCoord` and invokes compiled
   `SwV3BGlue_04A.swV3BGlue04_guidedTube_slide_diffeo` to deliver a compactly-supported global
   `SmoothDiffeo4D M` `Φ_slide` supported strictly inside the radial lane `(r_lane - ε_r, r_lane + ε_r)`
   (automatically pairwise-disjoint across distinct lanes `r_lane p`!), avoiding ALL of `v6StepDKbB Qv`,
   `sub24Seal07AllDockObstacles sep`, and ALL donors, and rigidly transporting `(G.C y).disc.core u_stop`
   directly to `swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * α_dock))) θ₀ e_dock ![r_lane, 0, 0, 0]`!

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

/-! ## Section 1: Open `capB` Collar Clearance & Pre-Wall Band `M_A1` / `exactDualCore` Clearance -/

section CapBCollarClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Algebraic Open-`capB` Clearance**:
Every open-disk point `p_cap : StandardHandle` (`‖p_cap.1‖ < 1`) of `oc.toF3S2.clean.capB l`
simultaneously avoids full-width `v6StepDKbB Qv`, `swM1Donor_staticObs Qv S1` (ALL Stage-1
thickenings, ALL `.localFill`, ALL own & foreign `outerCollar`), `stage3WhitneyObstacle`,
`extra05E_crescentUnion`, AND EVERY lifted parallel torus (both donor banks `D & E`)! -/
theorem sub24Seal08_capB_openCollar_clear_staticObs_wall_and_donors
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_rest : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ Z_rest) ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (l : Qv.Q.S.κ) (p_cap : StandardHandle) (hp : ‖(p_cap.1 : Euc 2)‖ < 1) :
    let pt := (oc.toF3S2.clean.capB l).disc.framing p_cap
    pt ∉ v6StepDKbB Qv ∧
    pt ∉ swM1Donor_staticObs Qv S1 ∧
    pt ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧
    pt ∉ extra05E_crescentUnion Qv ∧
    (∀ (m : Qv.Q.S.κ) (sgn : Bool) {a v : ℝ} (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
      pt ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap '' swarmFullThickTorus4D) := by
  intro pt
  have hp_open : (p_cap.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr hp
  have hpt_open : pt ∈ (oc.toF3S2.clean.capB l).disc.framing ''
      {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := ⟨p_cap, hp_open, rfl⟩
  have hpt_car : pt ∈ oc.toF3S2.clean.carrierUnion :=
    Set.mem_iUnion.mpr ⟨l, Or.inr ⟨p_cap, rfl⟩⟩
  have hpt_Z : pt ∈ (oc.toF3S2.clean.carrierUnion ∪ Z_rest) ∪ cdxUltra25B_angularReserveUnion Qv :=
    Or.inl (Or.inl hpt_car)
  have hNot_par : ∀ (m : Qv.Q.S.κ) (sgn : Bool) {a v : ℝ}
      (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
      pt ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap '' swarmFullThickTorus4D := by
    intro m sgn a v ha hv0 hv ⟨w, hw, hEq⟩
    have hmem_car : pt ∈ Qv.swarmClosedTorusCarrier m := by
      rw [← hEq, (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap_eq w]
      rcases swarmParTorusMap_mem_stage_union_puncture sgn ha hv0 hv hw with hB | ⟨q, hq⟩
      · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hB, rfl⟩
      · right; exact ⟨q, by rw [hLift.puncture_framing_eq m q, hq]⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (l, true) m) hpt_open hmem_car
  refine ⟨?_, ?_, ?_, ?_, hNot_par⟩
  · intro hwall
    rcases Set.mem_iUnion.mp hwall with ⟨m, q, hqm⟩
    have hbody : pt ∈ (Qv.Q.transverseSurface m).body.thickening :=
      hqm ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (l, true) m) hpt_open (Or.inl hbody)
  · rintro ((hS1 | hLoc) | hCol)
    · rcases Set.mem_iUnion.mp hS1 with ⟨k, hk_mem⟩
      rw [S1.stage1_thickening_eq] at hk_mem
      rcases hk_mem with hBase | hTor
      · exact Set.disjoint_left.mp (hClear.1.1.2.2.2.2.1 k) hBase hpt_Z
      · rcases Set.mem_iUnion.mp hTor with ⟨j, hj_mem⟩
        have hk := hClear.1.1.2.2.2.1 k j
        cases hkind : S1.kind k j with
        | localFill =>
          rw [hkind] at hk
          exact Set.disjoint_left.mp hk.2 hj_mem (Or.inl (Or.inl hpt_Z))
        | parallelTorus m sgn a v ha hv0 hv _ _ =>
          rw [hkind] at hk
          obtain ⟨N, _, hSub, hN⟩ := hk
          rcases hSub hj_mem with hNmem | hPmem
          · exact Set.disjoint_left.mp hN hNmem (Or.inl (Or.inl hpt_Z))
          · exact hNot_par m sgn ha hv0 hv hPmem
    · rcases Set.mem_iUnion.mp hLoc with ⟨k, hk_loc⟩
      rcases Set.mem_iUnion.mp hk_loc with ⟨j, hj_loc⟩
      have hk := hClear.1.1.2.2.2.1 k j
      cases hkind : S1.kind k j with
      | parallelTorus => simp only [hkind] at hj_loc; exact hj_loc
      | localFill =>
        rw [hkind] at hk; simp only [hkind] at hj_loc
        exact Set.disjoint_left.mp hk.1 hj_loc (Or.inl (Or.inl hpt_Z))
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_collar l m) ⟨p_cap, rfl⟩ hm
  · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB l).disc.disjoint_K ⟨p_cap, rfl⟩
  · rintro hCr
    rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (l, true) m) hpt_open
      (extra05E_crescent_sub_body_union_punc Qv hLift m hm)

private lemma sub24Seal08_meridianB_slice_clear_M1
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (l : Qv.Q.S.κ) (φ w₁ : ℝ) (hw_lo : -(1 / 20 : ℝ) ≤ w₁) (hw_hi : w₁ < 0) :
    let u_pt : ClosedD2 := ⟨rotAngle2D φ torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let w_pt : ClosedD2 := ⟨WithLp.toLp 2 ![0, w₁], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![0, w₁] : Euc 2)‖ ^ 2 = w₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, w₁] : Euc 2)]⟩
    (oc.toF3S2.clean.capB l).disc.framing (u_pt, w_pt) ∉
      ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
  intro u_pt w_pt
  have hu1 : ‖(u_pt : Euc 2)‖ = 1 := by
    change ‖rotAngle2D φ torusBaseE0‖ = 1; rw [norm_rotAngle2D, norm_torusBaseE0]
  have hcol_eq : (oc.toF3S2.clean.capB l).disc.framing (u_pt, w_pt) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing (u_pt, w_pt)) :=
    oc.toF3S2.clean.capB_outer_eq l (u_pt, w_pt) (by rw [hu1]; norm_num)
  let z : Euc4 := swarmModelMeridianB.framing (u_pt, w_pt)
  let x : M := (Qv.Q.cornerChart l).chart.scaledEmbed z
  have hpi := Real.pi_gt_three
  set y : ℝ := w₁ / 8
  have hny_pos : 0 < -y := by dsimp only [y]; linarith
  have hny_small : -y ≤ 1 / 160 := by dsimp only [y]; linarith
  have ha_pos : 0 < 1 - (Real.cos y + Real.sin y) / 64 := by
    linarith [Real.cos_le_one y, Real.sin_le_one y]
  have hb_pos : 0 < 1 - (Real.cos y - Real.sin y) / 64 := by
    linarith [Real.cos_le_one y, (abs_le.mp (Real.abs_sin_le_one y)).1]
  have hz_eq : z = euc2ProdToEuc4
      ((1 - (Real.cos y + Real.sin y) / 64) • rotAngle2D (swarmShiftAngle 0) torusBaseE0,
        (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_pt.1)) := by
    dsimp only [z, swarmModelMeridianB, y]
    unfold swarmMeridianBExt
    simp only [ContinuousMap.coe_mk, handleToEuc4, euc4FstCLM, euc4SndCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, w_pt]
    rw [show (![0, w₁] : Fin 2 → ℝ) 0 = 0 from rfl,
      show (![0, w₁] : Fin 2 → ℝ) 1 = w₁ from rfl, zero_div]
  have hfst_norm : ‖euc4FstCLM z‖ = 1 - (Real.cos y + Real.sin y) / 64 := by
    rw [hz_eq]
    have h1 : euc4FstCLM (euc2ProdToEuc4
        ((1 - (Real.cos y + Real.sin y) / 64) • rotAngle2D (swarmShiftAngle 0) torusBaseE0,
          (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_pt.1))) =
        (1 - (Real.cos y + Real.sin y) / 64) • rotAngle2D (swarmShiftAngle 0) torusBaseE0 := by
      simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, norm_smul, Real.norm_of_nonneg ha_pos.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hsnd_norm : ‖euc4SndCLM z‖ = 1 - (Real.cos y - Real.sin y) / 64 := by
    rw [hz_eq]
    have h2 : euc4SndCLM (euc2ProdToEuc4
        ((1 - (Real.cos y + Real.sin y) / 64) • rotAngle2D (swarmShiftAngle 0) torusBaseE0,
          (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_pt.1))) =
        (1 - (Real.cos y - Real.sin y) / 64) • swarmDiskShift2D (-u_pt.1) := by
      simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h2, norm_smul, Real.norm_of_nonneg hb_pos.le, norm_swarmDiskShift2D, norm_neg, hu1, mul_one]
  have hsin_ny_pos : 0 < Real.sin (-y) := Real.sin_pos_of_pos_of_lt_pi hny_pos (by linarith)
  have hsin_y_neg : Real.sin y < 0 := by rw [← neg_neg y, Real.sin_neg]; linarith
  have hcs_add_lt : Real.cos y + Real.sin y < 1 := by linarith [Real.cos_le_one y]
  have hcs_sub_gt : 1 < Real.cos y - Real.sin y := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := y)
    have hs := Real.sin_gt_sub_cube hny_pos
    rw [Real.sin_neg] at hs
    have hy2 : y ^ 2 ≤ (-y) / 100 := by nlinarith
    have hy3 : (-y) ^ 3 ≤ (-y) / 10000 := by nlinarith
    linarith
  have hfst_gt : (63 / 64 : ℝ) < ‖euc4FstCLM z‖ := by rw [hfst_norm]; linarith
  have hsnd_lt : ‖euc4SndCLM z‖ < (63 / 64 : ℝ) := by rw [hsnd_norm]; linarith
  have hdiff_512 : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 512 := by
    have h1 : Real.sin (-y) ≤ -y := Real.sin_le hny_pos.le
    have h2 : -Real.sin y = Real.sin (-y) := (Real.sin_neg y).symm
    rw [hfst_norm, hsnd_norm]; linarith
  have hrho : SwarmV5Geom.cliffRhoSq z = SwarmV5Geom.cliffR0 ^ 2 := by
    unfold SwarmV5Geom.cliffRhoSq SwarmV5Geom.cliffR0
    rw [hfst_norm, hsnd_norm, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs2 := Real.cos_sq_add_sin_sq y; nlinarith
  have hz_nar512 : z ∈ sub24ModelNarrowClosedShellC (1 / 512) :=
    ⟨⟨hrho.le, (hsnd_lt.trans hfst_gt).le, hfst_gt.le⟩, hdiff_512⟩
  have hz_ball4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz_nar512.1))
  have hx_nar : x ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) := Set.mem_iUnion.mpr ⟨l, z, hz_nar512, rfl⟩
  have hx_car : x ∈ Qv.swarmClosedTorusCarrier l :=
    s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz_nar512.1, rfl⟩
  have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
  rw [hcol_eq]; change x ∉ _
  rintro hM1
  rcases Set.mem_iUnion.mp hM1 with ⟨m, hMA | hMB⟩
  · rcases hMA with ⟨u, huEq⟩
    by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global m).1 ⟨u, hu_half, huEq⟩ hx_nar
    · have hu_ge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := le_of_not_gt hu_half
      have hcol : (sep.M_A1 m).disc.core u = (oc.toF3S2.clean.capA m).disc.core u :=
        sep.hMA1_collar m (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu_ge
      rw [hcol] at huEq
      by_cases hu_open : (u : Euc 2) ∈ OpenD2
      · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (m, false) l)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, huEq⟩ hx_car
      · have hu_one : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hu_open (mem_ball_zero_iff.mpr h))
        by_cases hml : m = l
        · subst hml
          let pa : attachingRegion :=
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_one⟩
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
            have h0 := swarmModelMeridianA_snd_norm_gt_one pa.1; rw [hzw] at h0; exact h0
          linarith
        · rcases hx_car with hB | hP
          · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_foreign_body m l hml)
              ((oc.toF3S2.clean.capA m).disc.range_core_subset ⟨u, huEq⟩) hB
          · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_punc m l)
              ((oc.toF3S2.clean.capA m).disc.range_core_subset ⟨u, huEq⟩) hP
  · have hSlab_elim : x ∉ (sep.M_B1 m).disc.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
      rintro ⟨p, ⟨hp_half, hp_w1⟩, hpEq⟩
      by_cases hml : m = l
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
          (Disjoint.union_left (Qv.cap_foreign_body_clear m l hml jB).symm
            (Qv.cap_puncture_clear m l jB).symm) hx_car ⟨p, hpEq⟩
    rcases hMB with (hNeck | hSlab) | hCore
    · rcases hNeck with ⟨u, hu, huEq⟩
      by_cases hml : m = l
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
        have hBP : Disjoint (Qv.swarmClosedTorusCarrier l) (Qv.swarmClosedTorusCarrier m) :=
          Disjoint.union_left
            (Disjoint.union_right (Qv.Q.body_pw (Ne.symm hml))
              ((Qv.torusPuncture_foreign_clear m l hml).mono_right subset_union_left).symm)
            (Qv.torusPuncture_foreign_clear l m (Ne.symm hml))
        exact Set.disjoint_left.mp hBP hx_car hx_m
    · exact hSlab_elim hSlab
    · rcases hCore with ⟨u, huEq⟩
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (hExtra.hM1_inner_clear_narrow512_global m).2 ⟨u, hu_half, huEq⟩ hx_nar
      · exact hSlab_elim ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨le_of_not_gt hu_half, rfl⟩, huEq⟩

/-- **Pre-Wall Band Clearance Across ALL `r_u ∈ [1 - δ_pre, 1)`, ALL `φ : ℝ`, `|w₀| ≤ δ_pre`,
and `w₁ ∈ [-w_max, -w_min]`**:
Simultaneously clears `v6StepDKbB Qv`, `sub24Seal07AllDockObstacles sep` (ALL Stage-1 thickenings,
`.localFill`, `outerCollar`, `stage3WhitneyObstacle`, `extra05E_crescentUnion`, `M_A1`,
`swarmRound2ExactDualCore`), AND EVERY lifted parallel torus (both donor banks `D & E`)! -/
theorem sub24Seal08_capB_preWallBand_clear_all
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_rest : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ Z_rest) ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (l : Qv.Q.S.κ) {w_min w_max : ℝ}
    (hw0 : 0 < w_min) (hwle : w_min ≤ w_max) (hw20 : w_max ≤ 1 / 20) :
    ∃ (δ_pre : ℝ) (_ : 0 < δ_pre) (hδ14 : δ_pre ≤ 1 / 4),
      ∀ (r_u φ w₀ w₁ : ℝ) (hr_lo : 1 - δ_pre ≤ r_u) (hr_lt : r_u < 1)
        (hw₀ : |w₀| ≤ δ_pre) (hw₁_lo : -w_max ≤ w₁) (hw₁_hi : w₁ ≤ -w_min),
        let u_pt : ClosedD2 := ⟨r_u • rotAngle2D φ torusBaseE0, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hδ14]),
            norm_rotAngle2D, norm_torusBaseE0, mul_one]; exact hr_lt.le⟩
        let w_pt : ClosedD2 := ⟨WithLp.toLp 2 ![w₀, w₁], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![w₀, w₁] : Euc 2)‖ ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hw0_sq : w₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg w₀, hδ14]
          have hw1_sq : w₁ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
          nlinarith [norm_nonneg (WithLp.toLp 2 ![w₀, w₁] : Euc 2)]⟩
        let pt := (oc.toF3S2.clean.capB l).disc.framing (u_pt, w_pt)
        pt ∉ v6StepDKbB Qv ∧
        pt ∉ sub24Seal07AllDockObstacles sep ∧
        (∀ (m : Qv.Q.S.κ) (sgn : Bool) {a v : ℝ} (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
          pt ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap '' swarmFullThickTorus4D) := by
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
    SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  have hZM1_cl : IsClosed Z_M1 := s2b_isClosed_iUnion_MA1_exactDualCore sep
  let F : (ℝ × ℝ) × (ℝ × ℝ) → M := fun t =>
    (oc.toF3S2.clean.capB l).disc.extMap
      (euc2ProdToEuc4 (t.1.1 • rotAngle2D t.2.1 torusBaseE0, WithLp.toLp 2 ![t.1.2, t.2.2]))
  have hF_cont : Continuous F := by
    have hrot : Continuous (fun φ : ℝ => rotAngle2D φ torusBaseE0) :=
      contDiff_rotAngle2D.continuous.comp (continuous_id.prodMk continuous_const)
    have hu : Continuous (fun t : (ℝ × ℝ) × (ℝ × ℝ) => t.1.1 • rotAngle2D t.2.1 torusBaseE0) :=
      (continuous_fst.comp continuous_fst).smul (hrot.comp (continuous_fst.comp continuous_snd))
    have hw : Continuous (fun t : (ℝ × ℝ) × (ℝ × ℝ) => (WithLp.toLp 2 ![t.1.2, t.2.2] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd.comp continuous_snd)
    exact (oc.toF3S2.clean.capB l).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (hu.prodMk hw))
  let K_par : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-w_max) (-w_min)
  have hK_cpt : IsCompact K_par := isCompact_Icc.prod isCompact_Icc
  have hSub : ({((1 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ K_par ⊆ F ⁻¹' Z_M1ᶜ := by
    rintro ⟨⟨r_u, w₀⟩, ⟨φ, w₁⟩⟩ ⟨h10, _, hw₁⟩
    rcases Prod.ext_iff.mp (Set.mem_singleton_iff.mp h10) with ⟨rfl, rfl⟩
    let u_pt : ClosedD2 := ⟨rotAngle2D φ torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let w_pt : ClosedD2 := ⟨WithLp.toLp 2 ![0, w₁], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![0, w₁] : Euc 2)‖ ^ 2 = w₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, w₁] : Euc 2), hw₁.1, hw₁.2]⟩
    have hEq : F ((1, 0), (φ, w₁)) = (oc.toF3S2.clean.capB l).disc.framing (u_pt, w_pt) := by
      dsimp only [F]; rw [one_smul]; exact (oc.toF3S2.clean.capB l).disc.extMap_eq (u_pt, w_pt)
    change F ((1, 0), (φ, w₁)) ∉ Z_M1
    rw [hEq]
    exact sub24Seal08_meridianB_slice_clear_M1 hExtra l φ w₁ (by linarith [hw₁.1]) (by linarith [hw₁.2])
  obtain ⟨V₁, V₂, hV₁_open, _, h1V₁, hKV₂, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton hK_cpt (hZM1_cl.isOpen_compl.preimage hF_cont) hSub
  obtain ⟨ε_v, hεv0, hBall⟩ := Metric.isOpen_iff.mp hV₁_open (1, 0) (h1V₁ rfl)
  let δ_pre : ℝ := min (ε_v / 2) (1 / 4)
  refine ⟨δ_pre, lt_min (half_pos hεv0) (by norm_num), min_le_right _ _,
    fun r_u φ w₀ w₁ hr_lo hr_lt hw₀ hw₁_lo hw₁_hi => ?_⟩
  intro u_pt w_pt pt
  have hu_lt : ‖(u_pt : Euc 2)‖ < 1 := by
    change ‖r_u • rotAngle2D φ torusBaseE0‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by linarith [min_le_right (ε_v / 2) (1 / 4)]),
      norm_rotAngle2D, norm_torusBaseE0, mul_one]; exact hr_lt
  obtain ⟨hNotWall, hNotStat, hNotK, hNotCr, hNotPar⟩ :=
    sub24Seal08_capB_openCollar_clear_staticObs_wall_and_donors hClear l (u_pt, w_pt) hu_lt
  -- Reduce `φ` modulo `2π` into `[0, 2π]` so `rotAngle2D φ' = rotAngle2D φ`.
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k_z : ℤ := ⌊φ / (2 * Real.pi)⌋
  let φ' : ℝ := φ - (k_z : ℝ) * (2 * Real.pi)
  have hφ'_mem : φ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hfl := Int.floor_le (φ / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (φ / (2 * Real.pi))
    dsimp only [φ', k_z]
    constructor
    · have h1 := (le_div_iff₀ h2pi).mp hfl; linarith
    · have h2 := (div_lt_iff₀ h2pi).mp hlt; linarith
  have hrot_eq : rotAngle2D φ' torusBaseE0 = rotAngle2D φ torusBaseE0 := by
    have hφ_eq : φ = φ' + (k_z : ℝ) * (2 * Real.pi) := by dsimp only [φ']; ring
    rw [hφ_eq]
    ext i; fin_cases i <;>
      simp [rotAngle2D_torusBaseE0, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hpt_F : pt = F ((r_u, w₀), (φ', w₁)) := by
    dsimp only [pt, F]
    rw [← (oc.toF3S2.clean.capB l).disc.extMap_eq (u_pt, w_pt)]
    congr 1; unfold handleToEuc4; congr 1; apply Prod.ext
    · change r_u • rotAngle2D φ torusBaseE0 = r_u • rotAngle2D φ' torusBaseE0
      rw [hrot_eq]
    · rfl
  have hpair_V₁ : ((r_u, w₀) : ℝ × ℝ) ∈ V₁ := hBall (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    have hδ : δ_pre ≤ ε_v / 2 := min_le_left _ _
    have h1 : |r_u - 1| < ε_v := by rw [abs_lt]; constructor <;> linarith
    have h2 : |w₀| < ε_v := by linarith
    exact max_lt h1 h2)
  have hNotM1 : pt ∉ Z_M1 := by
    rw [hpt_F]
    exact hProd (show ((r_u, w₀), (φ', w₁)) ∈ V₁ ×ˢ V₂ from
      ⟨hpair_V₁, hKV₂ (show (φ', w₁) ∈ K_par from ⟨hφ'_mem, hw₁_lo, hw₁_hi⟩)⟩)
  refine ⟨hNotWall, ?_, hNotPar⟩
  rintro (((hS | hK) | hCr) | hM1)
  · exact hNotStat hS
  · exact hNotK hK
  · exact hNotCr hCr
  · exact hNotM1 hM1

end CapBCollarClearance

/-! ## Section 2: Explicit 4D Pre-Wall Underpass Chart & Global Slide Diffeomorphism -/

section PreWallUnderpassTube

/-- Explicit 4D pre-wall underpass coordinate map in `StandardHandle` Euclidean coordinates:
`z = ![t, w₀, n₀, n₁] ↦ ((r_lane + ε_r * n₁) • e^{i((1-t)φ₀ + t θ₀ + ε_φ * n₀)}, ![w₀, (1-t)(-8α_old) + t(-8α_dock)])`. -/
def sub24Seal08UnderpassCoord (r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ : ℝ) (z : Euc4) : Euc4 :=
  let u_vec : Euc 2 :=
    (r_lane + ε_r * z 3) • rotAngle2D ((1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2) torusBaseE0
  let w_vec : Euc 2 :=
    WithLp.toLp 2 ![z 1, (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock))]
  euc2ProdToEuc4 (u_vec, w_vec)

lemma sub24Seal08UnderpassCoord_contDiff (r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ : ℝ) :
    ContDiff ℝ ∞ (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ) := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hr : ContDiff ℝ ∞ (fun z : Euc4 => r_lane + ε_r * z 3) :=
    contDiff_const.add (contDiff_const.mul (hp 3))
  have hang : ContDiff ℝ ∞ (fun z : Euc4 => (1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2) :=
    (((contDiff_const.sub (hp 0)).mul contDiff_const).add ((hp 0).mul contDiff_const)).add
      (contDiff_const.mul (hp 2))
  have hrot : ContDiff ℝ ∞ (fun z : Euc4 =>
      rotAngle2D ((1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2) torusBaseE0) := by
    have hEq : (fun z : Euc4 => rotAngle2D ((1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2) torusBaseE0) =
        fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos ((1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2),
            Real.sin ((1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp hang
    · exact Real.contDiff_sin.comp hang
  have hw : ContDiff ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![z 1, (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock))] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hp 1
    · exact ((contDiff_const.sub (hp 0)).mul contDiff_const).add ((hp 0).mul contDiff_const)
  exact euc2ProdToEuc4CLM.contDiff.comp ((hr.smul hrot).prodMk hw)

/-- Global `Set.InjOn` and `Bijective fderiv` of `sub24Seal08UnderpassCoord` on any open box
where `r_lane + ε_r * z 3 > 0` and `|ε_φ * z 2| < π/2` (provided `α_dock < α_old`, `ε_r ≠ 0`, `ε_φ ≠ 0`). -/
theorem sub24Seal08UnderpassCoord_injOn_and_bij
    {r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ : ℝ}
    (hα : α_dock < α_old) (hεr : ε_r ≠ 0) (hεφ : ε_φ ≠ 0) :
    let U := {z : Euc4 | 0 < r_lane + ε_r * z 3 ∧ |ε_φ * z 2| < Real.pi / 2}
    Set.InjOn (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ) U ∧
    ∀ z ∈ U, Function.Bijective (fderiv ℝ (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ) z) := by
  intro U
  have hslope : 8 * (α_old - α_dock) ≠ 0 := by linarith
  constructor
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hf := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have hs := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [sub24Seal08UnderpassCoord, euc4ToEuc2Prod_euc2ProdToEuc4] at hf hs
    have h1 : z₁ 1 = z₂ 1 := by simpa using congrArg (fun v : Euc 2 => v 0) hs
    have h0_lin : (1 - z₁ 0) * (-(8 * α_old)) + z₁ 0 * (-(8 * α_dock)) =
        (1 - z₂ 0) * (-(8 * α_old)) + z₂ 0 * (-(8 * α_dock)) := by
      simpa using congrArg (fun v : Euc 2 => v 1) hs
    have h0 : z₁ 0 = z₂ 0 := by
      have hm : (8 * (α_old - α_dock)) * (z₁ 0 - z₂ 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hslope)
    have hnorm := congrArg norm hf
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hz₁.1.le, Real.norm_of_nonneg hz₂.1.le,
      norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hnorm
    have h3 : z₁ 3 = z₂ 3 := mul_left_cancel₀ hεr (by linarith)
    rw [h3] at hf
    have hrot_eq : rotAngle2D ((1 - z₁ 0) * φ₀ + z₁ 0 * θ₀ + ε_φ * z₁ 2) torusBaseE0 =
        rotAngle2D ((1 - z₂ 0) * φ₀ + z₂ 0 * θ₀ + ε_φ * z₂ 2) torusBaseE0 :=
      smul_right_injective (Euc 2) hz₂.1.ne' hf
    rw [h0] at hrot_eq
    have hrot_sub : rotAngle2D (ε_φ * z₁ 2 - ε_φ * z₂ 2) torusBaseE0 = torusBaseE0 := by
      set a := (1 - z₂ 0) * φ₀ + z₂ 0 * θ₀
      have h1' : rotAngle2D (a + ε_φ * z₁ 2) torusBaseE0 = rotAngle2D (a + ε_φ * z₂ 2) torusBaseE0 := hrot_eq
      have h2' := congrArg (rotAngle2D (-(a + ε_φ * z₂ 2))) h1'
      rw [← rotAngle2D_add, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero] at h2'
      convert h2' using 2; ring
    have hcos1 : Real.cos (ε_φ * z₁ 2 - ε_φ * z₂ 2) = 1 := by
      rw [rotAngle2D_torusBaseE0] at hrot_sub
      simpa [torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hrot_sub
    have hdiff_lt : |ε_φ * z₁ 2 - ε_φ * z₂ 2| < Real.pi := by
      calc |ε_φ * z₁ 2 - ε_φ * z₂ 2| ≤ |ε_φ * z₁ 2| + |ε_φ * z₂ 2| := abs_sub _ _
        _ < Real.pi := by linarith [hz₁.2, hz₂.2]
    have hzero : ε_φ * z₁ 2 - ε_φ * z₂ 2 = 0 := by
      by_contra hne
      have hpos : 0 < |ε_φ * z₁ 2 - ε_φ * z₂ 2| := abs_pos.mpr hne
      have hlt1 : Real.cos |ε_φ * z₁ 2 - ε_φ * z₂ 2| < 1 := by
        have hstrict := Real.strictAntiOn_cos
          (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
          (show |ε_φ * z₁ 2 - ε_φ * z₂ 2| ∈ Set.Icc 0 Real.pi by exact ⟨hpos.le, hdiff_lt.le⟩) hpos
        simpa [Real.cos_zero] using hstrict
      rw [Real.cos_abs] at hlt1; linarith
    have h2 : z₁ 2 = z₂ 2 := mul_left_cancel₀ hεφ (sub_eq_zero.mp hzero)
    ext i; fin_cases i; exact h0; exact h1; exact h2; exact h3
  · intro z hz
    have hcd := sub24Seal08UnderpassCoord_contDiff r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ
    have hdiff : DifferentiableAt ℝ (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ) z :=
      hcd.differentiable (by simp) z
    have hinj : Function.Injective
        (fderiv ℝ (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ) z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hrow (i : Fin 4) :
          fderiv ℝ (fun w : Euc4 => (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ w) i) z v = 0 := by
        have hcomp := fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hdiff
        have h1 : fderiv ℝ (fun w : Euc4 => (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ w) i) z =
            (EuclideanSpace.proj (𝕜 := ℝ) i).comp
              (fderiv ℝ (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ) z) := by
          rw [ContinuousLinearMap.fderiv] at hcomp; exact hcomp
        rw [h1, ContinuousLinearMap.comp_apply, hv, map_zero]
      have hproj (k : Fin 4) (u : Euc4) : (EuclideanSpace.proj (𝕜 := ℝ) k) u = u k := rfl
      have hp (i : Fin 4) : HasFDerivAt (fun w : Euc4 => w i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      -- Row 3: `w ↦ (1 - w 0) * (-8 α_old) + w 0 * (-8 α_dock)` forces `v 0 = 0`
      have hEq3 : (fun w : Euc4 => (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ w) 3) =
          fun w => (1 - w 0) * (-(8 * α_old)) + w 0 * (-(8 * α_dock)) := by
        funext w; rfl
      have hf3 : HasFDerivAt (fun w : Euc4 => (1 - w 0) * (-(8 * α_old)) + w 0 * (-(8 * α_dock)))
          ((-(8 * α_old)) • (0 - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            (-(8 * α_dock)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z :=
        (((hasFDerivAt_const (1 : ℝ) z).fun_sub (hp 0)).mul_const _).fun_add ((hp 0).mul_const _)
      have hv0 : v 0 = 0 := by
        have h3 := hrow 3
        rw [hEq3, hf3.fderiv] at h3
        simp only [add_apply, sub_apply, zero_apply, smul_apply, hproj, smul_eq_mul] at h3
        have hm : (8 * (α_old - α_dock)) * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left hslope
      -- Row 2: `w ↦ w 1` forces `v 1 = 0`
      have hEq2 : (fun w : Euc4 => (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ w) 2) =
          fun w => w 1 := by funext w; rfl
      have hv1 : v 1 = 0 := by
        have h2 := hrow 2; rw [hEq2, (hp 1).fderiv] at h2; exact h2
      -- Rows 0 & 1: polar coordinates `(r_lane + ε_r * w 3) * (cos β, sin β)` force `v 3 = 0, v 2 = 0`
      set R : ℝ := r_lane + ε_r * z 3 with hR_def
      set β : ℝ := (1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2 with hβ_def
      have hR_fd : HasFDerivAt (fun w : Euc4 => r_lane + ε_r * w 3)
          (0 + ε_r • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z :=
        (hasFDerivAt_const r_lane z).fun_add ((hp 3).const_mul ε_r)
      have hβ_fd : HasFDerivAt (fun w : Euc4 => (1 - w 0) * φ₀ + w 0 * θ₀ + ε_φ * w 2)
          ((φ₀ • (0 - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            θ₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            ε_φ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z :=
        ((((hasFDerivAt_const (1 : ℝ) z).fun_sub (hp 0)).mul_const φ₀).fun_add ((hp 0).mul_const θ₀)).fun_add
          ((hp 2).const_mul ε_φ)
      have hcos_fd := (Real.hasDerivAt_cos β).comp_hasFDerivAt z hβ_fd
      change HasFDerivAt
        (fun w : Euc4 => Real.cos ((1 - w 0) * φ₀ + w 0 * θ₀ + ε_φ * w 2)) _ z at hcos_fd
      have hsin_fd := (Real.hasDerivAt_sin β).comp_hasFDerivAt z hβ_fd
      change HasFDerivAt
        (fun w : Euc4 => Real.sin ((1 - w 0) * φ₀ + w 0 * θ₀ + ε_φ * w 2)) _ z at hsin_fd
      have hf0 := hR_fd.fun_mul hcos_fd
      have hf1 := hR_fd.fun_mul hsin_fd
      have hEq0 : (fun w : Euc4 => (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ w) 0) =
          fun w => (r_lane + ε_r * w 3) * Real.cos ((1 - w 0) * φ₀ + w 0 * θ₀ + ε_φ * w 2) := by
        funext w; simp [sub24Seal08UnderpassCoord, euc2ProdToEuc4, rotAngle2D_torusBaseE0]
      have hEq1 : (fun w : Euc4 => (sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ w) 1) =
          fun w => (r_lane + ε_r * w 3) * Real.sin ((1 - w 0) * φ₀ + w 0 * θ₀ + ε_φ * w 2) := by
        funext w; simp [sub24Seal08UnderpassCoord, euc2ProdToEuc4, rotAngle2D_torusBaseE0]
      have h0 := hrow 0; rw [hEq0, hf0.fderiv] at h0
      have h1 := hrow 1; rw [hEq1, hf1.fderiv] at h1
      simp [hproj, hv0, ← hR_def, ← hβ_def] at h0 h1
      have hcs : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
      have hR_eq : ε_r * v 3 = 0 := by
        have hlin : (Real.cos β ^ 2 + Real.sin β ^ 2) * (ε_r * v 3) = 0 := by
          linear_combination Real.cos β * h0 + Real.sin β * h1
        rw [hcs, one_mul] at hlin; exact hlin
      have hβ_eq : R * (ε_φ * v 2) = 0 := by
        have hlin : (Real.cos β ^ 2 + Real.sin β ^ 2) * (R * (ε_φ * v 2)) = 0 := by
          linear_combination -Real.sin β * h0 + Real.cos β * h1
        rw [hcs, one_mul] at hlin; exact hlin
      have hv3 : v 3 = 0 := (mul_eq_zero.mp hR_eq).resolve_left hεr
      have hv2 : v 2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hβ_eq).resolve_left hz.1.ne')).resolve_left hεφ
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

section BPartnerUnderpassDiffeo

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Full Smooth Embedded 4D Pre-Wall Collar Underpass Tube & Compactly-Supported Global Slide
Diffeomorphism (`sub24Seal08_bPartner_underpass_tube_and_slide_diffeo`)**:
Given ANY B-partner branch `y = ⟨k, ⟨.inr j, hp⟩⟩` (`l = parTorusLabel`, `α_old = parTorusAlpha`),
ANY collar point `u_stop : ClosedD2` with `G.r_col y ≤ ‖u_stop.1‖`, `1 - δ_pre < ‖u_stop.1‖ < 1`,
and ANY target empty-band dock `(α_dock, θ₀, e_dock)` (`0 < α_dock < α_old`) inside the radial lane
`(r_lane - ε_r, r_lane + ε_r) ⊂ (1 - δ_pre, 1)` (`r_lane = ‖u_stop.1‖`):
1. Delivers an open, `C^∞`, `Bijective fderiv`, globally `Set.InjOn` 4D tubular chart `Φ_underpass`
   inside `(oc.toF3S2.clean.capB l).disc.extMap` whose ENTIRE image lies inside the radial lane
   `‖u_cap‖ ∈ (r_lane - ε_r, r_lane + ε_r)` (hence pairwise disjoint across distinct radial lanes!),
   and **100% avoids `v6StepDKbB Qv`, `sub24Seal07AllDockObstacles sep`, AND EVERY lifted parallel
   torus (both donor banks `D & E`)!**
2. Delivers a **compactly-supported global `SmoothDiffeo4D M` `Φ_slide`** (via compiled
   `SwV3BGlue_04A.swV3BGlue04_guidedTube_slide_diffeo`) supported strictly inside `Φ_underpass '' boxOpen`,
   rigidly transporting `(G.C y).disc.core u_stop = Φ_underpass ![0, 0, 0, 0]` directly to the
   front door `swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * α_dock))) θ₀ e_dock ![r_lane, 0, 0, 0]
   = Φ_underpass ![1, 0, 0, 0]` of the `Sub24Seal_07` empty-band real-wall dock! -/
theorem sub24Seal08_bPartner_underpass_tube_and_slide_diffeo
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_rest : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ Z_rest) ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (hp : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (u_stop : ClosedD2) (φ₀ : ℝ)
    {α_dock θ₀ e_dock r_lo r_hi : ℝ}
    (hα_dock0 : 0 < α_dock)
    (hα_lt : α_dock < S1.parTorusAlpha k (j.cast (sep.hG_eq k)) hp)
    (hcol_le : G.r_col ⟨k, ⟨.inr j, hp⟩⟩ ≤ ‖u_stop.1‖)
    (hxu_eq : swarmPuncDiskDiffeo2D.toEquiv u_stop.1 = ‖u_stop.1‖ • rotAngle2D φ₀ torusBaseE0)
    (hr_lo_gt : (1 / 2 : ℝ) < r_lo) (hr_in_lo : r_lo < ‖u_stop.1‖)
    (hr_in_hi : ‖u_stop.1‖ < r_hi) (hr_hi_lt : r_hi < 1) :
    let y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨.inr j, hp⟩⟩
    let l : Qv.Q.S.κ := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let r_lane : ℝ := ‖u_stop.1‖
    ∃ (δ_pre : ℝ), 0 < δ_pre ∧ δ_pre ≤ 1 / 4 ∧
      (1 - δ_pre ≤ r_lo →
        ∃ (U_tube boxOpen : Set Euc4) (Φ_underpass : Euc4 → M) (Φ_slide : SmoothDiffeo4D M),
          IsOpen U_tube ∧ IsOpen boxOpen ∧ boxOpen ⊆ U_tube ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_underpass U_tube ∧
          (∀ z ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_underpass z) ∘ Φ_underpass) z)) ∧
          Set.InjOn Φ_underpass U_tube ∧
          Φ_underpass (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C y).disc.core u_stop ∧
          Φ_underpass (WithLp.toLp 2 ![1, 0, 0, 0]) =
            swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * α_dock))) θ₀ e_dock
              (WithLp.toLp 2 ![r_lane, 0, 0, 0]) ∧
          (∀ z ∈ U_tube,
            ∃ p_cap : StandardHandle,
              r_lo < ‖(p_cap.1 : Euc 2)‖ ∧ ‖(p_cap.1 : Euc 2)‖ < r_hi ∧
              Φ_underpass z = (oc.toF3S2.clean.capB l).disc.framing p_cap ∧
              Φ_underpass z ∉ v6StepDKbB Qv ∧
              Φ_underpass z ∉ sub24Seal07AllDockObstacles sep ∧
              (∀ (m : Qv.Q.S.κ) (sgn : Bool) {a v : ℝ} (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
                Φ_underpass z ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap ''
                  swarmFullThickTorus4D)) ∧
          (∀ x : M, x ∉ Φ_underpass '' boxOpen → Φ_slide x = x) ∧
          MapsTo Φ_slide (Φ_underpass '' boxOpen) (Φ_underpass '' boxOpen) ∧
          Φ_slide ((G.C y).disc.core u_stop) =
            swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * α_dock))) θ₀ e_dock
              (WithLp.toLp 2 ![r_lane, 0, 0, 0])) := by
  intro y l r_lane
  let j' := j.cast (sep.hG_eq k)
  let α_old : ℝ := S1.parTorusAlpha k j' hp
  have hα_old_le200 : α_old ≤ 1 / 200 := (hClear.1.1.1 ⟨k, ⟨j', hp⟩⟩).2.1
  have hw_min_pos : 0 < 4 * α_dock := by positivity
  have hw_le : 4 * α_dock ≤ 8 * α_old + (α_old - α_dock) := by linarith
  have hw_20 : 8 * α_old + (α_old - α_dock) ≤ 1 / 20 := by linarith
  obtain ⟨δ_pre, hδ0, hδ14, hPre⟩ :=
    sub24Seal08_capB_preWallBand_clear_all hClear hExtra l hw_min_pos hw_le hw_20
  refine ⟨δ_pre, hδ0, hδ14, fun hr_pre => ?_⟩
  let ε_r : ℝ := min (r_lane - r_lo) (r_hi - r_lane) / 2
  have hεr0 : 0 < ε_r := half_pos (lt_min (by linarith) (by linarith))
  let ε_φ : ℝ := 1 / 4
  have hεφ0 : 0 < ε_φ := by norm_num
  let r_t : ℝ := min (1 / 16) (α_dock / (8 * (α_old - α_dock)))
  have hrt0 : 0 < r_t := lt_min (by norm_num) (div_pos hα_dock0 (by linarith))
  let δ_t : ℝ := r_t / 2
  have hδt0 : 0 < δ_t := half_pos hrt0
  let r_s : ℝ := δ_pre / 2
  have hrs0 : 0 < r_s := half_pos hδ0
  let r_out : ℝ := 1 / 2
  let r_in : ℝ := 1 / 4
  let U_tube : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (-(2 * r_t)) (1 + 2 * r_t) ∧
      |z 1| < δ_pre ∧ |z 2| < 1 ∧ |z 3| < 1}
  have hU_open : IsOpen U_tube :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  let coord : Euc4 → Euc4 := sub24Seal08UnderpassCoord r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ
  let Φ_underpass : Euc4 → M := (oc.toF3S2.clean.capB l).disc.extMap ∘ coord
  have hU_dom : ∀ z ∈ U_tube,
      0 < r_lane + ε_r * z 3 ∧ |ε_φ * z 2| < Real.pi / 2 ∧
      r_lo < r_lane + ε_r * z 3 ∧ r_lane + ε_r * z 3 < r_hi ∧
      -(8 * α_old + (α_old - α_dock)) ≤ (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock)) ∧
      (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock)) ≤ -(4 * α_dock) := by
    intro z hz
    have hz3 : |ε_r * z 3| < ε_r := by
      rw [abs_mul, abs_of_pos hεr0]; nlinarith [hz.2.2.2]
    have hlo : r_lo < r_lane + ε_r * z 3 := by
      have h1 : ε_r ≤ (r_lane - r_lo) / 2 := by
        dsimp only [ε_r]; linarith [min_le_left (r_lane - r_lo) (r_hi - r_lane)]
      linarith [(abs_lt.mp hz3).1]
    have hhi : r_lane + ε_r * z 3 < r_hi := by
      have h1 : ε_r ≤ (r_hi - r_lane) / 2 := by
        dsimp only [ε_r]; linarith [min_le_right (r_lane - r_lo) (r_hi - r_lane)]
      linarith [(abs_lt.mp hz3).2]
    have hφ_lt : |ε_φ * z 2| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hεφ0]; linarith [hz.2.2.1, Real.pi_gt_three]
    have hrt_le : r_t ≤ α_dock / (8 * (α_old - α_dock)) := min_le_right _ _
    have hrt_16 : r_t ≤ 1 / 16 := min_le_left _ _
    have hmul_le : 2 * r_t * (8 * (α_old - α_dock)) ≤ 2 * α_dock := by
      have h1 := (le_div_iff₀ (show 0 < 8 * (α_old - α_dock) by linarith)).mp hrt_le
      linarith
    have hw_lo : -(8 * α_old + (α_old - α_dock)) ≤ (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock)) := by
      have h1 : -((2 * r_t) * (8 * (α_old - α_dock))) ≤ z 0 * (8 * (α_old - α_dock)) := by
        nlinarith [hz.1.1]
      have h2 : (2 * r_t) * (8 * (α_old - α_dock)) ≤ α_old - α_dock := by nlinarith
      linarith
    have hw_hi : (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock)) ≤ -(4 * α_dock) := by
      have h1 : z 0 * (8 * (α_old - α_dock)) ≤ (1 + 2 * r_t) * (8 * (α_old - α_dock)) := by
        nlinarith [hz.1.2]
      linarith
    exact ⟨by linarith, hφ_lt, hlo, hhi, hw_lo, hw_hi⟩
  have hHandle (z : Euc4) (hz : z ∈ U_tube) :
      ∃ p_cap : StandardHandle,
        coord z = handleToEuc4 p_cap ∧
        r_lo < ‖(p_cap.1 : Euc 2)‖ ∧ ‖(p_cap.1 : Euc 2)‖ < r_hi ∧
        Φ_underpass z = (oc.toF3S2.clean.capB l).disc.framing p_cap ∧
        Φ_underpass z ∉ v6StepDKbB Qv ∧
        Φ_underpass z ∉ sub24Seal07AllDockObstacles sep ∧
        (∀ (m : Qv.Q.S.κ) (sgn : Bool) {a v : ℝ} (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
          Φ_underpass z ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap ''
            swarmFullThickTorus4D) := by
    obtain ⟨hr0, _, hlo, hhi, hwlo, hwhi⟩ := hU_dom z hz
    set rz := r_lane + ε_r * z 3
    set φz := (1 - z 0) * φ₀ + z 0 * θ₀ + ε_φ * z 2
    set w1z := (1 - z 0) * (-(8 * α_old)) + z 0 * (-(8 * α_dock))
    let u_pt : ClosedD2 := ⟨rz • rotAngle2D φz torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith⟩
    let w_pt : ClosedD2 := ⟨WithLp.toLp 2 ![z 1, w1z], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![z 1, w1z] : Euc 2)‖ ^ 2 = z 1 ^ 2 + w1z ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hz1_sq : z 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 1, w1z] : Euc 2)]⟩
    have hcoord_eq : coord z = handleToEuc4 (u_pt, w_pt) := rfl
    have hnorm_u : ‖(u_pt : Euc 2)‖ = rz := by
      change ‖rz • rotAngle2D φz torusBaseE0‖ = rz
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hΦ_eq : Φ_underpass z = (oc.toF3S2.clean.capB l).disc.framing (u_pt, w_pt) := by
      change (oc.toF3S2.clean.capB l).disc.extMap (coord z) = _
      rw [hcoord_eq, (oc.toF3S2.clean.capB l).disc.extMap_eq]
    obtain ⟨hW, hObs, hPar⟩ := hPre rz φz (z 1) w1z (by linarith) (by linarith) hz.2.1.le hwlo hwhi
    refine ⟨(u_pt, w_pt), hcoord_eq, by rw [hnorm_u]; exact hlo, by rw [hnorm_u]; exact hhi,
      hΦ_eq, ?_, ?_, ?_⟩
    · rwa [hΦ_eq]
    · rwa [hΦ_eq]
    · intro m sgn a v ha hv0 hv; rw [hΦ_eq]; exact hPar m sgn ha hv0 hv
  obtain ⟨hCoord_inj, hCoord_bij⟩ :=
    sub24Seal08UnderpassCoord_injOn_and_bij (r_lane := r_lane) (φ₀ := φ₀) (θ₀ := θ₀)
      hα_lt hεr0.ne' hεφ0.ne'
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_underpass U_tube :=
    ((oc.toF3S2.clean.capB l).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
      (sub24Seal08UnderpassCoord_contDiff r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ).contMDiff.contMDiffOn
      (fun _ _ => Set.mem_univ _)
  have hΦ_bij : ∀ z ∈ U_tube,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_underpass z) ∘ Φ_underpass) z) := by
    intro z hz
    obtain ⟨p_cap, hpc_eq, _, _, _, _, _, _⟩ := hHandle z hz
    obtain ⟨hr0, hφ_lt, _, _, _, _⟩ := hU_dom z hz
    let c := chartAt Euc4 (Φ_underpass z)
    have hD1 : DifferentiableAt ℝ (c ∘ (oc.toF3S2.clean.capB l).disc.extMap) (coord z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (coord z)
          ((oc.toF3S2.clean.capB l).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ coord z :=
      (sub24Seal08UnderpassCoord_contDiff r_lane φ₀ θ₀ α_old α_dock ε_r ε_φ).differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((c ∘ (oc.toF3S2.clean.capB l).disc.extMap) ∘ coord) z)
    rw [fderiv_comp z hD1 hD2]
    have hbij1 : Function.Bijective (fderiv ℝ (c ∘ (oc.toF3S2.clean.capB l).disc.extMap) (coord z)) := by
      have h1 := (oc.toF3S2.clean.capB l).bij_fderiv p_cap
      simpa only [c, Φ_underpass, Function.comp_apply, hpc_eq] using h1
    exact hbij1.comp (hCoord_bij z ⟨hr0, hφ_lt⟩)
  have hΦ_inj : Set.InjOn Φ_underpass U_tube := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨p₁, hp₁_eq, hp₁_lo, _, hΦ₁, _, _, _⟩ := hHandle z₁ hz₁
    obtain ⟨p₂, hp₂_eq, hp₂_lo, _, hΦ₂, _, _, _⟩ := hHandle z₂ hz₂
    rw [hΦ₁, hΦ₂, oc.toF3S2.clean.capB_outer_eq l p₁ (by linarith),
      oc.toF3S2.clean.capB_outer_eq l p₂ (by linarith)] at hEq
    have hm₁ : swarmModelMeridianB.framing p₁ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩))
    have hm₂ : swarmModelMeridianB.framing p₂ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))
    have hmod := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      hm₁ hm₂ hEq
    have hw0 : |(p₁.2 : Euc 2) 0| ≤ 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₁.2 : Euc 2) 0).trans
        (mem_closedBall_zero_iff.mp p₁.2.2)).trans (by norm_num)
    have hw1 : |(p₁.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₁.2 : Euc 2) 1).trans
        (mem_closedBall_zero_iff.mp p₁.2.2)
    have hpair := (swCaseAAlt_swarmMeridianBExt_eq_handle_iff p₁.1.1 p₁.2.1 hw0 hw1 p₂).mp hmod
    have hc_eq : coord z₁ = coord z₂ := by
      rw [hp₁_eq, hp₂_eq]; unfold handleToEuc4; rw [hpair.1, hpair.2]
    obtain ⟨hr₁, hφ₁, _, _, _, _⟩ := hU_dom z₁ hz₁
    obtain ⟨hr₂, hφ₂, _, _, _, _⟩ := hU_dom z₂ hz₂
    exact hCoord_inj ⟨hr₁, hφ₁⟩ ⟨hr₂, hφ₂⟩ hc_eq
  -- Endpoint 0: `(G.C y).disc.core u_stop`
  have hEnd0 : Φ_underpass (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C y).disc.core u_stop := by
    let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hhalf : (1 / 2 : ℝ) ≤ ‖u_stop.1‖ := (G.hr_col y).1.trans hcol_le
    have hb := S1.parTorus_bounds k j' hp
    obtain ⟨u', w', hu', hw', _, _, hsub⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l)
      (S1.parTorusSgn k j' hp) (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 (u_stop, v0)
    have hGC : (G.C y).disc.core u_stop = (oc.toF3S2.clean.capB l).disc.framing (u', w') :=
      (G.collar y (u_stop, v0) hcol_le).trans ((sep.hCpar_collar k j hp (u_stop, v0) hhalf).2.trans hsub)
    rw [hGC, ← (oc.toF3S2.clean.capB l).disc.extMap_eq (u', w')]
    dsimp only [Φ_underpass, Function.comp_apply]
    congr 1
    dsimp only [coord, sub24Seal08UnderpassCoord, handleToEuc4]
    congr 1; apply Prod.ext
    · rw [hu', hxu_eq]; simp [r_lane]
    · rw [hw']
      ext i; fin_cases i <;> simp [v0, α_old]
  -- Endpoint 1: `swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * α_dock))) θ₀ e_dock ![r_lane, 0, 0, 0]`
  have hEnd1 : Φ_underpass (WithLp.toLp 2 ![1, 0, 0, 0]) =
      swCaseAAltRealWallChart Qv l (Real.arcsin (-(8 * α_dock))) θ₀ e_dock
        (WithLp.toLp 2 ![r_lane, 0, 0, 0]) := by
    have hz1_mem : (WithLp.toLp 2 ![1, 0, 0, 0] : Euc4) ∈ U_tube := by
      refine ⟨⟨?_, ?_⟩, by simp [hδ0], by simp, by simp⟩
      · change -(2 * r_t) < 1; linarith
      · change (1 : ℝ) < 1 + 2 * r_t; linarith
    obtain ⟨p₁, hp₁_eq, hp₁_lo, _, hΦ₁, _, _, _⟩ := hHandle _ hz1_mem
    rw [hΦ₁, oc.toF3S2.clean.capB_outer_eq l p₁ (by linarith)]
    unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
    congr 1
    change swarmMeridianBExt (handleToEuc4 p₁) = _
    rw [← hp₁_eq]
    have hsin : Real.sin (Real.arcsin (8 * α_dock)) = 8 * α_dock :=
      Real.sin_arcsin (by linarith) (by linarith)
    dsimp only [coord, sub24Seal08UnderpassCoord]
    apply congrArg swarmMeridianBExt
    apply congrArg euc2ProdToEuc4
    apply Prod.ext
    · simp
    · ext i; fin_cases i
      · simp
      · simp [hsin]
  -- Build compactly-supported global `SmoothDiffeo4D M` via `SwV3BGlue_04A.swV3BGlue04_guidedTube_slide_diffeo`!
  let boxOpen : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_t - δ_t) (1 + r_t + δ_t) ∧
      z 1 ∈ Set.Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
  have hB_open : IsOpen boxOpen :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_t - δ_t) (1 + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U_tube := by
    intro z ⟨h0, h1, h23⟩
    have hn (i : Fin 2) : |((euc4ToEuc2Prod z).2) i| ≤ 1 / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 i).trans h23
    have hz2 : |z 2| < 1 := (hn 0).trans_lt (by norm_num)
    have hz3 : |z 3| < 1 := (hn 1).trans_lt (by norm_num)
    have hδt_eq : δ_t = r_t / 2 := rfl
    have hrs_eq : r_s = δ_pre / 2 := rfl
    exact ⟨⟨by linarith [h0.1, hδt_eq, hrt0], by linarith [h0.2, hδt_eq, hrt0]⟩,
      abs_lt.mpr ⟨by linarith [h1.1, hrs_eq, hδ0], by linarith [h1.2, hrs_eq, hδ0]⟩, hz2, hz3⟩
  have hB_sub : boxOpen ⊆ U_tube := fun z hz =>
    hK_sub ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, hz.2.2.le⟩
  obtain ⟨Φ_slide, hSlide_fix, hSlide_maps, hSlide_rig⟩ :=
    swV3BGlue04_guidedTube_slide_diffeo hU_open hΦ_cd hΦ_bij hΦ_inj
      (s₀ := 0) (s₁ := 1) (r_t := r_t) (δ_t := δ_t) (r_s := r_s) (r_in := r_in) (r_out := r_out)
      zero_lt_one hrt0 hδt0 hrs0 (by norm_num) (by norm_num) hK_sub
  refine ⟨U_tube, boxOpen, Φ_underpass, Φ_slide, hU_open, hB_open, hB_sub, hΦ_cd, hΦ_bij, hΦ_inj,
    hEnd0, hEnd1, fun z hz => ?_, hSlide_fix, hSlide_maps, ?_⟩
  · obtain ⟨p_cap, _, hlo, hhi, hΦ, hW, hObs, hPar⟩ := hHandle z hz
    exact ⟨p_cap, hlo, hhi, hΦ, hW, hObs, hPar⟩
  · have h0 := hSlide_rig 0 0 0 (by simp [hrt0.le]) (by simp; linarith [hrs0]) (by simp [r_in])
    simpa only [add_zero, PiLp.zero_apply, hEnd0, hEnd1] using h0

end BPartnerUnderpassDiffeo

end PreWallUnderpassTube

#print axioms sub24Seal08_capB_openCollar_clear_staticObs_wall_and_donors
#print axioms sub24Seal08_capB_preWallBand_clear_all
#print axioms sub24Seal08UnderpassCoord_contDiff
#print axioms sub24Seal08UnderpassCoord_injOn_and_bij
#print axioms sub24Seal08_bPartner_underpass_tube_and_slide_diffeo

end Poincare4DModern.Core
