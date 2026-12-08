import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointStage1Collision4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_10_EmbeddedCaseClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_03_CloseV15Slot3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D
import Poincare4DModern.Core.GPTLead29MixedHitPuncture4D
import Poincare4DModern.Core.GPTLead32PositiveObstacle4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Lead — Module 04: Exact Upstream `CdxUltra25_PositiveJointUpstream4D` L25 Audit (`S1 → .parallelTorus → sep → Sel.P → D`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_04_UpstreamPositiveGenusAudit4D`)

Directly shares compiled `CdxUltra25_PositiveJointUpstream4D.cdxUltra25_positiveJoint_actual_nonempty_stage1`
(L25, zero re-construction of `Qv` from scratch!), `GPTLead32PositiveObstacle4D`, `GPTLead29MixedHitPuncture4D`,
`CdxUltra25B_70_ActualDistinctHitPushDown4D`, `Sub24_05D2_StepFParam4D`, and `ChildALead_03_CloseV15Slot3_4D`
to resolve **Msg 32 §3 (`GPT32-JOINT`)** with exact machine-checked field-level precision:

1. **Section 1 — Exact `.parallelTorus` Criterion & Stage-2 Index Collapse**:
   - `childALead_04_puncturePlan_tubed_iff_whitney_collision`: in `SwarmV5.SwarmS1PuncturePlan Qv`
     (used by `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`), a tubed `.parallelTorus` puncture
     exists **if and only if** `Qv` has an actual Whitney-disc collision `(k, u) ≠ (l, v)` with
     `(Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v`.
   - `childALead_04_noParTor_forces_empty_stage2`: whenever `∀ k j, ¬ S1.isParTorus k j`,
     `SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq` is `IsEmpty`, forcing `IsEmpty (S2BPuncIdx Sel)`
     and `∀ x, Sel.P x = ∅` even when `0 < (S1.T k).stage.toThickened.genus`.
2. **Section 2 — Full `Extra05Round1SeparatedCapsV2` Modulo the SOLE Field `hCpar_disj_M1`**:
   - `childALead_04_sep_of_stage0_Cpar_disj_M0`: on ANY `S1` with `Sub24Stage0CleanFamily` `C0`,
     **24 of 25 fields** of full `Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1`
     (including `V0ValidCapBV2.hCoreDisjPar` on unmoved `M_B1 := outCaps.toF3S2.clean.capB`!) already
     hold unconditionally; the **exact sole missing field** is `Extra05Round1SeparatedCapsV2Gen.hCpar_disj_M1`
     (`Disjoint (Set.range (C0.C_par c).disc.core) (Set.range (capA m).disc.core ∪ exactDualCore (capB m))`).
   - `childALead_04_sep_uncond_of_noParTor`: when `∀ k j, ¬ S1.isParTorus k j`, `hCpar_disj_M1` is
     vacuously satisfied and `S1` re-indexes directly to `ε_min` from `sub24_slabClear_nativeFill_r1SlabQuarter`,
     producing **unconditional full `Extra05Round1SeparatedCapsV2`** (plus `(G, Sel, D, SpecV3, ChildA)`
     and frozen `V0Round1WitnessV3`) on THAT EXACT `S1`!
3. **Section 3 — Exact Dichotomy on `CdxUltra25_PositiveJointUpstream4D.lean` L25**:
   - `childALead_04_upstream_L25_exact_dichotomy`: instantiates directly on
     `cdxUltra25_positiveJoint_actual_nonempty_stage1`:
     - Branch A (`∀ k j, ¬ S1.isParTorus k j`): full `sep`, `(G, Sel)`, `(D, SpecV3, ChildA)`, and
       `V0Round1WitnessV3` all exist unconditionally on that exact `S1`, while `S2BPuncIdx Sel` is
       provably empty (`IsEmpty`).
     - Branch B (`∃ k j, S1.isParTorus k j`): a concrete parallel branch exists on `S1`, and the
       first unsatisfied interface field blocking `sep` on `CdxUltra25_PositiveJointUpstream4D` L25
       is `Extra05Round1SeparatedCapsV2Gen.hCpar_disj_M1` (alongside retaining `hFill` from
       `sub24_slabClear_nativeFill_r1SlabQuarter` at L56 of `PositiveJointUpstream4D`).
   - `childALead_04_upstream_with_stage0_ready`: retains `hFill` on the exact same `a4WitnessDETInput`
     setup so `C0 : Sub24Stage0CleanFamily` is already inhabited with 24/25 fields of full `sep` discharged.
4. **Section 4 — Real Nonempty `s2bZcore sep` Stage-2 Bridge (`sep + .parallelTorus → (G, Sel, D, SpecV3, ChildA)` + `CdxUltra25B_70` Push-Down)**:
   - `childALead_04_parTor_sep_actual_coreObs_and_generic`: inhabits `x_A ≠ x_B` on any `S1` with
     `S1.isParTorus k j`, certifies `(s2bZcore sep x_A).Nonempty ∧ (s2bZcore sep x_B).Nonempty`
     via `gpt32_actual_core_obstacle_nonempty`, constructs `(G, Sel)` via `s2b_step1_generic_and_selection`,
     and isolates Gap #3 (`Extra05EGenericCapFamily.sub`: disjoint embedded `s2bInitCap sep` forces `Sel.P = ∅`).
   - `childALead_04_actual_crossing_gives_positive_genus_specV3_childA_and_pushDown`: any physical
     mixed A–B crossing or `CaseASepBBCrossingSlabCert` on `s2bInitCap sep` forces a strictly positive
     Stage-2 puncture `(Sel.P x).Nonempty` under the real nonempty `s2bZcore sep`, immediately firing
     `ChildALead_03` (`D : CdxUltra25SelectedWideBodyData Sel`, `0 < (D.Body.branch x).genus`,
     `SpecV3`, literal `ChildA`) AND `CdxUltra25B_70.cdxUltra25B_pushDown_actual_distinct_hit`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Exact `.parallelTorus` Criterion & Stage-2 Index Collapse -/

section Stage1ParTorCriterion

/-- In any `SwarmV5.SwarmS1PuncturePlan Qv` (used by `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`),
a tubed (`.parallelTorus`) puncture exists **if and only if** `Qv` has an actual Whitney-disc collision. -/
theorem childALead_04_puncturePlan_tubed_iff_whitney_collision
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    (plan : SwarmV5.SwarmS1PuncturePlan Qv) :
    (∃ i : SwarmV5.SwarmS1PIdx Qv, plan.isTubed i = true) ↔
      ∃ (k l : Qv.Q.S.κ) (u v : ClosedD2), (k, u) ≠ (l, v) ∧
        (Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.1, (plan.partner i hi).1, SwarmV5.swarmS1PuncPt Qv i,
      SwarmV5.swarmS1PuncPt Qv (plan.partner i hi), ?_, plan.partner_hit i hi⟩
    intro hEq
    have hk : i.1 = (plan.partner i hi).1 := congrArg Prod.fst hEq
    have hpt : SwarmV5.swarmS1PuncPt Qv i = SwarmV5.swarmS1PuncPt Qv (plan.partner i hi) :=
      congrArg Prod.snd hEq
    apply plan.partner_ne i hi
    rcases i with ⟨ki, ji⟩
    cases hp : plan.partner ⟨ki, ji⟩ hi with
    | mk kp jp =>
      rw [hp] at hk hpt
      dsimp only at hk hpt
      subst hk
      have hu : (SwarmV5.swarmS1Choice Qv ki).u ji = (SwarmV5.swarmS1Choice Qv ki).u jp :=
        congrArg Subtype.val hpt
      have hji : ji = jp := SwarmV5.swarmS1_u_injective Qv ki hu
      subst hji; rfl
  · rintro ⟨k, l, u, v, hne, hHit⟩
    by_contra hnone
    push Not at hnone
    have hfalse : ∀ i : SwarmV5.SwarmS1PIdx Qv, plan.isTubed i = false := fun i =>
      Bool.eq_false_iff.mpr (hnone i)
    exact hne (plan.kept_core_inj k l u v
      (fun j hj => absurd hj (by rw [hfalse ⟨k, j⟩]; decide))
      (fun j hj => absurd hj (by rw [hfalse ⟨l, j⟩]; decide))
      hHit)

/-- Whenever `∀ k j, ¬ S1.isParTorus k j`, the Stage-2 parallel branch index type is empty, so
EVERY generic family and puncture selection on `S1` has ZERO Stage-2 punctures (`IsEmpty (S2BPuncIdx Sel)`),
even though `0 < (S1.T k).stage.toThickened.genus` holds for every `k : Qv.Q.S.κ`. -/
theorem childALead_04_noParTor_forces_empty_stage2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hNoPar : ∀ k (j : Fin (S1.C k).g), ¬ S1.isParTorus k j)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g) :
    IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) ∧
    ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G),
      IsEmpty (S2BPuncIdx Sel) ∧ (∀ x, Sel.P x = ∅) := by
  refine ⟨⟨fun x => hNoPar x.1 ((Sum.elim id id x.2.1).cast (hG_eq x.1)) x.2.2⟩,
    fun sep G Sel => ?_⟩
  have hEmptyIdx : IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    ⟨fun x => hNoPar x.1 ((Sum.elim id id x.2.1).cast (sep.hG_eq x.1)) x.2.2⟩
  exact ⟨⟨fun p => hEmptyIdx.false p.1⟩, fun x => (hEmptyIdx.false x).elim⟩

end Stage1ParTorCriterion

/-! ## Section 2: Full `Extra05Round1SeparatedCapsV2` Modulo the SOLE Field `hCpar_disj_M1` -/

section FullSepModuloSingleField

private lemma childALead04_preSlab2_le_r1Whit (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1PreSlab2 η_fill t ≤ extra05_r1WhitRadius η_fill t :=
  (s24c_r1PreSlab2_le_chain3_r1Whit η_fill t).trans
    (chainControlRadius_le_self (extra05_r1WhitRadius η_fill) (by omega) t)

private lemma childALead04_slabQuarter_le_r1Whit (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1SlabQuarter η_fill t ≤ extra05_r1WhitRadius η_fill t := by
  have h1 : sub24_r1SlabQuarter η_fill t ≤ extra05_r1SlabClearRadius η_fill t := by
    rw [s24c_r1SlabQuarter_eq_div]
    linarith [(extra05_r1SlabClearRadius η_fill).pos t]
  exact h1.trans (chainControlRadius_le_self (extra05_r1WhitRadius η_fill) (by omega) t)

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma childALead04_hasControlDiameter_mono_rad {η₁ η₂ : ControlRadius} {A : Set M}
    (hle : ∀ t, η₁ t ≤ η₂ t) (hA : HasControlDiameter r η₁ A) :
    HasControlDiameter r η₂ A :=
  fun x hx y hy => (hA x hx y hy).trans_le (hle (r x))

private lemma childALead04_capBdy_subset_bodyPunc
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing := by
  rintro x (hx | hx)
  · exact Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ hx)
  · exact Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ hx)

private lemma childALead04_meridianA_bdyCore_disj_parTorus
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (u : ClosedD2) (hu1 : ‖(u : Euc 2)‖ = 1) :
    swarmModelMeridianA.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉
      swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D := by
  rintro ⟨w, hw, hEq⟩
  have hpar := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw).2.2.2.1
  rw [hEq] at hpar
  let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have h1 : ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ = 1 + 1 / 64 := by
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p))‖ = 1 + 1 / 64
    unfold swarmMeridianAExt handleToEuc4
    have hw1 : (p.2 : Euc 2) 1 = 0 := rfl
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hw1, zero_div, Real.cos_zero, Real.sin_zero, add_zero]
    change ‖(1 + 1 / 64 : ℝ) • swarmDiskShift2D (-(u : Euc 2))‖ = 1 + 1 / 64
    rw [norm_smul, norm_swarmDiskShift2D, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 64),
      norm_neg, hu1, mul_one]
  have h2 : ‖euc4SndCLM (swarmModelMeridianA.framing p)‖ = 1 + 1 / 64 := by
    change ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p))‖ = 1 + 1 / 64
    unfold swarmMeridianAExt handleToEuc4
    have hw1 : (p.2 : Euc 2) 1 = 0 := rfl
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hw1, zero_div, Real.cos_zero, Real.sin_zero, sub_zero]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 64), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  linarith

private lemma childALead04_capA0_core_disj_parTorus
    {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (k m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    Disjoint (Set.range (outCaps.toF3S2.clean.capA k).disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift m sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, rfl⟩ hxPar
  by_cases hu : (u : Euc 2) ∈ OpenD2
  · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
      ((SwarmV5.swarmLiftParTorus Qv hLift m sgn _ hρ0 _).subset_body_union_puncture hxPar)
  · have hu1 : ‖(u : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
    by_cases hkm : k = m
    · subst hkm
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hu1⟩
      have hcore_eq : (outCaps.toF3S2.clean.capA k).disc.core u =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing pa.1) := by
        change (outCaps.toF3S2.clean.capA k).disc.framing pa.1 = _
        rw [(outCaps.toF3S2.clean.capA k).disc.agrees_boundary pa,
          hLift.basisA_map_eq k pa, swarmModelMeridianA.agrees_boundary pa]
      rcases hxPar with ⟨w, hw, hwEq⟩
      have hzm : swarmModelMeridianA.framing pa.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨pa.1, rfl⟩))
      have hzw : swarmParTorusMap sgn α ρ w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2
            (s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨w, hw, rfl⟩)))
      have heq_euc : swarmModelMeridianA.framing pa.1 = swarmParTorusMap sgn α ρ w :=
        (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
          hzm hzw (hcore_eq.symm.trans hwEq.symm)
      exact childALead04_meridianA_bdyCore_disj_parTorus sgn hα0 hα hρ0 hρ u hu1 ⟨w, hw, heq_euc.symm⟩
    · rcases (SwarmV5.swarmLiftParTorus Qv hLift m sgn _ hρ0 _).subset_body_union_puncture hxPar with hB | hP
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body k m hkm)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) hB
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc k m)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) hP

/-- **24/25-Field Exact Reduction for Full `Extra05Round1SeparatedCapsV2`**:
Given ANY Stage-0 clean family `C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab`,
unmoved `(M_A1 := outCaps.toF3S2.clean.capA, M_B1 := outCaps.toF3S2.clean.capB)` and `C0.C_par`
already satisfy **24 out of 25 fields** of full `Extra05Round1SeparatedCapsV2` (including
`V0ValidCapBV2.hCoreDisjPar`, `hM1_clear_stage1Tor`, `hM1_pair`, and all `hCpar_*` clearances);
ONLY **`hCpar_disj_M1`** (`C0.C_par` disjoint from `capA ∪ exactDualCore capB`) is needed! -/
theorem childALead_04_sep_of_stage0_Cpar_disj_M0
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (hCpar_disj_M0 : ∀ (m : Qv.Q.S.κ) (c : Sub24ParCapIdx S1),
      Disjoint (Set.range (C0.C_par c).disc.core)
        (Set.range (outCaps.toF3S2.clean.capA m).disc.core ∪
          SwarmV5.swarmRound2ExactDualCore Qv m (outCaps.toF3S2.clean.capB m))) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  let M_A1 := outCaps.toF3S2.clean.capA
  let M_B1 := outCaps.toF3S2.clean.capB
  have hM0_clear_stage1Tor : ∀ (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (sub24_baseCap0 outCaps α).disc.core) := by
    intro α l j
    have hCoreSub : Set.range (sub24_baseCap0 outCaps α).disc.core ⊆ outCaps.toF3S2.clean.carrierUnion :=
      (sub24_baseCap0 outCaps α).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps α)
    have hEx := hClear_car.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear_car.1 ⟨l, j, hpar⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      refine Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))) ?_)
      rcases α with ⟨k, b⟩
      cases b
      · exact (childALead04_capA0_core_disj_parTorus outCaps k m sgn hα0 hα200 hρ0' hρ8).symm
      · exact (outCaps.toF3S2.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0' hρ8).symm
  have hValidMB1 : V0ValidCapBV2 Qv hLift (extra05_r1WhitRadius η_fill) M_B1 := {
    hCollar := outCaps.toF3S2.validB.hCollar
    hSmall := fun k =>
      childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill)
        (outCaps.capB_small_preSlab2 k)
    hOuterCollarCore := outCaps.toF3S2.validB.hOuterCollarCore
    hWhitneyCore := outCaps.toF3S2.validB.hWhitneyCore
    hInner_clear_neckSlab := outCaps.toF3S2.validB.hInner_clear_neckSlab
    hCoreDisjPar := outCaps.toF3S2.validB.hCoreDisjPar
  }
  have hZfill_disj : Disjoint Z_slab (v0Stage4Obs Qv) :=
    hZsl_disj.mono_right (v0Stage4Obs_subset_extra05 Qv)
  exact ⟨{
    hG_eq := C0.hG_eq
    M_A1 := M_A1
    M_B1 := M_B1
    validMB1 := hValidMB1
    hMA1_collar := fun _ _ _ => rfl
    hMA1_small := fun k =>
      childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill)
        (outCaps.capA_small_preSlab2 k)
    hMA1_outerCollar := fun k l =>
      (outCaps.toF3S2.clean.capA_disj_collar k l).mono_left (M_A1 k).disc.range_core_subset
    hMA1_whitney := fun k l =>
      (outCaps.toF3S2.clean.capA_disj_whitney k l).mono_left (M_A1 k).disc.range_core_subset
    hMA1_inner_clear_neckSlab := fun k m =>
      (outCaps.capA_core_disj_exactNeckAndSlab k m).mono_left (Set.image_subset_range _ _)
    hMA1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ h
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
        (childALead04_capBdy_subset_bodyPunc Qv m h)
    hMA1_finDP := outCaps.capA_finDP
    hMB1_inner_clear_crescent := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ h
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
        (extra05E_crescent_sub_body_union_punc Qv hLift m h)
    hMB1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ h
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
        (childALead04_capBdy_subset_bodyPunc Qv m h)
    hM1_clear_stage1Tor := fun k l j => by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (outCaps.toF3S2.validB.hCollar k)]
      refine Disjoint.union_right (hM0_clear_stage1Tor (k, false) l j)
        (Disjoint.union_right (hClear_car.2.1 k l j)
          ((hM0_clear_stage1Tor (k, true) l j).mono_right (Set.image_subset_range _ _)))
    hM1_clear_retBase := fun k l =>
      Disjoint.union_right
        ((hClear_car.2.2.2.2.1 l).mono_right
          ((M_A1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, false))))
        ((hClear_car.2.2.2.2.1 l).mono_right
          ((M_B1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, true))))
    hM1_clear_localFill_closed := fun k l j hnot => by
      have hEx := hClear_car.2.2.2.1 l j
      cases hk : S1.kind l j with
      | parallelTorus =>
        exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        rw [hk] at hEx
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (outCaps.toF3S2.validB.hCollar k)]
        refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
        · exact hEx.1.mono_right
            (((M_A1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, false))).trans
              (Set.subset_union_left.trans Set.subset_union_left))
        · exact hEx.1.mono_right
            ((Set.subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
              (Set.subset_union_right.trans Set.subset_union_left))
        · exact hEx.1.mono_right
            (((Set.image_subset_range _ _).trans
              ((M_B1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, true)))).trans
              (Set.subset_union_left.trans Set.subset_union_left))
    hM1_hit_inner := fun k m isB u v hne hEq => by
      cases isB
      · exact C0.hM0_hit_inner (k, false) (m, true) u v hne hEq
      · exact C0.hM0_hit_inner (k, true) (m, true) u v hne hEq
    hM1_hit_transv := fun k m isB u v hne hEq => by
      cases isB
      · exact C0.hM0_hit_transv (k, false) (m, true) u v hne hEq
      · exact C0.hM0_hit_transv (k, true) (m, true) u v hne hEq
    C_parA := fun k j h => C0.C_par (⟨k, j.cast (C0.hG_eq k), h⟩, false)
    C_parB := fun k j h => C0.C_par (⟨k, j.cast (C0.hG_eq k), h⟩, true)
    hCpar_collar := fun k j h p hp => by
      constructor
      · refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, false))
      · refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, true))
    hCpar_small := fun k j h =>
      ⟨childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill)
          (C0.hCpar_small (⟨k, j.cast (C0.hG_eq k), h⟩, false)),
       childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill)
          (C0.hCpar_small (⟨k, j.cast (C0.hG_eq k), h⟩, true))⟩
    hCpar_disj_M1 := fun m k j h =>
      ⟨hCpar_disj_M0 m (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCpar_disj_M0 m (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_disj_ownStage1 := fun k j h =>
      ⟨C0.hCpar_open_disj_stage1 (⟨k, j.cast (C0.hG_eq k), h⟩, false) k,
       C0.hCpar_open_disj_stage1 (⟨k, j.cast (C0.hG_eq k), h⟩, true) k⟩
    hCpar_clear_ext := fun k j h =>
      ⟨C0.hCpar_clear_ext (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       C0.hCpar_clear_ext (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h =>
      ⟨C0.hCpar_open_clear_v0Stage4Obs (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       C0.hCpar_open_clear_v0Stage4Obs (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_crescent := fun m k j h =>
      ⟨C0.hCpar_open_clear_crescent (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       C0.hCpar_open_clear_crescent (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    Z_fill_sep := Z_slab
    hZfill_closed := hZsl_cl
    hZfill_disj := hZfill_disj
    hM1_pair := fun k m isB => by
      obtain ⟨pair_M, hFill_M⟩ := C0.hM0_pair_slab (k, isB) (m, true)
      cases isB
      · refine ⟨{
          toSwarmFiniteOppositePairing := pair_M.toSwarmFiniteOppositePairing
          hit := pair_M.hit
          fill := fun p => by
            obtain ⟨D, hbd, hsub, hsm⟩ := hFill_M p
            exact ⟨D, hbd, hZfill_disj.mono_left hsub,
              childALead04_hasControlDiameter_mono_rad (childALead04_slabQuarter_le_r1Whit η_fill) hsm⟩
        }, fun p => by
          obtain ⟨D, hbd, hsub, hsm⟩ := hFill_M p
          exact ⟨D, hbd, hsub,
            childALead04_hasControlDiameter_mono_rad (childALead04_slabQuarter_le_r1Whit η_fill) hsm⟩⟩
      · refine ⟨{
          toSwarmFiniteOppositePairing := pair_M.toSwarmFiniteOppositePairing
          hit := pair_M.hit
          fill := fun p => by
            obtain ⟨D, hbd, hsub, hsm⟩ := hFill_M p
            exact ⟨D, hbd, hZfill_disj.mono_left hsub,
              childALead04_hasControlDiameter_mono_rad (childALead04_slabQuarter_le_r1Whit η_fill) hsm⟩
        }, fun p => by
          obtain ⟨D, hbd, hsub, hsm⟩ := hFill_M p
          exact ⟨D, hbd, hsub,
            childALead04_hasControlDiameter_mono_rad (childALead04_slabQuarter_le_r1Whit η_fill) hsm⟩⟩
  }⟩

/-- **Unconditional Full `Extra05Round1SeparatedCapsV2` Whenever `∀ k j, ¬ S1.isParTorus k j`**:
Re-indexes `S1` cleanly to `ε_min` from `sub24_slabClear_nativeFill_r1SlabQuarter` and discharges
full `Extra05Round1SeparatedCapsV2` directly on THAT EXACT `S1` (zero `Step C/D/E/F`, zero `hParTor_step`). -/
theorem childALead_04_sep_uncond_of_noParTor
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hNoPar : ∀ k (j : Fin (S1.C k).g), ¬ S1.isParTorus k j) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  obtain ⟨ε₀, hε₀, hFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε' : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (outCaps.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε'_bounds : ∀ i, 0 < ε' i ∧ ε' i ≤ 1 / 4 := fun ⟨l, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨l, Sum.inl j⟩).1 (half_pos (outCaps.toF3S2.deltaInjA_pos l)),
        (min_le_left _ _).trans (hε₀ ⟨l, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨l, Sum.inr j⟩
  have hε'A : ∀ l, ε' ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  have hε'_le_ε₀ : ∀ i, ε' i ≤ ε₀ i := fun ⟨l, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hClear' : P1AStage4Stage1Clear ε' outCaps.toF3S2.clean.carrierUnion S1 :=
    ⟨fun x => (hNoPar x.1 x.2.1 x.2.2).elim,
      hClear_car.2.1, hClear_car.2.2.1, hClear_car.2.2.2.1, hClear_car.2.2.2.2.1, hClear_car.2.2.2.2.2⟩
  let F' := extra05E_combinedCapFamily hε'_bounds S1
    (fun x => ⟨(hClear'.1 x).2.2.2.1, (hClear'.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F'.Idx
    label := F'.label
    finite_fiber := F'.finite_fiber
    sgn := F'.sgn
    offset := F'.offset
    width := F'.width
    offset_le := F'.offset_le
    offset_lt := fun a => (F'.offset_lt a).trans_le (hε'_le_ε₀ (F'.label a))
    width_pos := F'.width_pos
    width_le := F'.width_le
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull outCaps hε'_bounds hε'A S1
    hClear' pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  exact childALead_04_sep_of_stage0_Cpar_disj_M0 Qv hLift outCaps S1 hClear' hZsl_cl hZsl_disj C0
    (fun _ c => (hNoPar c.1.1 c.1.2.1 c.1.2.2).elim)

end FullSepModuloSingleField

/-! ## Section 3: Exact Audit on Shared `CdxUltra25_PositiveJointUpstream4D` L25 -/

section UpstreamL25Audit

/-- **Exact Dichotomy on Shared `CdxUltra25_PositiveJointUpstream4D.lean` L25** (zero new `Qv` built
from scratch!): unpacks the exact upstream `(Qv, hLift, outCaps, probe, ε, S1)` and proves:
- **Branch A (`∀ k j, ¬ S1.isParTorus k j`)**: full `sep`, `(G, Sel)`, `(D, SpecV3, ChildA)`, and
  frozen `V0Round1WitnessV3` all exist unconditionally on THAT EXACT `S1`, while
  `IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)` and `IsEmpty (S2BPuncIdx Sel)`
  (proving that `0 < (S1.T k).stage.toThickened.genus` alone creates zero Stage-2 punctures!).
- **Branch B (`∃ k j, S1.isParTorus k j`)**: a genuine parallel-torus branch exists on `S1`,
  where full `sep` reduces to the single field `Extra05Round1SeparatedCapsV2Gen.hCpar_disj_M1`
  (once `hFill` from `sub24_slabClear_nativeFill_r1SlabQuarter` is retained). -/
theorem childALead_04_upstream_L25_exact_dichotomy :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      Nonempty Qv.Q.S.κ ∧
      (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      (((∀ k (j : Fin (S1.C k).g), ¬ S1.isParTorus k j) ∧
        ∃ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) ∧
          IsEmpty (S2BPuncIdx Sel) ∧
          (∃ D : CdxUltra25SelectedWideBodyData Sel,
            Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
            Nonempty (Extra05ESub25ChildAData D.Body)) ∧
          (∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1))) ∨
       (∃ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j)) := by
  intro η_fill η P
  obtain ⟨Qv, hLift, outCaps, probe, ε, S1, hκ, hpos, hFull, hε, hεA, hClear⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  refine ⟨Qv, hLift, outCaps, probe, ε, S1, hκ, hpos, hClear, ?_⟩
  by_cases hPar : ∃ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j
  · exact Or.inr hPar
  · push Not at hPar
    have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 :=
      extra05E_stage1Clear_mono_Z (Set.subset_union_left.trans Set.subset_union_left) hClear.1.1
    obtain ⟨sep⟩ := childALead_04_sep_uncond_of_noParTor Qv hLift hFull outCaps S1 hClear_car hPar
    obtain ⟨G, ⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
    have hEmp := (childALead_04_noParTor_forces_empty_stage2 hPar sep.hG_eq).2 sep G Sel
    have hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false :=
      fun p => (hEmp.1.false p).elim
    obtain ⟨D, hSpec, hCA⟩ := childALead_03_exists_selectedWide_caseA_body_and_childA
      Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
    have hR1 := cdxUltra25_round1_of_no_punctures hFull probe hClear.1.1 Sel hEmp.2 hClear.1.2.1
    exact Or.inl ⟨hPar, sep, G, Sel,
      (childALead_04_noParTor_forces_empty_stage2 (outCaps := outCaps) hPar sep.hG_eq).1,
      hEmp.1, ⟨D, hSpec, hCA⟩, hR1⟩

/-- **Stage-0-Ready Upstream Witness (Retaining `hFill` Dropped at `PositiveJointUpstream4D` L56)**:
On the exact same `a4WitnessDETInput` setup, retains `hFill` from `sub24_slabClear_nativeFill_r1SlabQuarter`
so `C0 : Sub24Stage0CleanFamily` is already populated unconditionally (24/25 fields of full `sep`
discharged; ONLY `Extra05Round1SeparatedCapsV2Gen.hCpar_disj_M1` remains when `∃ k j, S1.isParTorus k j`!). -/
theorem childALead_04_upstream_with_stage0_ready :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (Z_slab : Set Euc4)
      (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab),
      Nonempty Qv.Q.S.κ ∧
      (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      ((∀ (m : Qv.Q.S.κ) (c : Sub24ParCapIdx S1),
          Disjoint (Set.range (C0.C_par c).disc.core)
            (Set.range (outCaps.toF3S2.clean.capA m).disc.core ∪
              SwarmV5.swarmRound2ExactDualCore Qv m (outCaps.toF3S2.clean.capB m))) →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)) := by
  intro η_fill η P
  let A := a4WitnessCassonData (p1aPieceInputRadius η)
    (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨Qv, hF, _, hLift, hFull⟩ := swarmP1AExtra_exists_v5_and_extraFull η P A
  have hhit : (Qv.Q.S.F' (0 : Fin 2)).core xPosEuc4 = (Qv.Q.S.F' (1 : Fin 2)).core xPosEuc4 := by
    rw [hF 0, hF 1]
    exact (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  have hne : ((0 : Fin 2), xPosEuc4) ≠ ((1 : Fin 2), xPosEuc4) :=
    fun h => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
  obtain ⟨k, _, _⟩ := Qv.Q.S.whitneyPair_covers 0 1 xPosEuc4 xPosEuc4 hne hhit
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀, hε₀, hFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨l, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨l, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos l)),
        (min_le_left _ _).trans (hε₀ ⟨l, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨l, Sum.inr j⟩
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨l, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  let Z := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hZ_cl : IsClosed Z :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZ_whit : ∀ l : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney l).core) Z := fun l =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m l).symm
          (oc.toF3S2.clean.capB_disj_whitney m l).symm).union_right
      (probe.hDisj_whitney l)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift l)
  have hZ_col : ∀ l : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) Z := fun l =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m l).symm
          (oc.toF3S2.clean.capB_disj_collar m l).symm).union_right
      (probe.hDisj_collar l)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift l)
  obtain ⟨S1, hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift ε
    (fun i => (hε_bounds i).1) Z hZ_cl hZ_whit hZ_col
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z (Set.subset_union_left.trans Set.subset_union_left) hClear.1.1
  let F' := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClear_car.1 x).2.2.2.1, (hClear_car.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F'.Idx, label := F'.label, finite_fiber := F'.finite_fiber,
    sgn := F'.sgn, offset := F'.offset, width := F'.width,
    offset_le := F'.offset_le,
    offset_lt := fun a => (F'.offset_lt a).trans_le (hε_le_ε₀ (F'.label a)),
    width_pos := F'.width_pos, width_le := F'.width_le
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hεA S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨hg, _⟩ := S1.stage1_basis_props k
  have hpos : 0 < (S1.T k).stage.toThickened.genus := by rw [hg]; exact (S1.C k).hg
  exact ⟨Qv, hLift, oc, probe, ε, S1, Z_slab, C0, ⟨k⟩, ⟨k, hpos⟩, hClear, fun hDisj =>
    childALead_04_sep_of_stage0_Cpar_disj_M0 Qv hLift oc S1 hClear_car hZsl_cl hZsl_disj C0 hDisj⟩

end UpstreamL25Audit

/-! ## Section 4: Real Nonempty `s2bZcore sep` Stage-2 Bridge & `CdxUltra25B_70` Push-Down -/

section ActualCoreObsStage2Bridge

/-- On ANY `S1` carrying a `.parallelTorus` puncture and ANY `sep : Extra05Round1SeparatedCapsV2`:
1. Inhabits explicit distinct A/B branches `x_A ≠ x_B : SwarmOblig2BParBranchIdx S1 sep.hG_eq`,
2. Certifies `(s2bZcore sep x_A).Nonempty ∧ (s2bZcore sep x_B).Nonempty` (`GPTLead32PositiveObstacle4D`),
3. Unconditionally constructs `(G, Sel)` via `s2b_step1_generic_and_selection` respecting the ACTUAL
   `s2bZopen Qv S1` and ACTUAL nonempty `s2bZcore sep`,
4. Proves **Gap #3 (`Extra05EGenericCapFamily.sub`)**: if the initial separated caps `s2bInitCap sep`
   have pairwise-disjoint framings and embedded cores, then EVERY `G` and `Sel` on `sep` has `Sel.P x = ∅`. -/
theorem childALead_04_parTor_sep_actual_coreObs_and_generic
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j) :
    ∃ x_A x_B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      x_A ≠ x_B ∧
      x_A.2.1.isRight = false ∧ x_B.2.1.isRight = true ∧
      (s2bZcore sep x_A).Nonempty ∧ (s2bZcore sep x_B).Nonempty ∧
      (∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
        Nonempty (Extra05EPunctureSelection G)) ∧
      (Pairwise (Disjoint on fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
            Set.range (s2bInitCap sep x).disc.framing) →
        ∀ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G),
          (∀ x y, x ≠ y → Disjoint (Set.range (G.C x).disc.core) (Set.range (G.C y).disc.core)) ∧
          (∀ x (u : Sel.P x), (Sel.partner x u).1 = x) ∧
          ((∀ x, Function.Injective (G.C x).disc.core) → ∀ x, Sel.P x = ∅)) := by
  let jT : Fin (S1.T k).stage.toThickened.genus := j.cast (sep.hG_eq k).symm
  have hpar' : S1.isParTorus k (jT.cast (sep.hG_eq k)) := by simpa [jT] using hpar
  let x_A : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨Sum.inl jT, hpar'⟩⟩
  let x_B : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨Sum.inr jT, hpar'⟩⟩
  have hne : x_A ≠ x_B := by
    intro h
    have h2 : x_A.2.1.isRight = x_B.2.1.isRight := congrArg (fun z => z.2.1.isRight) h
    simp [x_A, x_B] at h2
  refine ⟨x_A, x_B, hne, rfl, rfl,
    gpt32_actual_core_obstacle_nonempty sep x_A,
    gpt32_actual_core_obstacle_nonempty sep x_B,
    s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep, ?_⟩
  intro hPw G Sel
  have hCrossDisj : ∀ x y, x ≠ y → Disjoint (Set.range (G.C x).disc.core) (Set.range (G.C y).disc.core) :=
    fun x y hxy => (hPw hxy).mono
      ((G.C x).disc.range_core_subset.trans (G.sub x))
      ((G.C y).disc.range_core_subset.trans (G.sub y))
  have hSelfOnly : ∀ x (u : Sel.P x), (Sel.partner x u).1 = x := by
    intro x u
    by_contra hne'
    exact Set.disjoint_left.mp (hCrossDisj x (Sel.partner x u).1 (Ne.symm hne'))
      ⟨u.1, rfl⟩ ⟨(Sel.partner x u).2, (Sel.partner_hit x u).symm⟩
  refine ⟨hCrossDisj, hSelfOnly, fun hInj x => ?_⟩
  refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  have hxp : (Sel.partner x ⟨u, hu⟩).1 = x := hSelfOnly x ⟨u, hu⟩
  have hhit : (G.C x).disc.core u = (G.C x).disc.core (Sel.partner x ⟨u, hu⟩).2 := by
    have h1 := Sel.partner_hit x ⟨u, hu⟩
    have hc : ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hy : y = x) (v : ClosedD2),
        (G.C y).disc.core v = (G.C x).disc.core v := by rintro _ rfl _; rfl
    exact h1.trans (hc _ hxp _)
  have hu_eq : u = (Sel.partner x ⟨u, hu⟩).2 := hInj x hhit
  exact Sel.partner_ne x ⟨u, hu⟩ (Prod.ext hxp.symm hu_eq)

/-- **Positive-Genus Stage-2 Puncture Bridge Under Real Nonempty `s2bZcore sep` (`ChildALead_03` + `CdxUltra25B_70`)**:
On ANY `ClosedLoc` `(Qv, hLift, outCaps, probe, ε, S1, sep, G, Sel)` (respecting the ACTUAL nonempty
`s2bZcore sep` from `GPTLead32PositiveObstacle4D`), ANY physical mixed A–B crossing (in particular,
any `CaseASepBBCrossingSlabCert (s2bInitCap sep) x y` with `x` a B-branch and `y` an A-branch!):
1. Certifies `(s2bZcore sep x).Nonempty ∧ (s2bZcore sep y).Nonempty`,
2. Forces an actual Stage-2 puncture `u ∈ Sel.P x` (`0 < (Sel.P x).card`) with distinct partner `y ≠ x`,
3. Immediately fires `ChildALead_03` on the SAME `(G, Sel)` to produce a concrete selected wide Case-A
   body `D : CdxUltra25SelectedWideBodyData Sel` with strictly positive Stage-2 genus
   `0 < (D.Body.branch x).genus`, `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)`, AND literal
   `Nonempty (Extra05ESub25ChildAData D.Body)` (`k = 0`), AND
4. Immediately fires `CdxUltra25B_70.cdxUltra25B_pushDown_actual_distinct_hit` on `(x, ⟨u, hu⟩)` to
   yield the distinct-sheet push-down cap `C'` + ambient diffeomorphism `Φ` preserving all main exact
   carriers `M_A1 ∪ exactDualCore M_B1`! -/
theorem childALead_04_actual_crossing_gives_positive_genus_specV3_childA_and_pushDown
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    (hHitOrCert : (∃ u v : ClosedD2, (G.C x).disc.core u = (G.C y).disc.core v) ∨
      Nonempty (CaseASepBBCrossingSlabCert (s2bInitCap sep) x y)) :
    (s2bZcore sep x).Nonempty ∧ (s2bZcore sep y).Nonempty ∧
    ∃ (u : ClosedD2) (hu : u ∈ Sel.P x),
      0 < (Sel.P x).card ∧
      x ≠ (Sel.partner x ⟨u, hu⟩).1 ∧
      (∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch x).genus),
        0 < (D.Body.branch x).genus ∧
        cdx25p1_selectedPunc D x j = ⟨x, u, hu⟩ ∧
        Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
        Nonempty (Extra05ESub25ChildAData D.Body)) ∧
      (∃ (C' : SmoothCap4D (s2bParBdry x)) (Φ : SmoothDiffeo4D M) (u_exit : Euc 2),
        1 < ‖u_exit‖ ∧
        (G.C (Sel.partner x ⟨u, hu⟩).1).zeroSheetPush u_exit ∉
          Set.range (G.C (Sel.partner x ⟨u, hu⟩).1).disc.core ∧
        Φ ((G.C x).disc.core u) = (G.C (Sel.partner x ⟨u, hu⟩).1).zeroSheetPush u_exit ∧
        (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
        ∀ m, Disjoint (Set.range C'.disc.core)
          (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  have hxy : x ≠ y := by rintro rfl; simp [hx] at hy
  have hHit : ∃ u v : ClosedD2, (G.C x).disc.core u = (G.C y).disc.core v := by
    rcases hHitOrCert with h | hH
    · exact h
    · rcases hH with ⟨H⟩
      exact caseASep_generic_pair_hits_of_crossingSlab G H
  obtain ⟨u, v, huv⟩ := hHit
  obtain ⟨hu, hpart, _⟩ := gpt29_forced_mixed_puncture hCaseA hx hy huv
  have hne_part : x ≠ (Sel.partner x ⟨u, hu⟩).1 := by
    rw [hpart]; exact hxy
  have hcard : 0 < (Sel.P x).card := Finset.card_pos.mpr ⟨u, hu⟩
  obtain ⟨D, hSpec, hCA⟩ := childALead_03_exists_selectedWide_caseA_body_and_childA
    Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  obtain ⟨j, hj⟩ := cdx25p1_selectedWide_realizes_puncture D ⟨x, u, hu⟩
  obtain ⟨C', Φ, u_exit, hu1, hnot, hΦ, hbd, _, _, _, _, hM1⟩ :=
    cdxUltra25B_pushDown_actual_distinct_hit Sel x ⟨u, hu⟩ hne_part
  exact ⟨gpt32_actual_core_obstacle_nonempty sep x,
    gpt32_actual_core_obstacle_nonempty sep y,
    u, hu, hcard, hne_part,
    ⟨D, j, Nat.zero_lt_of_lt j.2, hj, hSpec, hCA⟩,
    ⟨C', Φ, u_exit, hu1, hnot, hΦ, hbd, hM1⟩⟩

/-- **Msg 33 §2 Direct `Cdx25P1_52` Validation From Any Real-Obstacle Mixed Crossing**:
Derives the actual Stage-2 puncture `p := ⟨x, u, hu⟩ : S2BPuncIdx Sel` from a genuine mixed A–B hit
or `CaseASepBBCrossingSlabCert (s2bInitCap sep) x y` under the real nonempty `s2bZcore sep`
(no externally postulated `p`), and feeds `p` directly into compiled
`Cdx25P1_52.cdx25p1_positive_actual_childA_and_meridian_endpoints` to validate the full
`(D, j, CA, 0 < (D.B.branch p.1).g, PathSpec, OutCor, coreEntry, Sph, A, Cdx25BWideExitReady)`
payload on that identical selected wide body `D`! -/
theorem childALead_04_actual_crossing_fires_cdx25p1_52
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    (hHitOrCert : (∃ u v : ClosedD2, (G.C x).disc.core u = (G.C y).disc.core v) ∨
      Nonempty (CaseASepBBCrossingSlabCert (s2bInitCap sep) x y)) :
    (s2bZcore sep x).Nonempty ∧ (s2bZcore sep y).Nonempty ∧
    ∃ (p : S2BPuncIdx Sel),
      p.1 = x ∧
      p.1 ≠ (Sel.partner p.1 p.2).1 ∧
      ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch p.1).genus)
        (CA : Extra05ESub25ChildAData D.Body),
        cdx25p1_selectedPunc D p.1 j = p ∧
        0 < (D.B.branch p.1).g ∧
        Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
        Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
        (∀ z (l : Fin (D.B.branch z).g), CdxUltra25WideCoreEntryCap D.B z ((D.B.branch z).bA l)) ∧
        let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1, j⟩
        let t := cdx25p1_selectedPartnerTorus D i
        ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ z, (D.B.branch z).bodyEnv) t.1)
          (a : Euc 2) (δ R d : ℝ) (A : Cdx25B2RegularAnnulus M),
          0 < δ ∧ 1 < R ∧
          (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              (S1.B.base t.1).F (S1.ρ t.1)
                (euc2ProdToEuc4 (a + δ • q.1.2.1, R • q.1.1.1))) ∧
          Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪
              ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (Sph.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∧
          HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
          Cdx25BWideExitReady D.B p.1 (D.f p.1 j) Sph d ∧
          Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
            (cdx25p1_actualChildAFullUnion D CA) ∧
          Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
            (A.F '' cdx25B_annulus) := by
  have hxy : x ≠ y := by rintro rfl; simp [hx] at hy
  have hHit : ∃ u v : ClosedD2, (G.C x).disc.core u = (G.C y).disc.core v := by
    rcases hHitOrCert with h | hH
    · exact h
    · rcases hH with ⟨H⟩
      exact caseASep_generic_pair_hits_of_crossingSlab G H
  obtain ⟨u, v, huv⟩ := hHit
  obtain ⟨hu, hpart, _⟩ := gpt29_forced_mixed_puncture hCaseA hx hy huv
  let p : S2BPuncIdx Sel := ⟨x, u, hu⟩
  have hne_part : p.1 ≠ (Sel.partner p.1 p.2).1 := by
    change x ≠ (Sel.partner x ⟨u, hu⟩).1
    rw [hpart]; exact hxy
  exact ⟨gpt32_actual_core_obstacle_nonempty sep x,
    gpt32_actual_core_obstacle_nonempty sep y,
    p, rfl, hne_part,
    cdx25p1_positive_actual_childA_and_meridian_endpoints
      hFull probe hε hεA hClear hCaseA p⟩

end ActualCoreObsStage2Bridge

#print axioms Poincare4DModern.Core.childALead_04_puncturePlan_tubed_iff_whitney_collision
#print axioms Poincare4DModern.Core.childALead_04_noParTor_forces_empty_stage2
#print axioms Poincare4DModern.Core.childALead_04_sep_of_stage0_Cpar_disj_M0
#print axioms Poincare4DModern.Core.childALead_04_sep_uncond_of_noParTor
#print axioms Poincare4DModern.Core.childALead_04_upstream_L25_exact_dichotomy
#print axioms Poincare4DModern.Core.childALead_04_upstream_with_stage0_ready
#print axioms Poincare4DModern.Core.childALead_04_parTor_sep_actual_coreObs_and_generic
#print axioms Poincare4DModern.Core.childALead_04_actual_crossing_gives_positive_genus_specV3_childA_and_pushDown
#print axioms Poincare4DModern.Core.childALead_04_actual_crossing_fires_cdx25p1_52

end Poincare4DModern.Core
