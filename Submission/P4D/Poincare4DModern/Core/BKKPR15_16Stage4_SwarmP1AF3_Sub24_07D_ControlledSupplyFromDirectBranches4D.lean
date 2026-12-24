import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07C_DirectV3BStage2Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Direct Bridge from `Sub24_07C` Pre-Built V3B Stage-2 Branches to `CdxAstraV3BControlledSupply → hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_07D_ControlledSupplyFromDirectBranches4D`)

Ultra-compact (<5 KB) glue connecting `Sub24_07C.sub24_07C_direct_v3b_stage2_and_witnessV2`
directly into compiled `CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply`:
1. `sub24_07D_controlledInvariant_of_direct_v3b_branches`: turns ANY family of pre-built
   `.parallelTorus` height-1 gropes `G_par x` carrying `Sub24V3BStageClearAt` at radius
   `R_out ∈ [1/4, 3/4]` (e.g. `1/2` or `3/4` from `Sub24_07B`/`Sub24_07C`) into literal
   `∃ S2_r1, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1` (the exact same `S2_r1`,
   `V0Round1WitnessV2`, and 4-field `CdxAstraV3BStagePaths` on every branch, preserving
   `S2_r1.GA k j = G_par ⟨k, ⟨.inl j, h⟩⟩` and `S2_r1.GB k j = G_par ⟨k, ⟨.inr j, h⟩⟩` verbatim!).
2. `sub24_07D_hP1A_v3_of_direct_v3b_branch_provider`: plugs any upstream provider of those
   pre-built `.parallelTorus` height-1 gropes straight into untouched frozen
   `Poincare4DModern.Core.hP1A_v3` via `cdxAstraV3B_hP1A_v3_of_controlled_supply`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Turns ANY pre-built `.parallelTorus` height-1 grope family carrying `Sub24V3BStageClearAt`
at radius `R_out ∈ [1/4, 3/4]` directly into literal `CdxAstraV3BControlledInvariant`
(same `S2_r1`, literal `V0Round1WitnessV2`, and 4-field `CdxAstraV3BStagePaths` on every branch). -/
theorem sub24_07D_controlledInvariant_of_direct_v3b_branches
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {R_out : ℝ} (hRout_lo : (1 / 4 : ℝ) ≤ R_out) (hRout_hi : R_out ≤ 3 / 4)
    (G_par : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hSeam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      (G_par x).bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening =
        Set.range (extra05E_sub25_parBdry x).map)
    (hV3B : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Sub24V3BStageClearAt (G_par x).stage R_out (v6StepDKbB Qv))
    (hFinA : ∀ x i, ((G_par x).childA i).disc.doublePoints.Finite)
    (hFinB : ∀ x i, ((G_par x).childB i).disc.doublePoints.Finite)
    (hGoodA : ∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childA i))
    (hGoodB : ∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childB i))
    (hBody_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (G_par x).bodyCarrier)
    (hBranch_small : ∀ x, HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
      ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier))
    (parBodies_pw :
      Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) =>
        Disjoint (G_par x).bodyCarrier (G_par y).bodyCarrier)
    (parBody_disj_foreign_stage1 : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (l : Qv.Q.S.κ), x.1 ≠ l →
      Disjoint (G_par x).bodyCarrier (S1.T l).stage.toThickened.thickening)
    (par_disj_localFill : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier) (s2bLocalFillGropeUnion S1))
    (parOpenCaps_disj_stage1 : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (l : Qv.Q.S.κ),
      Disjoint (G_par x).openCapsCarrier (S1.T l).stage.toThickened.thickening)
    (parOpenCaps_disj_otherParBodies :
      ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), x ≠ y →
        Disjoint (G_par x).openCapsCarrier (G_par y).bodyCarrier)
    (parOwnCollar : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
        ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (parForeignCollar : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (l : Qv.Q.S.κ), x.1 ≠ l →
      Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (G_par x).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (G_par x).bodyCarrier ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1 := by
  obtain ⟨S2_r1, hW2, hClr, _⟩ :=
    sub24_07C_direct_v3b_stage2_and_witnessV2 (sep := sep) probe hClear hRout_lo
      G_par hSeam hV3B hFinA hFinB hGoodA hGoodB hBody_small hBranch_small
      parBodies_pw parBody_disj_foreign_stage1 par_disj_localFill
      parOpenCaps_disj_stage1 parOpenCaps_disj_otherParBodies
      parOwnCollar parForeignCollar hExact hCresc
  refine ⟨S2_r1, hW2, fun x => ?_⟩
  rcases x with ⟨l, j | j⟩
  · exact sub24_07C_to_cdxAstraV3BStagePaths hRout_hi (hClr l j).1
  · exact sub24_07C_to_cdxAstraV3BStagePaths hRout_hi (hClr l j).2

/-- Direct closure of untouched frozen `Poincare4DModern.Core.hP1A_v3` from ANY provider of
pre-built `.parallelTorus` height-1 gropes satisfying the `Sub24_07C` direct V3B hypotheses
(at any `R_out ∈ [1/4, 3/4]`, e.g. `1/2` or `3/4`). -/
theorem sub24_07D_hP1A_v3_of_direct_v3b_branch_provider
    (hProv :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∀ (outCaps : Sub24OutwardCaps Qv hLift)
          (probe : Sub24ForeignBaseProbe Qv hLift)
          {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
          (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
            V0Stage1ClearV3_ClosedLoc ε
              ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
                cdxUltra25B_angularReserveUnion Qv) S1 →
            Sub24ProtStage1HalfwayNeck Qv hLift S1 →
            ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
              ∃ (R_out : ℝ), (1 / 4 : ℝ) ≤ R_out ∧ R_out ≤ 3 / 4 ∧
                ∃ G_par : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
                    SmoothModelGrope4D (extra05E_sub25_parBdry x) 1,
                  (∀ x, (G_par x).bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening =
                    Set.range (extra05E_sub25_parBdry x).map) ∧
                  (∀ x, Sub24V3BStageClearAt (G_par x).stage R_out (v6StepDKbB Qv)) ∧
                  (∀ x i, ((G_par x).childA i).disc.doublePoints.Finite) ∧
                  (∀ x i, ((G_par x).childB i).disc.doublePoints.Finite) ∧
                  (∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childA i)) ∧
                  (∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childB i)) ∧
                  (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (G_par x).bodyCarrier) ∧
                  (∀ x, HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
                    ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)) ∧
                  (Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) =>
                    Disjoint (G_par x).bodyCarrier (G_par y).bodyCarrier) ∧
                  (∀ x l, x.1 ≠ l → Disjoint (G_par x).bodyCarrier (S1.T l).stage.toThickened.thickening) ∧
                  (∀ x, Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier) (s2bLocalFillGropeUnion S1)) ∧
                  (∀ x l, Disjoint (G_par x).openCapsCarrier (S1.T l).stage.toThickened.thickening) ∧
                  (∀ x y, x ≠ y → Disjoint (G_par x).openCapsCarrier (G_par y).bodyCarrier) ∧
                  (∀ x, Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
                    ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)) ∧
                  (∀ x l, x.1 ≠ l → Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
                    (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
                  (∀ x m, Disjoint (G_par x).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
                  (∀ x m, Disjoint (G_par x).bodyCarrier ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxAstraV3B_hP1A_v3_of_controlled_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway ⟨sep⟩
  obtain ⟨R_out, hRlo, hRhi, G_par, hSeam, hV3B, hFinA, hFinB, hGoodA, hGoodB, hBody, hBranch,
    hPw, hFor, hLoc, hOpenS1, hOpenOth, hOwn, hForC, hExact, hCresc⟩ :=
    hProv η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway sep
  exact sub24_07D_controlledInvariant_of_direct_v3b_branches (sep := sep) probe
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1 hRlo hRhi
    G_par hSeam hV3B hFinA hFinB hGoodA hGoodB hBody hBranch
    hPw hFor hLoc hOpenS1 hOpenOth hOwn hForC hExact hCresc

/-- **ENRICHED DIRECT BRANCH ENDPOINT (`sub24_07D_hP1A_v3_of_enriched_direct_v3b_branch_provider`)**:
Closes untouched frozen `Poincare4DModern.Core.hP1A_v3` via `SwRootWire_04` (giving
`SwM1DonorSepExtra sep` for free!) from ANY provider of pre-built `.parallelTorus` height-1 gropes
satisfying `Sub24_07C`'s direct V3B hypotheses at any `R_out ∈ [1/4, 3/4]`. -/
theorem sub24_07D_hP1A_v3_of_enriched_direct_v3b_branch_provider
    (hProv :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∀ (outCaps : Sub24OutwardCaps Qv hLift)
          (probe : Sub24ForeignBaseProbe Qv hLift)
          {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
          (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
            V0Stage1ClearV3_ClosedLoc ε
              ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
                cdxUltra25B_angularReserveUnion Qv) S1 →
            Sub24ProtStage1HalfwayNeck Qv hLift S1 →
            SwM1DonorSepExtra sep →
            ∃ (R_out : ℝ), (1 / 4 : ℝ) ≤ R_out ∧ R_out ≤ 3 / 4 ∧
              ∃ G_par : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
                  SmoothModelGrope4D (extra05E_sub25_parBdry x) 1,
                (∀ x, (G_par x).bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening =
                  Set.range (extra05E_sub25_parBdry x).map) ∧
                (∀ x, Sub24V3BStageClearAt (G_par x).stage R_out (v6StepDKbB Qv)) ∧
                (∀ x i, ((G_par x).childA i).disc.doublePoints.Finite) ∧
                (∀ x i, ((G_par x).childB i).disc.doublePoints.Finite) ∧
                (∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childA i)) ∧
                (∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childB i)) ∧
                (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (G_par x).bodyCarrier) ∧
                (∀ x, HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
                  ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)) ∧
                (Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) =>
                  Disjoint (G_par x).bodyCarrier (G_par y).bodyCarrier) ∧
                (∀ x l, x.1 ≠ l → Disjoint (G_par x).bodyCarrier (S1.T l).stage.toThickened.thickening) ∧
                (∀ x, Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier) (s2bLocalFillGropeUnion S1)) ∧
                (∀ x l, Disjoint (G_par x).openCapsCarrier (S1.T l).stage.toThickened.thickening) ∧
                (∀ x y, x ≠ y → Disjoint (G_par x).openCapsCarrier (G_par y).bodyCarrier) ∧
                (∀ x, Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
                  ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)) ∧
                (∀ x l, x.1 ≠ l → Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
                  (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
                (∀ x m, Disjoint (G_par x).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
                (∀ x m, Disjoint (G_par x).bodyCarrier ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swRootWire_hP1A_v3_of_enriched_v3b_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalfway hExtra
  obtain ⟨R_out, hRlo, hRhi, G_par, hSeam, hV3B, hFinA, hFinB, hGoodA, hGoodB, hBody, hBranch,
    hPw, hFor, hLoc, hOpenS1, hOpenOth, hOwn, hForC, hExact, hCresc⟩ :=
    hProv η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalfway hExtra
  exact sub24_07D_controlledInvariant_of_direct_v3b_branches (sep := sep) probe
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1 hRlo hRhi
    G_par hSeam hV3B hFinA hFinB hGoodA hGoodB hBody hBranch
    hPw hFor hLoc hOpenS1 hOpenOth hOwn hForC hExact hCresc

#print axioms sub24_07D_controlledInvariant_of_direct_v3b_branches
#print axioms sub24_07D_hP1A_v3_of_direct_v3b_branch_provider
#print axioms sub24_07D_hP1A_v3_of_enriched_direct_v3b_branch_provider

end Poincare4DModern.Core
