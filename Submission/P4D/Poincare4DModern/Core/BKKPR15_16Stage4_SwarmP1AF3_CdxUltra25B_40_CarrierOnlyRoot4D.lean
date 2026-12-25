import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Guard-free carrier-only endgame. The wide body on a selected
Case-A family exists with the frozen V3 Stage-1 assumptions. Its two
child families need only pointwise core and compatible entry clearance;
neither the literal parent-containment field nor meridian envelope
metadata enters the final handoff. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- On one actual wide body, the core-entry criterion is equivalent to
the complete carrier-only child data. In the reverse direction the
open framing fields already give both the open core and every outer
framed entry, so no loss of witness information occurs. -/
theorem cdxUltra25B_wide_direct_iff_coreEntry (B : CdxUltra25WideBodyData GN) :
    Nonempty (CdxUltra25WideDirectCaps B) ↔
    (∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j)) ∧
    (∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)) := by
  constructor
  · rintro ⟨D⟩
    have hMake (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C : SmoothCap4D b) (hFin : C.disc.doublePoints.Finite)
        (hGood : CdxUltra25TopCapGood (sep := sep) C)
        (hBody : ∀ y, Disjoint (C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch y).bodyEnv)
        (hStage : ∀ l, Disjoint (C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (S1.T l).stage.toThickened.thickening)
        (hLoc : Disjoint (C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (s2bLocalFillGropeUnion S1))
        (hOwn : Disjoint (C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
        (hForeign : ∀ l, l ≠ x.1 → Disjoint (C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (Set.range (Qv.Q.S.outerCollar l).collarMap)) :
        CdxUltra25WideCoreEntryCap B x b := by
      have hDisj : Disjoint (C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          (cdxUltra25_directChildCarrierObs B x) :=
        (((disjoint_iUnion_right.mpr hBody).union_right (disjoint_iUnion_right.mpr hStage)).union_right hLoc).union_right hOwn |>.union_right
          (disjoint_iUnion_right.mpr fun l => hForeign l.1 l.2)
      refine ⟨C,hFin,hGood,hDisj.mono_left ?_,1/2,by norm_num,by norm_num,hDisj.mono_left ?_⟩
      · rintro _ ⟨u,hu,rfl⟩
        exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩
      · exact Set.image_mono (by exact fun p hp => hp.2)
    exact ⟨fun x j => hMake x (D.CA x j) (D.hFinA x j) (D.hGoodA x j)
        (D.hOpenA_body x j) (D.hOpenA_stage1 x j) (D.hOpenA_loc x j)
        (D.hOpenA_ownCol x j) (D.hOpenA_forCol x j),
      fun x j => hMake x (D.CB x j) (D.hFinB x j) (D.hGoodB x j)
        (D.hOpenB_body x j) (D.hOpenB_stage1 x j) (D.hOpenB_loc x j)
        (D.hOpenB_ownCol x j) (D.hOpenB_forCol x j)⟩
  · rintro ⟨hA,hB⟩
    exact cdxUltra25_directCaps_of_coreEntry B hA hB

end Pointwise

section Global
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

/-- The stage-aware choice can return ONE actual wide geometry with its
children; it does not need to fill children of every possible wide body. -/
def CdxUltra25BNoPuncturesOrCoreEntry
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  CdxUltra25BSelectedNoPunctures sep ∨ CdxUltra25JointWideCoreEntry sep

end Global

def CdxUltra25BNoPuncturesOrCoreEntryPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => CdxUltra25BNoPuncturesOrCoreEntry sep

def CdxUltra25BNoPuncturesOrCaseAPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    CdxUltra25BSelectedNoPunctures sep ∨ CdxUltra25BSelectedCaseA sep

theorem cdxUltra25B_sub25V3_on_noPunctures_or_coreEntry :
    CdxUltra25BSub25V3OnChoice CdxUltra25BNoPuncturesOrCoreEntryPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  rcases hReady with ⟨G,Sel,hEmpty⟩ | ⟨G,Sel,ρ,V,W,GN,B,hA,hB⟩
  · exact cdxUltra25_round1_of_no_punctures hFull probe hClear.1 Sel hEmpty hClear.2.1
  · exact cdxUltra25_round1_of_wide_coreEntry probe hClear.1 B hA hB

theorem cdxUltra25B_sub2V3_of_stageAware_coreEntry
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrCoreEntryPred) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep
    (cdxUltra25B_sub24_choice_of_stageAware_postSeparation h24 hChoice)
    cdxUltra25B_sub25V3_on_noPunctures_or_coreEntry

theorem cdxUltra25B_hP1A_v3_of_stageAware_coreEntry
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrCoreEntryPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_stageAware_coreEntry h24 hChoice)

/-- Separate sufficient local providers on actual Case-A wide data.
The body is constructed without the selected compact-limit guard.
This deliberately does not ask for construction of literal envelope
metadata on the caps. -/
def CdxUltra25BCaseACoreEntryLeaf (isB : Bool) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
          (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
          ∀ (ρ : Qv.Q.S.κ → ℝ)
            (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
            (W : CdxUltra25WideGlobalPlan Sel V ρ)
            (GN : CdxUltra25WideGluedNeckAndOuterData W)
            (B : CdxUltra25WideBodyData GN)
            (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g),
            if isB then CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)
            else CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j)

theorem cdxUltra25B_sub25V3_on_caseA_coreEntryLeaves
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    CdxUltra25BSub25V3OnChoice CdxUltra25BNoPuncturesOrCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  rcases hReady with ⟨G,Sel,hEmpty⟩ | ⟨G,Sel,hCaseA⟩
  · exact cdxUltra25_round1_of_no_punctures hFull probe hClear.1 Sel hEmpty hClear.2.1
  · obtain ⟨ρ,_,_,_,V,W,GN,⟨B⟩⟩ := cdxUltra25_exists_wideBody_from_caseA Qv hLift hFull
      subset_union_right oc S1 hClear sep G Sel hCaseA
    exact cdxUltra25_round1_of_wide_coreEntry probe hClear.1 B
      (fun x j => hA η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep G Sel hCaseA ρ V W GN B x j)
      (fun x j => hB η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep G Sel hCaseA ρ V W GN B x j)

theorem cdxUltra25B_sub2V3_of_stageAware_caseA_coreEntryLeaves
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrCaseAPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep
    (cdxUltra25B_sub24_choice_of_stageAware_postSeparation h24 hChoice)
    (cdxUltra25B_sub25V3_on_caseA_coreEntryLeaves hA hB)

theorem cdxUltra25B_hP1A_v3_of_stageAware_caseA_coreEntryLeaves
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrCaseAPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_stageAware_caseA_coreEntryLeaves h24 hChoice hA hB)

#print axioms cdxUltra25B_wide_direct_iff_coreEntry
#print axioms CdxUltra25BNoPuncturesOrCoreEntry
#print axioms CdxUltra25BNoPuncturesOrCoreEntryPred
#print axioms CdxUltra25BNoPuncturesOrCaseAPred
#print axioms cdxUltra25B_sub25V3_on_noPunctures_or_coreEntry
#print axioms cdxUltra25B_sub2V3_of_stageAware_coreEntry
#print axioms cdxUltra25B_hP1A_v3_of_stageAware_coreEntry
#print axioms CdxUltra25BCaseACoreEntryLeaf
#print axioms cdxUltra25B_sub25V3_on_caseA_coreEntryLeaves
#print axioms cdxUltra25B_sub2V3_of_stageAware_caseA_coreEntryLeaves
#print axioms cdxUltra25B_hP1A_v3_of_stageAware_caseA_coreEntryLeaves

end Poincare4DModern.Core
