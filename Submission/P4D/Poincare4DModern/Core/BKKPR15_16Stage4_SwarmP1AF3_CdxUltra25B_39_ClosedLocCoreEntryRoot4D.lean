import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Start from the already constructed NoPar separation at the actual
closed-local-fill Stage-1 witness. Restore and repair only one chosen
separation, then use the guard-free carrier core-entry assembly.
Neither an arbitrary prescribed NoPar output nor literal child
envelope metadata is required by the new restoration leaf. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The restoration choice receives mere existence of the legal NoPar
output and the actual closed-local-fill stage data. It may choose the
base, the parallel separation, and the repair jointly. -/
def CdxUltra25BClosedLocRestoreChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1) →
        ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
          Ready η_fill Qv hLift oc S1 sep

theorem cdxUltra25B_closedLocRestoreChoice_of_stageAware
    {Ready : CdxUltra25BSepPredicate}
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice Ready) :
    CdxUltra25BClosedLocRestoreChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hNoPar
  obtain ⟨np⟩ := hNoPar
  exact hChoice η_fill Qv hLift hFull oc probe hε hεA S1 hClear.1
    (hRestore η_fill Qv hLift hFull oc S1 np)

/-- Reuse the unconditional closed-local-fill NoPar construction;
the returning function requires only one restored selected sep. -/
theorem cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore
    {Ready : CdxUltra25BSepPredicate}
    (hChoice : CdxUltra25BClosedLocRestoreChoice Ready) :
    CdxUltra25BSub24ClosedLocWithChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ :=
    cdx24_sub24_v3_closedLoc_noPar_uncond η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  exact hChoice η_fill Qv hLift hFull oc probe hε hεA S1
    (v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear)
    (build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc)

/-- Any V3 resolver on selected sep also works at the closed-local-fill
stage; the latter contains the complete original clearance. -/
theorem cdxUltra25B_sub25ClosedLoc_on_of_V3_on
    {Ready : CdxUltra25BSepPredicate}
    (h25 : CdxUltra25BSub25V3OnChoice Ready) :
    CdxUltra25BSub25ClosedLocOnChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  exact h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClear.1 sep hReady

/-- A single joint selected core-entry choice at the actual restore
seam gives the exact frozen invariant on the closed-local-fill route. -/
theorem cdxUltra25B_sub2ClosedLoc_of_joint_restore_coreEntry
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    (cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore hChoice)
    (cdxUltra25B_sub25ClosedLoc_on_of_V3_on cdxUltra25B_sub25V3_on_noPunctures_or_coreEntry)

theorem cdxUltra25B_hP1A_v3_of_joint_restore_coreEntry
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_joint_restore_coreEntry hChoice)

/-- Separate the remaining restore-and-B-repair choice from the
individual ChildA and ChildB geometries. There is no additional
selected-limit clearance requirement, and the no-puncture branch
consumes neither child. -/
theorem cdxUltra25B_sub2ClosedLoc_of_joint_restore_caseA_coreEntry
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    (cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore hChoice)
    (cdxUltra25B_sub25ClosedLoc_on_of_V3_on (cdxUltra25B_sub25V3_on_caseA_coreEntryLeaves hA hB))

theorem cdxUltra25B_hP1A_v3_of_joint_restore_caseA_coreEntry
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_joint_restore_caseA_coreEntry hChoice hA hB)

/-- The new restoration choice is genuinely weaker than requiring the
earlier all-Case-A condition on every prescribed NoPar witness. -/
theorem cdxUltra25B_joint_restore_caseA_of_restore_choice
    (h : CdxUltra25BRestoreWithChoice CdxUltra25BSelectedCaseAPred) :
    CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hNoPar
  obtain ⟨np⟩ := hNoPar
  obtain ⟨sep,hSel⟩ := h η_fill Qv hLift hFull oc S1 np
  exact ⟨sep,Or.inr hSel⟩

theorem cdxUltra25B_hP1A_v3_of_restore_componentFactory_coreEntry
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hComponents : CdxUltra25BOverlapComponentFactory)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_joint_restore_caseA_coreEntry
    (cdxUltra25B_joint_restore_caseA_of_restore_choice
      (cdxUltra25B_restoreChoice_caseA_of_components
        (cdxUltra25B_restore_components_of_ordinary hRestore hComponents))) hA hB

/-- The sharper component predicate uses the fixed outer-framing control
and actual seam-connected allowed region of module 34. -/
def CdxUltra25BSeamComponentPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    ∀ j : CdxUltra25BSeamComponent sep,
      CdxUltra25BSeamCluster sep (CdxUltra25BSeamComponent sep)
        (cdxUltra25B_seamComponent sep) j

theorem cdxUltra25B_stageAware_caseA_of_seamComponents
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BSeamComponentPred) :
    CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep,hReady⟩ := hChoice η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  obtain ⟨C,hCol,hSmall,hOpen,hCore,hInj,hIO⟩ :=
    (cdxUltra25B_seamOverlap_components_iff sep).mpr hReady
  obtain ⟨sep',_,G,Sel,hSel⟩ := cdxUltra25B_exists_caseA_relative_B
    sep C hCol hSmall hOpen hCore hFull hInj hIO
  exact ⟨sep',Or.inr ⟨G,Sel,fun p => hSel p.1 p.2⟩⟩

theorem cdxUltra25B_sub2V3_of_seamComponents_coreEntry
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BSeamComponentPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_stageAware_caseA_coreEntryLeaves h24
    (cdxUltra25B_stageAware_caseA_of_seamComponents hChoice) hA hB

theorem cdxUltra25B_joint_restore_caseA_of_seamComponents
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred) :
    CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hNoPar
  obtain ⟨sep,hReady⟩ := hChoice η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
  obtain ⟨C,hCol,hSmall,hOpen,hCore,hInj,hIO⟩ :=
    (cdxUltra25B_seamOverlap_components_iff sep).mpr hReady
  obtain ⟨sep',_,G,Sel,hSel⟩ := cdxUltra25B_exists_caseA_relative_B
    sep C hCol hSmall hOpen hCore hFull hInj hIO
  exact ⟨sep',Or.inr ⟨G,Sel,fun p => hSel p.1 p.2⟩⟩

theorem cdxUltra25B_hP1A_v3_of_joint_restore_seamComponents_coreEntry
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_joint_restore_caseA_coreEntry
    (cdxUltra25B_joint_restore_caseA_of_seamComponents hChoice) hA hB

/-- The final component predicate removes even strict-inner pockets
whose closure does not contain the entire prescribed half-seam. -/
def CdxUltra25BVisibleComponentPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    ∀ j : CdxUltra25BVisibleComponent sep,
      CdxUltra25BVisibleCluster sep (CdxUltra25BVisibleComponent sep)
        (cdxUltra25B_visibleComponent sep) j

theorem cdxUltra25B_sub2V3_of_visibleComponents_coreEntry
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BVisibleComponentPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  apply cdxUltra25B_sub2V3_of_seamComponents_coreEntry h24 ?_ hA hB
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep,hReady⟩ := hChoice η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  exact ⟨sep,(cdxUltra25B_seamOverlap_components_iff sep).mp
    ((cdxUltra25B_visibleOverlap_components_iff sep).mpr hReady)⟩

theorem cdxUltra25B_hP1A_v3_of_joint_restore_visibleComponents_coreEntry
    (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred)
    (hA : CdxUltra25BCaseACoreEntryLeaf false)
    (hB : CdxUltra25BCaseACoreEntryLeaf true) :
    Poincare4DModern.Core.hP1A_v3 := by
  apply cdxUltra25B_hP1A_v3_of_joint_restore_seamComponents_coreEntry ?_ hA hB
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hNoPar
  obtain ⟨sep,hReady⟩ := hChoice η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
  exact ⟨sep,(cdxUltra25B_seamOverlap_components_iff sep).mp
    ((cdxUltra25B_visibleOverlap_components_iff sep).mpr hReady)⟩

#print axioms CdxUltra25BClosedLocRestoreChoice
#print axioms cdxUltra25B_closedLocRestoreChoice_of_stageAware
#print axioms cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore
#print axioms cdxUltra25B_sub25ClosedLoc_on_of_V3_on
#print axioms cdxUltra25B_sub2ClosedLoc_of_joint_restore_coreEntry
#print axioms cdxUltra25B_hP1A_v3_of_joint_restore_coreEntry
#print axioms cdxUltra25B_sub2ClosedLoc_of_joint_restore_caseA_coreEntry
#print axioms cdxUltra25B_hP1A_v3_of_joint_restore_caseA_coreEntry
#print axioms cdxUltra25B_joint_restore_caseA_of_restore_choice
#print axioms cdxUltra25B_hP1A_v3_of_restore_componentFactory_coreEntry
#print axioms CdxUltra25BSeamComponentPred
#print axioms cdxUltra25B_stageAware_caseA_of_seamComponents
#print axioms cdxUltra25B_sub2V3_of_seamComponents_coreEntry
#print axioms cdxUltra25B_joint_restore_caseA_of_seamComponents
#print axioms cdxUltra25B_hP1A_v3_of_joint_restore_seamComponents_coreEntry
#print axioms CdxUltra25BVisibleComponentPred
#print axioms cdxUltra25B_sub2V3_of_visibleComponents_coreEntry
#print axioms cdxUltra25B_hP1A_v3_of_joint_restore_visibleComponents_coreEntry
end Poincare4DModern.Core
