import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The post-separation choice may use the actual Stage-1 clearance
hypotheses, without having to solve geometries with arbitrary Stage-1
inputs. A choice of zero punctures bypasses both child leaves. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def CdxUltra25BStageAwarePostSeparationChoice (Ready : CdxUltra25BSepPredicate) : Prop :=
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
        V0Stage1ClearV3 ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) →
        ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
          Ready η_fill Qv hLift oc S1 sep

/-- The earlier stage-independent repair is sufficient but not required. -/
theorem cdxUltra25B_stageAware_of_postSeparation
    {Ready : CdxUltra25BSepPredicate} (h : CdxUltra25BPostSeparationChoice Ready) :
    CdxUltra25BStageAwarePostSeparationChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  exact h η_fill Qv hLift hFull oc S1 hSep

theorem cdxUltra25B_sub24_choice_of_stageAware_postSeparation
    {Ready : CdxUltra25BSepPredicate}
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice Ready) :
    CdxUltra25BSub24V3WithChoice Ready := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η_fill Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  exact hChoice η_fill Qv hLift hFull oc probe hε hεA S1
    (v0Stage1ClearV3_mono_Z subset_union_left hClear)
    (build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc)

section NoPunctures
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

def CdxUltra25BSelectedNoPunctures
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G),
    ∀ x, Sel.P x = ∅

/-- Collective injectivity of all initial caps is a sufficient
criterion for this no-child route, but it is not required. -/
theorem cdxUltra25B_selectedNoPunctures_of_joint_inj
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hInj : Function.Injective (fun p :
      SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (extra05E_sub25_initCap sep p.1).disc.core p.2)) :
    CdxUltra25BSelectedNoPunctures sep := by
  obtain ⟨G,hG⟩ := cdxUltra25_initial_generic_of_joint_inj hInj
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic G
  refine ⟨G,Sel,fun x => Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro u hu
  have hEq := Sel.partner_hit x ⟨u,hu⟩
  rw [hG] at hEq
  exact Sel.partner_ne x ⟨u,hu⟩ (hInj (a₁ := (x,u)) (a₂ := Sel.partner x ⟨u,hu⟩) hEq)

end NoPunctures

def CdxUltra25BNoPuncturesOrLiteralChildrenPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    CdxUltra25BSelectedNoPunctures sep ∨ CdxUltra25BSelectedLiteralChildren sep

theorem cdxUltra25B_sub25V3_on_noPunctures_or_literalChildren :
    CdxUltra25BSub25V3OnChoice CdxUltra25BNoPuncturesOrLiteralChildrenPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hReady
  rcases hReady with ⟨G,Sel,hEmpty⟩ | hLit
  · exact cdxUltra25_round1_of_no_punctures hFull probe hClear.1 Sel hEmpty hClear.2.1
  · exact cdxUltra25B_sub25V3_on_selectedLiteralChildren η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep hLit

/-- Once a legal separated witness exists, the stage-aware choice may
return a different legal witness together with its entire selected
geometry. In a no-puncture case no child geometry is needed at all. -/
theorem cdxUltra25B_sub2V3_of_stageAware_noPunctures_or_literalChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrLiteralChildrenPred) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_chosen_sep
    (cdxUltra25B_sub24_choice_of_stageAware_postSeparation h24 hChoice)
    cdxUltra25B_sub25V3_on_noPunctures_or_literalChildren

theorem cdxUltra25B_hP1A_v3_of_stageAware_noPunctures_or_literalChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrLiteralChildrenPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_stageAware_noPunctures_or_literalChildren h24 hChoice)

def CdxUltra25BNoPuncturesOrGuardedCaseAPred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    CdxUltra25BSelectedNoPunctures sep ∨ CdxUltra25BGuardedCaseA sep

/-- Split the joint stage-aware choice into the selected body
construction and two independent concrete child leaves, retaining the
no-puncture bypass. -/
theorem cdxUltra25B_stageAware_literalChildren_of_guardedCaseA
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrGuardedCaseAPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrLiteralChildrenPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep,hReady⟩ := hChoice η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep
  refine ⟨sep,?_⟩
  rcases hReady with hEmpty | hCaseA
  · exact Or.inl hEmpty
  · exact Or.inr (cdxUltra25B_literalChildren_of_guardedCaseA hA hB hFull probe hε hεA hClear hCaseA)

theorem cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrGuardedCaseAPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2V3_of_stageAware_noPunctures_or_literalChildren h24
    (cdxUltra25B_stageAware_literalChildren_of_guardedCaseA hChoice hA hB)

theorem cdxUltra25B_hP1A_v3_of_stageAware_guardedCaseA_literalChildren
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrGuardedCaseAPred)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    Poincare4DModern.Core.hP1A_v3 :=
  Sub32Asm.sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren h24 hChoice hA hB)

#print axioms CdxUltra25BStageAwarePostSeparationChoice
#print axioms cdxUltra25B_stageAware_of_postSeparation
#print axioms cdxUltra25B_sub24_choice_of_stageAware_postSeparation
#print axioms CdxUltra25BSelectedNoPunctures
#print axioms cdxUltra25B_selectedNoPunctures_of_joint_inj
#print axioms CdxUltra25BNoPuncturesOrLiteralChildrenPred
#print axioms cdxUltra25B_sub25V3_on_noPunctures_or_literalChildren
#print axioms cdxUltra25B_sub2V3_of_stageAware_noPunctures_or_literalChildren
#print axioms cdxUltra25B_hP1A_v3_of_stageAware_noPunctures_or_literalChildren
#print axioms CdxUltra25BNoPuncturesOrGuardedCaseAPred
#print axioms cdxUltra25B_stageAware_literalChildren_of_guardedCaseA
#print axioms cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren
#print axioms cdxUltra25B_hP1A_v3_of_stageAware_guardedCaseA_literalChildren
end Poincare4DModern.Core
