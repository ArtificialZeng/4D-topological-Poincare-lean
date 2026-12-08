import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D

/-! A separation driver may choose clean meridians on the actual Stage 1 input. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The four strict-inner meridian conditions used by the Case A pushoff. -/
structure CdxAstra25CleanMeridians
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop where
  innerB_inj : ∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
    (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v)
  innerB_disj_innerA : ∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
    (sep.M_B1 k).disc.core u ≠ (sep.M_A1 l).disc.core v
  innerB_disj_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
    (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})
  innerA_disj_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
    (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})

/-- Either the chosen parallel B cores are already jointly injective, or the
base meridians of the chosen separator meet the four geometric conditions. -/
def CdxAstra25CleanChoicePred : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    CdxUltra25BInitialBCores sep ∨ CdxAstra25CleanMeridians sep

theorem cdxAstra25_sub24_selected_of_clean_choice
    (hChoice : CdxUltra25BSub24V3WithChoice CdxAstra25CleanChoicePred) :
    CdxUltra25BSub24V3WithChoice CdxUltra25BSelectedCaseAPred := by
  intro η M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := hChoice η Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  obtain ⟨sep,hGood | clean⟩ := build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc
  · exact ⟨sep,cdxUltra25B_selectedCaseA_of_initialBCores hFull hGood⟩
  · obtain ⟨C,hCol,hSmall,hOpen,hCore,hInj,hIO⟩ :=
      caseASep_innerCandidateGeom_of_clean_MB1 sep hFull hClear.1 clean.innerB_inj
        clean.innerB_disj_innerA clean.innerB_disj_outerB clean.innerA_disj_outerB
    obtain ⟨sep',_,G,Sel,hSel⟩ :=
      cdxUltra25B_exists_caseA_relative_B sep C hCol hSmall hOpen hCore hFull hInj hIO
    exact ⟨sep',G,Sel,fun p => hSel p.1 p.2⟩

/-- Given a legal separator whose parallel B cores have a collision, choose
clean base meridians on a legal separator for the same prepared input. -/
def CdxAstra25CleanSeparatorRepair : Prop :=
  ∀ (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∀ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3 ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2 η Qv hLift oc S1,
          ¬ CdxUltra25BInitialBCores sep →
          ∃ sep' : Extra05Round1SeparatedCapsV2 η Qv hLift oc S1, CdxAstra25CleanMeridians sep'

theorem cdxAstra25_sub24_clean_choice_of_repair
    (h24 : V0Sub2_4_Round1CapSeparation_V3) (hRepair : CdxAstra25CleanSeparatorRepair) :
    CdxUltra25BSub24V3WithChoice CdxAstra25CleanChoicePred := by
  intro η M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  obtain ⟨sep⟩ := build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc
  by_cases hGood : CdxUltra25BInitialBCores sep
  · exact ⟨sep,Or.inl hGood⟩
  · obtain ⟨sep',hClean⟩ := hRepair η Qv hLift hFull oc probe hε hεA S1
      (v0Stage1ClearV3_mono_Z subset_union_left hClear) sep hGood
    exact ⟨sep',Or.inr hClean⟩

/-- The taper and ChildB fields are needed only on selected inputs with an
initial coincidence. The separator can be chosen using the Sub2.4 slab data. -/
theorem cdxAstra25_sub2V3_of_clean_choice_local_taper_meridians
    (hChoice : CdxUltra25BSub24V3WithChoice CdxAstra25CleanChoicePred)
    (hChildren : CdxAstra25SelectedLocalTaperMeridians) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  apply cdxUltra25B_sub2V3_of_chosen_sep (cdxAstra25_sub24_selected_of_clean_choice hChoice)
  intro η M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep hCase
  by_cases hinj : Function.Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
      (s2bInitCap sep p.1).disc.core p.2)
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hinj
  · obtain ⟨G,Sel,D,⟨Spec⟩,hB⟩ := hChildren η Qv hLift hFull oc probe hε hεA S1 hClear sep hCase hinj
    exact cdxAstra25_round1_of_local_taper_and_direct_meridians hFull probe hε hεA hClear.1 D Spec hB

theorem cdxAstra25_sub2V3_of_clean_repair_local_taper_meridians
    (h24 : V0Sub2_4_Round1CapSeparation_V3) (hRepair : CdxAstra25CleanSeparatorRepair)
    (hChildren : CdxAstra25SelectedLocalTaperMeridians) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxAstra25_sub2V3_of_clean_choice_local_taper_meridians
    (cdxAstra25_sub24_clean_choice_of_repair h24 hRepair) hChildren

#print axioms CdxAstra25CleanMeridians
#print axioms CdxAstra25CleanChoicePred
#print axioms CdxAstra25CleanSeparatorRepair
#print axioms cdxAstra25_sub24_selected_of_clean_choice
#print axioms cdxAstra25_sub24_clean_choice_of_repair
#print axioms cdxAstra25_sub2V3_of_clean_choice_local_taper_meridians
#print axioms cdxAstra25_sub2V3_of_clean_repair_local_taper_meridians
end Poincare4DModern.Core
