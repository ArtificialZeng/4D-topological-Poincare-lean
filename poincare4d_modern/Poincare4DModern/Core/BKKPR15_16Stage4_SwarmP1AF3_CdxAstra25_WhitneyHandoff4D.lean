import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D

/-! Two ways of using the geometry on the separator chosen by Sub2.4:
carry out relative Whitney moves on its parallel caps, or use its clean
base meridians. The child data belong to a single subsequently selected body. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def CdxAstra25WhitneyOrCleanMeridians : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    Nonempty (CdxAstra25RelativeWhitneyData sep) ∨ CdxAstra25CleanMeridians sep

/-- A repair can use the particular native pairings and slab fillings
available to the Sub2.4 constructor. -/
theorem cdxAstra25_sub2_of_chosen_whitney_or_clean_meridians
    (h24 : CdxUltra25BSub24V3WithChoice CdxAstra25WhitneyOrCleanMeridians)
    (hChildren : CdxAstra25SelectedLocalTaperMeridians) :
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  apply cdxAstra25_sub2V3_of_clean_choice_local_taper_meridians _ hChildren
  intro η M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z,hCl,hW,hC,build⟩ := h24 η Qv hLift hFull oc probe
  refine ⟨Z,hCl,hW,hC,?_⟩
  intro ε hε hεA S1 hClear F pair Zsl hZcl hZdisj hDisc
  obtain ⟨sep,hReady⟩ := build hε hεA S1 hClear pair Zsl hZcl hZdisj hDisc
  change Nonempty (CdxAstra25RelativeWhitneyData sep) ∨ CdxAstra25CleanMeridians sep at hReady
  rcases hReady with hD | hClean
  · obtain ⟨R,_,_,_,hi⟩ := cdxAstra25_fresh_separator_of_relative_whitney sep hFull hD.some
    exact ⟨R,Or.inl hi⟩
  · exact ⟨sep,Or.inr hClean⟩

/-- At a fixed closed-local stage, a separator already exists. A
clean-meridian repair is needed only if the separator has a B coincidence. -/
theorem cdxAstra25_stageAwareCaseA_of_clean_meridian_repair
    (repair : CdxAstra25CleanSeparatorRepair) : V0D03StageAwareCaseAChoice_ClosedLoc := by
  intro η M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hSep
  obtain ⟨sep⟩ := hSep
  by_cases hi : CdxUltra25BInitialBCores sep
  · exact ⟨sep,cdxUltra25B_selectedCaseA_of_initialBCores hFull hi⟩
  · obtain ⟨R,hR⟩ := repair η Qv hLift hFull oc probe hε hεA S1 hClear.1 sep hi
    obtain ⟨C,hCol,hSmall,hOpen,hCore,hInj,hIO⟩ :=
      caseASep_innerCandidateGeom_of_clean_MB1 R hFull hClear.1.1 hR.innerB_inj
        hR.innerB_disj_innerA hR.innerB_disj_outerB hR.innerA_disj_outerB
    obtain ⟨R',_,G,Sel,hSel⟩ :=
      cdxUltra25B_exists_caseA_relative_B R C hCol hSmall hOpen hCore hFull hInj hIO
    exact ⟨R',G,Sel,fun p => hSel p.1 p.2⟩

#print axioms CdxAstra25WhitneyOrCleanMeridians
#print axioms cdxAstra25_sub2_of_chosen_whitney_or_clean_meridians
#print axioms cdxAstra25_stageAwareCaseA_of_clean_meridian_repair
end Poincare4DModern.Core
