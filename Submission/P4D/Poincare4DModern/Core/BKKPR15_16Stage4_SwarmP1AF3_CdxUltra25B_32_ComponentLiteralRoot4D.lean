import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_12_ExactV3Bridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Combine the componentwise inner B construction and the two
literal child leaves at the actual closed-local-fill Stage-1 root. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def CdxUltra25BComponentReady : CdxUltra25BSepPredicate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    ∀ j : CdxUltra25BBComponent sep,
      CdxUltra25BClusterCandidate sep (CdxUltra25BBComponent sep)
        (cdxUltra25B_component sep) j

/-- Only one restored witness needs the componentwise inner-half
geometry. No universally prescribed separated witness is imposed. -/
theorem cdxUltra25B_restoreChoice_caseA_of_components
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BComponentReady) :
    CdxUltra25BRestoreWithChoice CdxUltra25BSelectedCaseAPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 noPar
  obtain ⟨sep,hReady⟩ := hRestore η_fill Qv hLift hFull oc S1 noPar
  obtain ⟨C,hCol,hSmall,hOpen,hCore,hInj,hIO⟩ :=
    (cdxUltra25B_overlap_components_iff sep).mpr hReady
  obtain ⟨sep',_,G,Sel,hSel⟩ := cdxUltra25B_exists_caseA_relative_B
    sep C hCol hSmall hOpen hCore hFull hInj hIO
  exact ⟨sep',G,Sel,fun p => hSel p.1 p.2⟩

/-- Closed-local-fill root: the body is the selected literal body,
and its two concrete child leaves are independent. -/
theorem cdxUltra25B_sub2ClosedLoc_of_restore_components_literalChildren
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BComponentReady)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  cdxUltra25B_sub2ClosedLoc_of_chosen_sep
    (cdxUltra25B_sub24ClosedLoc_of_restore_choice
      (cdxUltra25B_restoreChoice_caseA_of_components hRestore))
    (cdxUltra25B_sub25ClosedLoc_on_selectedCaseA_literalChildren hA hB)

theorem cdxUltra25B_hP1A_v3_of_restore_components_literalChildren
    (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BComponentReady)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_sub2ClosedLoc
    (cdxUltra25B_sub2ClosedLoc_of_restore_components_literalChildren hRestore hA hB)

/-- The ordinary exact restoration premise in Frontier V13 suffices
to start the componentwise repair. The latter may select a different
legal separated witness. -/
theorem cdxUltra25B_restore_components_of_ordinary
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hComponents : CdxUltra25BOverlapComponentFactory) :
    CdxUltra25BRestoreWithChoice CdxUltra25BComponentReady := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 noPar
  exact hComponents η_fill Qv hLift hFull oc S1
    (hRestore η_fill Qv hLift hFull oc S1 noPar)

theorem cdxUltra25B_hP1A_v3_of_restore_componentFactory_literalChildren
    (hRestore : Cdx24RestoreSeparatedCaps)
    (hComponents : CdxUltra25BOverlapComponentFactory)
    (hA : CdxUltra25BSelectedLiteralChildAFactory)
    (hB : CdxUltra25BSelectedLiteralChildBFactory) :
    Poincare4DModern.Core.hP1A_v3 :=
  cdxUltra25B_hP1A_v3_of_restore_components_literalChildren
    (cdxUltra25B_restore_components_of_ordinary hRestore hComponents) hA hB

#print axioms CdxUltra25BComponentReady
#print axioms cdxUltra25B_restoreChoice_caseA_of_components
#print axioms cdxUltra25B_sub2ClosedLoc_of_restore_components_literalChildren
#print axioms cdxUltra25B_hP1A_v3_of_restore_components_literalChildren
#print axioms cdxUltra25B_restore_components_of_ordinary
#print axioms cdxUltra25B_hP1A_v3_of_restore_componentFactory_literalChildren
end Poincare4DModern.Core
