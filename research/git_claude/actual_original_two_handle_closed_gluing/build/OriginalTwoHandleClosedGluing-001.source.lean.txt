import ClosedGluing

/-!
# CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING: the FULL original-data successor

Proves the frozen `Poincare4D.ActualTwoHandleClosedGluingNext.originalTwoHandleClosedGluingTarget` (target `0e8370cb`).

- **ONE call** of the proved `originalTwoHandleOverlapTarget_holds` (`5ae5ce1db`), with no replay. Its SAME telescope
  and EVERY witness are kept: `C₂`/`C₃`/`H₂`/`B₃`/`L`/`Θ₂`/`Θ₃`. At each meeting, under the explicit N5, so are
  the package, `a₂`/`a₃`/`Q`, `Nb`, `pb`, the old lower footprint, `hΘ2f`, `Dtwo`, the whole-cell top level `hTop`,
  the incidence `hInc` and the final incidence.
- **The new output** is `closedWholeCellFace_of_incidence Dtwo a₂ a₃ Q law2 hQ2 hQ3 hInc`, appended inside the SAME
  `Dtwo` existential: the compact CLOSED gluing of the SAME whole-cell chart and the SAME `Q`. Its compatibility is
  DERIVED from those outputs.

N5 stays the explicit implication; geometric cancellation remains conditional on it. No open-overlap equality,
relative extension or cancellation is used or claimed.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace Poincare4D.ActualOriginalTwoHandleClosedGluingProof
open Poincare4D.ActualOriginalTwoHandleOverlapProof (originalTwoHandleOverlapTarget_holds)
open Poincare4D.ActualTwoHandleClosedGluingProof (closedWholeCellFace_of_incidence)

set_option maxHeartbeats 8000000 in
/-- **`originalTwoHandleClosedGluingTarget`, PROVED.** -/
theorem originalTwoHandleClosedGluingTarget_holds :
    Poincare4D.ActualTwoHandleClosedGluingNext.originalTwoHandleClosedGluingTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    originalTwoHandleOverlapTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, Dtwo, hTop, hInc⟩, hinc⟩ :=
    hmeet y₀ m₀ h₀ ht hU
  -- the compact CLOSED gluing of the SAME whole-cell chart and the SAME `Q`, from the SAME existing outputs
  have hglue := closedWholeCellFace_of_incidence Dtwo a₂ a₃ Q law2 hQ2 hQ3 hInc
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, Nb, pb, S, hΘ, Dtwo, hTop, hInc, hglue⟩, hinc⟩

end Poincare4D.ActualOriginalTwoHandleClosedGluingProof

#print axioms Poincare4D.ActualOriginalTwoHandleClosedGluingProof.originalTwoHandleClosedGluingTarget_holds
