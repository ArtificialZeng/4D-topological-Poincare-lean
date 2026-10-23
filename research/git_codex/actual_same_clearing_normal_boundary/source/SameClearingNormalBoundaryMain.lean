import SameClearingNormalBoundaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualSameClearingNormalBoundary
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalSingleDiskClearing
open CoreNormalImmersionAtlas.DifferentialNormalComplement

open ActualClearingNormalDataPushforward ActualClearedBoundaryImageGerm

/-- The full original normal-clearing producer is called once. All its
preparation outputs and its SAME final g retain normal and boundary data. -/
theorem originalSameClearingNormalBoundaryTarget_holds : originalSameClearingNormalBoundaryTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hclear⟩ :=
    originalSingleDiskNormalClearingTarget_holds X r s O T Q S a b A gammaL gammaR E W
      F N B hrich f g hf hg harc
  have hplus := nativeSameClearingNormalBoundaryTarget_holds X _ (CellBoundary 3)
    sphereComplexModel (originalSphereMap O T a) (roundDiskMap Bnew.beta α)
    ((originalSphereMap O T a) ⁻¹' (roundDiskMap Bnew.beta α '' sphere (0:ℂ) 1)) hclear
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hplus⟩

end Poincare4D.ActualSameClearingNormalBoundary
