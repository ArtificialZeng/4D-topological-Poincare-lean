import OriginalClearedBoundaryChartCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalClearedBoundaryChart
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

open ActualSameClearingNormalBoundary ActualNativeWholeBoundaryChart ActualRoundLensImageTransport

/-- Full original telescope: choose the actual prepared disk and cleared
map once, then construct the chart from THAT Bnew, without additional premises. -/
theorem originalClearedBoundaryChartTarget_holds : originalClearedBoundaryChartTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hclear⟩ :=
    originalSameClearingNormalBoundaryTarget_holds X r s O T Q S a b A gammaL gammaR E W
      F N B hrich f g hf hg harc
  have hchart := originalWholeBoundaryChartTarget_holds X r s O T Q S a b A
    W.collar F N Bnew
  have hplus := nativeOriginalClearedBoundaryChartTarget_holds X _ (CellBoundary 3)
    sphereComplexModel (originalSphereMap O T a) Bnew.beta α
    ((originalSphereMap O T a) ⁻¹' (roundDiskMap Bnew.beta α '' sphere (0:ℂ) 1)) he hclear hchart
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hplus⟩

end Poincare4D.ActualOriginalClearedBoundaryChart
