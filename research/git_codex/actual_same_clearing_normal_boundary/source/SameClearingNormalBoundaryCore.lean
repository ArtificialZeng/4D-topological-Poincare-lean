import SameClearingNormalBoundaryTarget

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

/-- The normal-clearing existential is eliminated once. Its own g and its
own BoundaryAgreement produce V; no independent cleared-map choice occurs. -/
theorem nativeSameClearingNormalBoundaryTarget_holds : nativeSameClearingNormalBoundaryTarget := by
  intro X _ _ _ HN Z _ _ _ _ I f δ P hclear
  obtain ⟨g, hdisj, hH, hfix, hagree, hregular, hnormal⟩ := hclear
  obtain ⟨Vboundary, hV, hbound, hfib, hrange⟩ :=
    boundaryAgreement_ambient_germ f g (fun _ : Unit => δ) hagree
  refine ⟨g, hdisj, hH, hfix, hagree, hregular, hnormal,
    Vboundary, hV, ?_, hfib, hrange⟩
  simpa only [boundaries, iUnion_const] using hbound

end Poincare4D.ActualSameClearingNormalBoundary
