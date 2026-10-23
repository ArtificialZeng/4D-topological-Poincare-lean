import OriginalClearedBoundaryChartTarget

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

/-- The original normal-clearing g is chosen once; the chart is restricted
into precisely its own boundary fiber-agreement neighborhood. -/
theorem nativeOriginalClearedBoundaryChartTarget_holds :
    nativeOriginalClearedBoundaryChartTarget := by
  intro X _ _ HN Z _ _ _ I f β α P hα hg hchart
  obtain ⟨g, hdisj, hhom, hfixed, hboundary, hregular, hnormal,
    V, hV, hround, hfibers, hrange⟩ := hg
  have hfront : β '' (planeCoordinates ⁻¹' frontier lens) ⊆ V := by
    rw [← roundBoundaryImageTarget_holds X β α hα]
    exact hround
  have hinterior : Disjoint (range g) (β '' (planeCoordinates ⁻¹' interior lens)) := by
    rw [← roundInteriorImageTarget_holds X β α hα]
    exact hdisj
  obtain ⟨Φ, hsource, hzero, hrooms⟩ := hchart
  obtain ⟨U, hU, hΓU, ρ, hρ, hroom, hmaps, hzeroU⟩ := hrooms V hV hfront
  refine ⟨g, hdisj, hhom, hfixed, hboundary, hregular, hnormal, hinterior,
    V, hV, hround, hfront, hfibers, hrange,
    Φ, hsource, hzero, U, hU, hΓU, ρ, hρ, hroom, hmaps, hzeroU, ?_, ?_⟩
  · intro p hp x
    exact hfibers (Φ p) (hmaps hp) x
  · intro p hp
    exact hrange (Φ p) (hmaps hp)

end Poincare4D.ActualOriginalClearedBoundaryChart
