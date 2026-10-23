import NativeNormalClearingCore
import OriginalInteriorMaps
import RoundLensHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearingNormalDataPushforward
open ActualOriginalSingleDiskClearing
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualRoundLensSource
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The original W/collar/boundary geometry produces an actual clearing in X.
Only the auxiliary disk exterior changes to enter the internal working region;
its entire original closed disk and boundary germs are retained. The output is
a proper regular homotopy of the original sphere, not an ambient isotopy. -/
theorem originalSingleDiskNormalClearingTarget_holds : originalSingleDiskNormalClearingTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe⟩ :=
    nativeRoundPreparedPositionTarget_holds X r s O T Q S a b A gammaL gammaR E W
      F N B hrich f g hf hg harc
  obtain ⟨_, h, hh, _hi⟩ := roundLensHomeomorphTarget_holds
  have hclear : nativeNormalClearingConclusion sphereComplexModel (originalSphereMap O T a)
      (roundDiskMap Bnew.beta α)
      ((originalSphereMap O T a) ⁻¹' (roundDiskMap Bnew.beta α '' sphere (0:ℂ) 1)) :=
    nativePreparedNormalClearingTarget_holds X _ (CellBoundary 3) sphereComplexModel
      (originalSphereMap O T a) (normalSlice_closedEmbedding O T a).injective
      (NativeInteriorWorkingRegion.native_normalSlice_interior O T a)
      (roundDiskMap Bnew.beta α) hδ (roundExceptionSet (roundDiskMap Bnew.beta α)) hefin
      (round_exceptions_subset_closedDisk _) hδs
      (NativeInteriorWorkingRegion.protected_round_disk_interior W.collar F N Bnew h hh α he)
      hregular (-Complex.I) hq hqe hposition _ (Subset.refl _)
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hclear⟩

end Poincare4D.ActualClearingNormalDataPushforward
#print axioms Poincare4D.ActualClearingNormalDataPushforward.originalSingleDiskNormalClearingTarget_holds
