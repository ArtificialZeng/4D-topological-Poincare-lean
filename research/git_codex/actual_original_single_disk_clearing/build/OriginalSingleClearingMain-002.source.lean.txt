import NativePreparedClearingCore
import OriginalInteriorMaps
import RoundLensHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSingleDiskClearing
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualRoundLensSource
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual exceptional set is inside the original closed disk. -/
theorem round_exceptions_subset_closedDisk
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X) : roundExceptionSet δ ⊆ closedBall (0:ℂ) 1 := by
  intro z hz
  rcases hz with hz | ⟨p, hp, rfl⟩
  · simp only [roundCorners, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> norm_num [Metric.mem_closedBall, dist_zero_right]
  · exact hp.1

/-- The original W/collar/boundary geometry produces an actual clearing in X.
Only the auxiliary disk exterior changes to enter the internal working region;
its entire original closed disk and boundary germs are retained. The output is
a proper regular homotopy of the original sphere, not an ambient isotopy. -/
theorem originalSingleDiskClearingTarget_holds : originalSingleDiskClearingTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe⟩ :=
    nativeRoundPreparedPositionTarget_holds X r s O T Q S a b A gammaL gammaR E W
      F N B hrich f g hf hg harc
  obtain ⟨_, h, hh, _hi⟩ := roundLensHomeomorphTarget_holds
  have hclear : nativeClearingConclusion sphereComplexModel (originalSphereMap O T a)
      (roundDiskMap Bnew.beta α)
      ((originalSphereMap O T a) ⁻¹' (roundDiskMap Bnew.beta α '' sphere (0:ℂ) 1)) :=
    nativePreparedClearingTarget_holds X _ (CellBoundary 3) sphereComplexModel
      (originalSphereMap O T a) (normalSlice_closedEmbedding O T a).injective
      (NativeInteriorWorkingRegion.native_normalSlice_interior O T a)
      (roundDiskMap Bnew.beta α) hδ (roundExceptionSet (roundDiskMap Bnew.beta α)) hefin
      (round_exceptions_subset_closedDisk _) hδs
      (NativeInteriorWorkingRegion.protected_round_disk_interior W.collar F N Bnew h hh α he)
      hregular (-Complex.I) hq hqe hposition _ (Subset.refl _)
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hclear⟩

end Poincare4D.ActualOriginalSingleDiskClearing
#print axioms Poincare4D.ActualOriginalSingleDiskClearing.originalSingleDiskClearingTarget_holds
