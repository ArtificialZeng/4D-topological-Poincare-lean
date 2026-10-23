import OriginalOpenHalfDiskPackageTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalOpenHalfDiskPackage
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

open ActualOriginalClearedBoundaryChart ActualClearedStationaryOpenGerm
open ActualHalfDiskInteriorFrontier ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension

/-- Choose the prepared disk, round parametrization and cleared sphere once.
All halfdisk data are then derived for those same original witnesses. -/
theorem originalOpenHalfDiskPackageTarget_holds : originalOpenHalfDiskPackageTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hplus⟩ :=
    originalClearedBoundaryChartTarget_holds X r s O T Q S a b A gammaL gammaR E W
      F N B hrich f g hf hg harc
  obtain ⟨cleared, hclear, hhom, hfixed, hagree, hreg, hnormal, hlens, hchart⟩ := hplus
  obtain ⟨hclosed, hsmooth, hrank, c, J, hJ, hIJ, htarg, hshared, hfib, hmove⟩ :=
    originalClearedOpenHalfDiskPrimitivesTarget_holds X r s O T Q S a b A gammaL gammaR
      E W F N Bnew hrich f g hf harc α he cleared hagree
  obtain ⟨_, hfrontfib, hfrontgerm⟩ := halfDiskClearingTransportTarget_holds X (CellBoundary 3)
    (originalSphereMap O T a) cleared Bnew.beta α he hclear hagree
  have hhalf := disjoint_halfDisk_interior_of_lens Bnew.beta (range cleared) hlens
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe,
    cleared, hclear, hhom, hfixed, hagree, hreg, hnormal, hlens, hchart,
    hclosed, hsmooth, hrank, hhalf, hfrontfib, hfrontgerm,
    c, J, hJ, hIJ, htarg, hshared, hfib, hmove⟩

end Poincare4D.ActualOriginalOpenHalfDiskPackage
