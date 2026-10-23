import OriginalAdaptedStationaryMain
import OriginalOpenHalfDiskPackageTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalAdaptedStationaryAssembly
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
open CleanArcRealization WhitneyBoundaryRealization

open ActualOriginalStationaryOpenDomains

/-- The strengthened result retains every old full-original field verbatim.
This checks the actual old target, including homotopy, normal and fiber data. -/
theorem original_open_halfdisk_package_preserved :
    ActualOriginalOpenHalfDiskPackage.originalOpenHalfDiskPackageTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,_hclean,_hadapt⟩ :=
    originalAdaptedStationaryAssemblyTarget_holds X r s O T Q S a b A gammaL gammaR
      E W F N B hrich f g hf hg harc
  obtain ⟨Vboundary,hVboundary,hδboundary,hBboundary,hboundaryfib,hboundaryrange,
    hΦsource,hΦzero,U,hU,hΓU,ρ,hρ,hroom,hmaps,hUzero,hroomfib,hroomrange⟩ := hchart
  exact ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,
    ⟨Vboundary,hVboundary,hδboundary,hBboundary,hboundaryfib,hboundaryrange,
      Φ,hΦsource,hΦzero,U,hU,hΓU,ρ,hρ,hroom,hmaps,hUzero,hroomfib,hroomrange⟩,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove⟩

end Poincare4D.ActualOriginalAdaptedStationaryAssembly
#print axioms Poincare4D.ActualOriginalAdaptedStationaryAssembly.original_open_halfdisk_package_preserved
