import OriginalPhysicalStationaryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalPhysicalStationaryBand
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

/-- The complete previous original assembly is a literal projection of the
strengthened theorem, retaining all original charts and full-fiber formulas. -/
theorem original_adapted_stationary_assembly_preserved :
    ActualOriginalAdaptedStationaryAssembly.originalAdaptedStationaryAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,
    D₀,ε₀,hε₀,hD₀,hD₀zero,hD₀sheet,hD₀room,D,ε,hε,hD,hDzero,hDroom,hpre,_hphysical⟩ :=
    originalPhysicalStationaryBandTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  exact ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,
    D₀,ε₀,hε₀,hD₀,hD₀zero,hD₀sheet,hD₀room,D,ε,hε,hD,hDzero,hDroom,hpre⟩

end Poincare4D.ActualOriginalPhysicalStationaryBand
#print axioms Poincare4D.ActualOriginalPhysicalStationaryBand.original_adapted_stationary_assembly_preserved
