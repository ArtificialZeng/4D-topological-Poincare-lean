import OriginalPhysicalStationaryTarget
import NativePhysicalStationaryCore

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

/-- The same already constructed D supplies the physical stationary band.
Every old witness and field is retained without any new successful premise. -/
theorem originalPhysicalStationaryBandTarget_holds : originalPhysicalStationaryBandTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,
    D₀,ε₀,hε₀,hD₀,hD₀zero,hD₀sheet,hD₀room,D,ε,hε,hD,hDzero,hDroom,hpre⟩ :=
    ActualOriginalAdaptedStationaryAssembly.originalAdaptedStationaryAssemblyTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  have haxis (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : boundaryAxis t ∈ D.source := by
    change ((⟨t,0⟩:ℂ),(0:ℂ)) ∈ D.source
    exact hDroom t ht 0 0 (by simpa using hε.le)
  have hphysical := ActualNativePhysicalStationaryBand.nativePhysicalStationaryBandTarget_holds
    (range cleared) (globalHalfDiskMap Bnew.beta) D haxis hDzero hpre
  exact ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,
    D₀,ε₀,hε₀,hD₀,hD₀zero,hD₀sheet,hD₀room,D,ε,hε,hD,hDzero,hDroom,hpre,hphysical⟩

end Poincare4D.ActualOriginalPhysicalStationaryBand
#print axioms Poincare4D.ActualOriginalPhysicalStationaryBand.originalPhysicalStationaryBandTarget_holds
