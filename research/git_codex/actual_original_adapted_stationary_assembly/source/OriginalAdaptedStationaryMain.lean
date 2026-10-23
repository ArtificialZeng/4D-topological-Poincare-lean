import OriginalAdaptedStationaryCore
import OriginalCleanColumnsPackage
import OriginalStationaryOpenDomainsCore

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

/-- Same original disk replacement, clearing, ambient chart and source chart.
Every successful adapted-chart and complete-fiber input is derived internally. -/
theorem originalAdaptedStationaryAssemblyTarget_holds : originalAdaptedStationaryAssemblyTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,hchart,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean⟩ :=
    originalCleanColumnsPackage X r s O T Q S a b A gammaL gammaR E W F N B hrich
      f g hf hg harc
  obtain ⟨Vboundary,hVboundary,hδboundary,hBboundary,hboundaryfib,hboundaryrange,
    hΦsource,hΦzero,U,hU,hΓU,ρ,hρ,hroom,hmaps,hUzero,hroomfib,hroomrange⟩ := hchart
  obtain ⟨hinj,Uδ,Uσ,hUδ,hUσ,hδarc,hσarc,hδsmooth,hσsmooth,hδtarget,hσtarget,
    hσctarget,hσoriginal⟩ :=
    originalStationaryOpenDomainsTarget_holds X r s O T Q S a b A W.collar F N Bnew
      cleared c Φ hΦsource hΦzero
      (fun t ht => htarg t (hIJ ht))
      (fun t ht => hshared t (hIJ ht))
      (fun t ht => (hfib t ht).2.2)
  have hadapt := adapted_clean_of_domains Φ cleared c (globalHalfDiskMap Bnew.beta)
    Uδ Uσ hUδ hUσ hδsmooth hσsmooth hδtarget hσtarget hδarc hσarc hinj
    hclosed J hJ hIJ htarg hshared (fun t ht => (hfib t ht).2.1) hclean
  exact ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,hposition,hq,hqe,
    cleared,hclear,hhom,hfixed,hagree,hreg,hnormal,hlens,Φ,
    ⟨Vboundary,hVboundary,hδboundary,hBboundary,hboundaryfib,hboundaryrange,
      hΦsource,hΦzero,U,hU,hΓU,ρ,hρ,hroom,hmaps,hUzero,hroomfib,hroomrange⟩,
    hclosed,hsmooth,hrank,hhalf,hfrontfib,hfrontgerm,
    c,J,hJ,hIJ,htarg,hshared,hfib,hmove,hclean,hadapt⟩

end Poincare4D.ActualOriginalAdaptedStationaryAssembly
#print axioms Poincare4D.ActualOriginalAdaptedStationaryAssembly.originalAdaptedStationaryAssemblyTarget_holds
