import OriginalPrescribedFramedTarget
import PrescribedEmbeddedConsumers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open WholeWhitneyCollar ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualWhitneyCircle ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open OriginalBoundaryCleanWhitneyFilling ActualGlobalNormalFrame
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- SAME original A/D disk and packet, with the embedding conclusion
explicitly CONDITIONAL on actual injection of that very disk on its core.
Finite double points and absence of triple points do not discharge this input. -/
theorem originalPrescribedFramedConditionalTarget_holds :
    originalPrescribedFramedConditionalTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    originalBoundaryCleanWhitneyFinal X r s O T Q S a b A D hD
  refine ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,?_,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩
  intro V hV hSV v hv hind hinj
  exact prescribedFramedEmbeddedFinal X β hβ (planeCoordinates⁻¹'lens) V
    (compact_coordinate_preimage isCompact_lens) hV hSV hr hi v hv hind hinj

end Poincare4D.ActualPrescribedFramedNeighborhood
