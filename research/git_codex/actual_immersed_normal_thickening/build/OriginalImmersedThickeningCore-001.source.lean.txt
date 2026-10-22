import OriginalImmersedThickeningTarget
import ActualImmersedThickeningConsumers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualImmersedNormalThickening
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open WholeWhitneyCollar ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualWhitneyCircle ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open OriginalBoundaryCleanWhitneyFilling ActualGlobalNormalFrame
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The SAME original A/D-only boundary-clean filling receives the actual
immersed thickening. Its disk, collar, isolated packet and relative homotopy
are retained. Contractibility is derived from its actual disk comparison E. -/
theorem originalImmersedNormalThickeningTarget_holds : originalImmersedNormalThickeningTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    originalBoundaryCleanWhitneyFinal X r s O T Q S a b A D hD
  letI : ContractibleSpace (planeCoordinates⁻¹'lens) := contractible_original_source E
  have hthick := actualImmersedNormalThickeningFinal X β hβ (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) hr hi
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,hthick,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩

end Poincare4D.ActualImmersedNormalThickening
