import BoundaryCleanConsumers
import InteriorSelfPairs

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Rebuild actual isolated double-point data for the actual boundary-clean
map. Boundary-versus-source injection proves that BOTH original pair sources
are interior; the source homeomorphism converts this to literal interior S. -/
theorem originalBoundaryCleanWhitneyFillingTarget_holds : originalBoundaryCleanWhitneyFillingTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    originalBoundaryCleanNoPacketFinal X r s O T Q S a b A D hD
  have hsource := boundary_clean_selfPairs_interior β hboundary
  obtain ⟨P⟩ := finite_isolated_double_point_packet β hβ (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) hi ht hn hpairs hswap himages
  have hrepint : ∀ i : P.representatives,
      i.val.val.1∈interior (planeCoordinates⁻¹'lens) ∧
      i.val.val.2∈interior (planeCoordinates⁻¹'lens) := by
    intro i
    simpa only [←coordinate_preimage_interior, Set.mem_prod] using hsource i.val.property
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩

end Poincare4D.OriginalBoundaryCleanWhitneyFilling
