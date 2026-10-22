import FiniteIsolatedDoublePoints

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The SAME actual CP2 disk gains finite isolated coordinate neighbourhoods;
no map or original collar/filling/comparison/homotopy choice is changed. -/
theorem originalRawIsolatedWhitneyFillingTarget_holds : originalRawIsolatedWhitneyFillingTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    originalRawNoTripleFinal X r s O T Q S a b A D hD
  have hpacket := finite_isolated_double_point_packet β hβ (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) hi ht hn hpairs hswap himages
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hpacket,K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩

end Poincare4D.OriginalRawGenericWhitneyFilling
