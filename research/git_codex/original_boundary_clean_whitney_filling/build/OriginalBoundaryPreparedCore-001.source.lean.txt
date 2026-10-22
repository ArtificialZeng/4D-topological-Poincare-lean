import ProtectedBoundaryPreparation

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Produce the actual avoidance input from original A/D, without adding a
curve family, protected injection or successful boundary avoidance premise. -/
theorem originalBoundaryPreparedTarget_holds : originalBoundaryPreparedTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,d,hd,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,K,hK,hKf,hKN,hKemb,hdC,hdleft,hdright,H,hHend,hHfix⟩ :=
    originalRawNoTripleFinal X r s O T Q S a b A D hD
  have hprep := protected_boundary_preparation d C.map K hK hKf hKemb hdC
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,d,hd,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,K,hK,hKf,hKN,hKemb,hprep,hdC,hdleft,hdright,H,hHend,hHfix⟩

end Poincare4D.OriginalBoundaryCleanWhitneyFilling
