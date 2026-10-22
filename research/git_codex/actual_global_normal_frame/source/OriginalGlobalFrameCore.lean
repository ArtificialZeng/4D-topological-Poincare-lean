import GlobalNativeConsumers
import ContractibleOriginalSource

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualQuotientSectionLifting WholeWhitneyCollar ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open OriginalBoundaryCleanWhitneyFilling
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Add a genuine free native normal frame to the SAME original A/D filling.
The map, open collar, homotopy, boundary-clean laws and isolated packet are
unchanged; contractibility is derived internally from its actual E. -/
theorem originalGlobalNormalFrameTarget_holds : originalGlobalNormalFrameTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    originalBoundaryCleanWhitneyFinal X r s O T Q S a b A D hD
  letI : ContractibleSpace (planeCoordinates⁻¹'lens) := contractible_original_source E
  obtain ⟨B,e,he,hlin,b,hcoord,hcont,hcharts,v,hvcont,hvq⟩ :=
    globalNativeNormalFrameFinal X β hβ (planeCoordinates⁻¹'lens)
      (compact_coordinate_preimage isCompact_lens) hr hi
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hr,hi,ht,hn,hpoint,
    hpairs,hswap,himages,hboundary,hsource,P,hrepint,
    (by infer_instance),B,e,he,hlin,b,hcoord,hcont,(fun _ i=>hcharts i),v,hvcont,hvq,
    K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩

end Poincare4D.ActualGlobalNormalFrame
