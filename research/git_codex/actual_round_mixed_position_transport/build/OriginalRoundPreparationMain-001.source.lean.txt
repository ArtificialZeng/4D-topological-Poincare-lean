import RoundTransportCore
import OriginalRoundPreparationTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundMixedTransport
open ManifoldRelativeImmersion WholeWhitneyCollar ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualNativeDualClearingNext ActualRoundLensSource

/-- The complete original telescope, with the round-source existence and all
transport properties supplied by actual proved producers. -/
theorem originalRoundClearingPreparationTarget_holds : originalRoundClearingPreparationTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright⟩ :=
    ActualOriginalMixedPositionAssembly.originalRelativeMixedPositionTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨α,hc,hs,he,ha⟩ := roundLensSmoothSourceTarget_holds
  refine ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,α,hc,hs,he,ha,?_⟩
  exact roundMixedTransportTarget_holds X Bnew.beta (NormalTubeParallelTransversality.normalSlice O T a)
    Bnew.smooth Bnew.rank Bnew.pairs_finite hpos roundLensHomeomorphTarget_holds
    α hc hs he (fun z hz hc => (ha z hz hc).1)

end Poincare4D.ActualRoundMixedTransport
#print axioms Poincare4D.ActualRoundMixedTransport.originalRoundClearingPreparationTarget_holds
