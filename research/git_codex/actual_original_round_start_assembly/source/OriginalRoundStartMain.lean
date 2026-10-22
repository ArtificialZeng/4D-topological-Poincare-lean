import OriginalRoundStartCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalRoundStartAssembly
open ActualRoundMixedTransport ActualNativeStartData ActualRoundLensSource

/-- The original telescope now supplies all actual interior StartData, with the
same disk, same original sphere and no extra derivative-range premise. -/
theorem originalRoundStartDataTarget_holds : originalRoundStartDataTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hprep⟩ :=
    originalRoundClearingPreparationTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨hδ,hefin,hδs,hregular,hhits,havoid⟩ := hprep
  refine ⟨V,Bnew,hV,hfront,hVK,hVKnew,hEq,hrep,hpos,hleft,hright,
    α,hc,hs,he,ha,hδ,hefin,hδs,hregular,hhits,havoid,?_⟩
  intro z hz x hx
  exact actual_round_start_data r O T a Bnew.beta Bnew.smooth hpos
    α hs he (fun w hw hc => (ha w hw hc).1) z hz x hx

end Poincare4D.ActualOriginalRoundStartAssembly
#print axioms Poincare4D.ActualOriginalRoundStartAssembly.originalRoundStartDataTarget_holds
