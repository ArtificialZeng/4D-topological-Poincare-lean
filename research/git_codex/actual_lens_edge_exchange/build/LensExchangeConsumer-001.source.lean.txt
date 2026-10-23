import LensExchangeCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualLensEdgeExchange
open WholeWhitneyCollar DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- Consume the SAME original WholeCollar, retaining its actual arcs and whole
images while exchanging the two sides at every original interval parameter. -/
theorem actualWholeCollarEdgeExchangeTarget_holds : actualWholeCollarEdgeExchangeTarget := by
  intro X _ _ _ _ r s O T Q S a b A C
  refine ⟨C.open_neighborhood.preimage contDiff_sigma.continuous, ?_, ?_, ?_, ?_,
    (composition_images C.map).1, (composition_images C.map).2.1,
    (composition_images C.map).2.2⟩
  · intro z hz
    apply C.frontier_in
    change z ∈ sigma ⁻¹' frontier lens
    rw [sigma_preimage_frontier]
    exact hz
  · exact C.smooth.comp contDiff_sigma.contMDiff.contMDiffOn (fun _ hz => hz)
  · intro t ht
    simpa only [Function.comp_apply, sigma_diam] using C.right t ht
  · intro t ht
    simpa only [Function.comp_apply, sigma_upper] using C.left t ht

end Poincare4D.ActualLensEdgeExchange
