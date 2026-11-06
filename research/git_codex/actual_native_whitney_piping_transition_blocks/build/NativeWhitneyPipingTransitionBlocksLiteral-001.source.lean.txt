import NativeWhitneyPipingTransitionBlocksTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingTransitionBlocks
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters pipingEndpointBox)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)

theorem nativePipingAxisBlocksTarget_literal : nativePipingAxisBlocksTarget ↔ (
  ∀ (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (J : Set ℝ), IsOpen J →
    (∀ t ∈ J, (t,(0 : PipingNormal)) ∈ U.source ∧ U (t,0) = (t,0)) →
    pipingAxisBlockRead U J) := Iff.rfl

theorem nativeWhitneyPipingTransitionBlocksTarget_literal : nativeWhitneyPipingTransitionBlocksTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (γ : ℝ → ℂ) (Q : Set X)
    (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
    nativeWholeArcTubeRead (β ∘ γ) Q T r →
    ∀ (c ε : ℝ)
      (E : PartialDiffeomorph PipingModel JFour PipingParameters X ∞),
    c ∈ Icc (0 : ℝ) 1 → 0 < ε → E.source = pipingEndpointBox c ε →
    (∀ t ∈ ball c ε, E (0,(t,0)) = β (γ t)) →
    ∃ (L : PipingParameters ≃L[ℝ] ArcParameters)
      (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
      (δ : ℝ),
      (∀ q, L q = pipingToArcCoordinates q) ∧
      (∀ z, L.symm z = arcToPipingCoordinates z) ∧
      (∀ z, U z = T.symm (E (arcToPipingCoordinates z))) ∧
      (∀ z, U.symm z = pipingToArcCoordinates (E.symm (T z))) ∧
      U.source = {z | arcToPipingCoordinates z ∈ E.source ∧
        E (arcToPipingCoordinates z) ∈ T.target} ∧
      0 < δ ∧ δ < ε ∧
      ball c δ ×ˢ ball (0 : PipingNormal) δ ⊆ U.source ∧
      (∀ t ∈ ball c δ, U (t,0) = (t,0)) ∧
      pipingAxisBlockRead U (ball c δ)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyPipingTransitionBlocks
#print axioms Poincare4D.ActualNativeWhitneyPipingTransitionBlocks.nativePipingAxisBlocksTarget_literal
#print axioms Poincare4D.ActualNativeWhitneyPipingTransitionBlocks.nativeWhitneyPipingTransitionBlocksTarget_literal
