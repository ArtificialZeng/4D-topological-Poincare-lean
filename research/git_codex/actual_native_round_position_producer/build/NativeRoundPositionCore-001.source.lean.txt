import NativeRoundPositionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeRoundPositionProducer
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion NormalTubeParallelTransversality ActualNativeStartData
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O) (a : NormalBall r)

/-- The literal original whole sphere is smooth in the complex source model. -/
theorem originalSphereMap_smooth :
    ContMDiff sphereComplexModel JFour ∞ (originalSphereMap O T a) := by
  exact smooth_complex_model (normalSlice_smooth O T a)

/-- The existing normal product supplies genuine split injectivity, without an
immersion certificate added to the original telescope. -/
theorem originalSphereMap_immersion :
    ∀ x, IsDiffImmersionAt sphereComplexModel JFour (originalSphereMap O T a) x := by
  intro x
  exact ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (injective_mfderiv_complex_model (normalSlice_smooth O T a) x
      (normalSlice_derivative_injective O T a x))

/-- Properness is inherited from the proved whole original closed embedding. -/
theorem originalSphereMap_proper : IsProperMap (originalSphereMap O T a) := by
  exact (normalSlice_closedEmbedding O T a).isProperMap

end Poincare4D.ActualNativeRoundPositionProducer
#print axioms Poincare4D.ActualNativeRoundPositionProducer.originalSphereMap_immersion
#print axioms Poincare4D.ActualNativeRoundPositionProducer.originalSphereMap_proper
