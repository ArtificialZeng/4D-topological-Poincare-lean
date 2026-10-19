import UniverseActualPunctureSmoothing
import Poincare4D.Freedman.Proper.ActualBareProductConsumer
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProductEndpointUniverse
universe u
open Set Metric Topology Poincare4D Poincare4D.ActualProductConsumer
open DifferentialGeometry.Topology ProperCobordism
open scoped ContinuousMap Manifold ContDiff

-- Copy the original literal product input unchanged. Smoothing is now derived.
theorem poincare_of_actual_bare_proper_product
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (product : ∀ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
      letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
        (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) →
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ U →
      IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SecondCountableTopology (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
      CappedEndEquivalences U →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) =
        range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) →
      Disjoint (range (bottom (U : Set ({p}ᶜ : Set M)))) (range (top (U : Set ({p}ᶜ : Set M)))) →
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) \
        (range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) = ∅) →
      (Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) = 5) →
      Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval)) :
      Nonempty (M ≃ₜ Sphere4) := by
  -- Supply the newly proved smoothing to the original consumer.
  -- The actual product theorem remains an explicit input.
  exact poincare_of_actual_smoothing_and_bare_proper_product h p
    (Poincare4D.ActualPunctureSmoothing.exists_actual_puncture_smoothing h p) product

end Poincare4D.ActualProductEndpointUniverse
#print axioms Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product
