import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.SmoothingDependency

noncomputable section

/-! A literal call to the existing actual-puncture endpoint. Both smoothing
implications and the original bare proper-product input remain explicit. -/
noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing
open Set Topology TopologicalSpace Poincare4D Poincare4D.ActualProductConsumer
open DifferentialGeometry.Topology ProperCobordism
open scoped ContinuousMap Manifold ContDiff
universe u

/-- Conditional integration only: the actual tangent microbundle constructed
here feeds the exact existing puncture smoothing input and then the original
bare-product consumer. No claim is made that either residual smoothing input
or the proper-product theorem has been discharged. -/
theorem poincare_of_actual_tangent_inputs_and_bare_proper_product
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (contractible_trivialization : MetrizableSpace ({p}ᶜ : Set M) →
      ContractibleSpace ({p}ᶜ : Set M) →
      (actualPunctureTangent p).IsTrivial)
    (noncompact_smoothing :
      ConnectedSpace ({p}ᶜ : Set M) →
      NoncompactSpace ({p}ᶜ : Set M) →
      SecondCountableTopology ({p}ᶜ : Set M) →
      MetrizableSpace ({p}ᶜ : Set M) →
      (actualPunctureTangent p).IsTrivial →
      ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
        letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
        IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M))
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
  exact poincare_of_actual_smoothing_and_bare_proper_product h p
    (exists_actual_puncture_smoothing_of_microbundle_inputs h p
      contractible_trivialization noncompact_smoothing) product

end PunctureSmoothing
