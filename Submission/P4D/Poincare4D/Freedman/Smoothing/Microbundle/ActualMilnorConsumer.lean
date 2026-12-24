import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.MicrobundleHomotopy
import Submission.P4D.Poincare4D.Freedman.Smoothing.ActualSmoothingConsumer

noncomputable section

/-! The literal puncture tangent germ is trivial by the proved Milnor theorem.
Noncompact rank-four smoothing and the actual proper-product theorem remain
explicit inputs; the original Poincare theorem is not claimed here. -/
noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing
open Set Topology TopologicalSpace Poincare4D Poincare4D.ActualProductConsumer
open DifferentialGeometry.Topology ProperCobordism
open scoped ContinuousMap Manifold ContDiff
universe u

/-- Unconditional triviality of the actual tangent microbundle of the original
puncture, retaining its subtype topology and actual diagonal section. -/
theorem actualPunctureTangent_isTrivial
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) : (actualPunctureTangent p).IsTrivial := by
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let : MetrizableSpace ({p}ᶜ : Set M) :=
    Manifold.metrizableSpace (𝓘(ℝ, Euclidean4)) ({p}ᶜ : Set M)
  exact Microbundle.isTrivial_of_contractibleSpace (actualPunctureTangent p)

/-- The previous three-input endpoint with tangent triviality discharged.
The two remaining inputs are substantial unproved theorems. -/
theorem poincare_of_noncompact_smoothing_and_bare_proper_product
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (noncompact_smoothing :
      ConnectedSpace ({p}ᶜ : Set M) →
      NoncompactSpace ({p}ᶜ : Set M) →
      SecondCountableTopology ({p}ᶜ : Set M) →
      MetrizableSpace ({p}ᶜ : Set M) →
      (actualPunctureTangent p).IsTrivial →
      ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
        let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
        IsManifold (𝓘(ℝ, Euclidean4)) ∞ ({p}ᶜ : Set M))
    (product : ∀ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      let : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
      let : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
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
  exact poincare_of_actual_tangent_inputs_and_bare_proper_product h p
    (fun _ _ => actualPunctureTangent_isTrivial h p) noncompact_smoothing product

end PunctureSmoothing
