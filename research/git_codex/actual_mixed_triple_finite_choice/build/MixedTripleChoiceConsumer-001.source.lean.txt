import MixedTripleChoiceCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteChoice
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualLocalTripleExclusion ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open ActualMixedTripleFiniteCover ActualFiniteTripleExclusion FiniteNativePatchFamily

/-- Literal expanded raw finite-selection consumer, including n=0. -/
theorem actual_fixed_sphere_finite_mixed_triple_choice :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (n : ℕ) (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff SphereModel JFour ∞ g →
    ∀ (U : Set ℂ) (center : Fin n → MixedTriple)
      (D : ∀ i, MixedTripleCoverData d g U (center i)) (η : ℝ), 0<η →
    ∀ R : Set MixedTriple, IsCompact R → NoMixedTriplesOn d g R →
    (∀ v : Parameters (n*2), ‖v‖<η →
      ContMDiff IPlane JFour ∞ (mixedMasterFamily D v)) →
    (∀ v : Parameters (n*2), ‖v‖<η → ∀ i,
      MapsTo (mixedMasterFamily D v) (D i).sourceBuffer (D i).chart.source) →
    ∃ v : Parameters (n*2), ‖v‖<η ∧
      NoMixedTriplesOn (mixedMasterFamily D v) g (R ∪ ⋃ i,(D i).core) :=
  mixedTripleFiniteChoiceTarget_holds

#print axioms actual_fixed_sphere_finite_mixed_triple_choice
end Poincare4D.ActualMixedTripleFiniteChoice
