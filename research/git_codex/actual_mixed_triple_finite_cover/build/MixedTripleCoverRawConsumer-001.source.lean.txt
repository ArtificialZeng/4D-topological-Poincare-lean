import MixedTripleFiniteCoverCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualLocalTripleExclusion ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Literal unchanged raw producer, with actual original maps and no finite
mixed-triple set, successful cover or successful avoidance as an input. -/
theorem exact_raw_mixed_triple_finite_cover :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S U : Set ℂ), IsCompact S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S →
    (∀ q∈mixedTriples d g S, q.1∈U ∧ q.2.1∈U) →
    ∃ (n : ℕ) (center : Fin n → MixedTriple)
      (data : ∀ i, MixedTripleCoverData d g U (center i)),
      (∀ i, center i∈mixedTriples d g S) ∧
      mixedTriples d g S⊆⋃ i,interior (data i).core ∧
      ∀ ε>0, IsCompact (mixedTripleResidual S ε (fun i => (data i).core)) ∧
        NoMixedTriplesOn d g (mixedTripleResidual S ε (fun i => (data i).core)) :=
  mixedTripleFiniteCoverTarget_holds

#print axioms exact_raw_mixed_triple_finite_cover
end Poincare4D.ActualMixedTripleFiniteCover
