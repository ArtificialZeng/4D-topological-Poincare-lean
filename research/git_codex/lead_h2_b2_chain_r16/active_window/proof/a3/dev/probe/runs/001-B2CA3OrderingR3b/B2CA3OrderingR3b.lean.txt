import A3RProtectedBands
import B2COrderingAmbientR3b

noncomputable section
set_option autoImplicit false
open TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H2F
open Section10Skeleton ProperCobordism
open NativeComparisonTransport ProperMorseHandleCharts
open B2S DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {G : A3ProductGerm Z}

/-- The reference-level extension of the actual protected bands used by
the ambient ordering route. The marked A3 adapter provides admissibility. -/
abbrev B2CA3OrderingExtensionR3b (B : A3ProtectedBands G)
    (hLower : Z.lower.Nonempty) (hUpper : Z.upper.Nonempty) :=
  B2CReferenceRegularEndsBand (B.admissibleR3 hLower hUpper)

theorem b2s2R3b_on_marked_A3 [SecondCountableTopology P] (B : A3ProtectedBands G)
    (hLower : Z.lower.Nonempty) (hUpper : Z.upper.Nonempty)
    (H : B2CA3OrderingExtensionR3b B hLower hUpper) :
    B2S2R3b (B.admissibleR3 hLower hUpper) :=
  b2s2R3b_of_reference_regular_ends H

#print axioms b2s2R3b_on_marked_A3

end Poincare4D.H2F
