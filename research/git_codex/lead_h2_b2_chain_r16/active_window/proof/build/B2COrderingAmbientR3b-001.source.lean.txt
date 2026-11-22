import B2CStatementsR3b
import B2CReferenceRegularEndsR3
import B2CProductOrderingR3
import B2CProductAmbientPairR3

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The countability is inherited from the actual ambient product.
The charted space supplies local compactness. -/
theorem b2c_ambient_sigmaCompactR3b [SecondCountableTopology P] :
    SigmaCompactSpace (W U) := by
  letI : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  letI : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  letI : SecondCountableTopology (W U) := by
    change SecondCountableTopology (↑(CappedCylinder (U : Set P)))
    infer_instance
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

variable {Z : RelTriad U} {D : BoundaryData Z}

theorem b2s2R3b_of_reference_regular_ends [SecondCountableTopology P]
    {A : AdmissibleInputR3 D} (H : B2CReferenceRegularEndsBand A) : B2S2R3b A := by
  letI : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  exact b2s2R3_of_reference_regular_ends_band H

theorem product_b2s2R3b_holds (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    B2S2R3b (productCollarBandR3 δ hδ hδ') :=
  product_b2s2R3_holds δ hδ hδ'

end Poincare4D.B2S
