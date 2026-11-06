import OriginalPairCornerThickeningTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualOriginalPairCornerThickening
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (tangentTransport)
open ActualOriginalSignedPairSquares (matchedCircleWithBothSquaresForPairProperty)
open CornerThickeningChart (D4 thickening)

theorem literal_eq : originalPairCornerThickeningTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    matchedCircleWithBothSquaresForPairProperty S g R E i j →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j) := Iff.rfl

end Poincare4D.ActualOriginalPairCornerThickening
#print axioms Poincare4D.ActualOriginalPairCornerThickening.literal_eq
