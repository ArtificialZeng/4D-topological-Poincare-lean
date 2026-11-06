import OriginalSignedPairSquaresTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualOriginalSignedPairSquares
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (tangentTransport)
open ActualRetainedWhitneyCorners (matchedCircleWithCornersForPairProperty)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)

theorem originalSignedPairSquares_exact : originalSignedPairSquaresTarget ↔
(
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S S' : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (E' : ι ≃ expandedSphereHits S' g R)
    (i j : ι) (σi σj : ℤ),
    ContMDiff SphereModel JFour ∞ S' → ContMDiff IPlane JFour ∞ g →
    (∀ p, JFour.IsInteriorPoint (S' p)) →
    Injective (fun k => S' (E' k).val.1) →
    (∀ k : ι, ∀ u w : EuclideanSpace ℝ (Fin 2),
      orientedSpherePlaneCoefficient oX S' g (E' k).val.1 (E' k).val.2
        (E' k).property u w =
      orientedSpherePlaneCoefficient oX S g (E k).val.1 (E k).val.2
        (E k).property u w) →
    (∀ u w : EuclideanSpace ℝ (Fin 2), positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = σi) →
    (∀ u w : EuclideanSpace ℝ (Fin 2), positiveFrame (E j).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2
        (E j).property u w = σj) →
    σi ≠ 0 → σj ≠ 0 →
    matchedCircleWithCornersForPairProperty S' g R E' i j →
    matchedCircleWithBothSquaresForPairProperty S' g R E' i j) := Iff.rfl

end Poincare4D.ActualOriginalSignedPairSquares
#print axioms Poincare4D.ActualOriginalSignedPairSquares.originalSignedPairSquares_exact
