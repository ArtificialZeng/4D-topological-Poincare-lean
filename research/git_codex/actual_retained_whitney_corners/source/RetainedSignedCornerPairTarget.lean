import RetainedCornerPairTarget
import NativeSpherePositiveFrameMain

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualRetainedWhitneyCorners
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalMatchedWhitneyCircle (matchedCircleForPairProperty)
open ActualCompressionCapSign (positiveFrame)

/-- A nonzero original sign transfers to the repaired hit through the supplied
exact coefficient equality. Use the same indexed original and repaired feet. -/
def retainedSignedCornerPairTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S S' : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (E' : ι ≃ expandedSphereHits S' g R)
    (i j : ι) (σi σj : ℤ),
    ContMDiff SphereModel JFour ∞ S' → ContMDiff IPlane JFour ∞ g →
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
    matchedCircleForPairProperty S' g R E' i j →
    matchedCircleWithCornersForPairProperty S' g R E' i j

end Poincare4D.ActualRetainedWhitneyCorners
#print axioms Poincare4D.ActualRetainedWhitneyCorners.retainedSignedCornerPairTarget
