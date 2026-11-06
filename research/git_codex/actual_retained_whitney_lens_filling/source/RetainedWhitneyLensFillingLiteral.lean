import RetainedWhitneyLensFillingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualRetainedWhitneyLensFilling
open Poincare4D.WhitneyBoundaryCircle
open ActualWhitneyCircle (ClosedDisk circleTime)
open WholeWhitneyCollar (Lens lensDiam lensUpper BoundaryComparison)
open ActualOriginalMatchedWhitneyCircle (matchedCircleForPairProperty)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

theorem retainedWhitneyLensFilling_exact : retainedWhitneyLensFillingTarget ↔
  (∀ (X : Type) [TopologicalSpace X] (A B : ℝ → X) (e : C(loopCircle,X)),
    e.Nullhomotopic →
    (∀ t : unitInterval, e (firstHalf t) = A t) →
    (∀ t : unitInterval, e (secondHalf t) = B t) →
    ∃ (E : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,X)) (F : C(Lens,X)),
      BoundaryComparison E ∧
      (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
        e (retainedWhitneyCircleRead z)) ∧
      (∀ z : Lens, F z = D (E z)) ∧
      (∀ t : unitInterval, F (lensDiam t) = A t) ∧
      (∀ t : unitInterval, F (lensUpper t) = B t)) := Iff.rfl

theorem matchedCircleLensFilling_exact : matchedCircleLensFillingTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    matchedCircleForPairProperty S g R E i j →
    matchedCircleWithLensFillingForPairProperty S g R E i j) := Iff.rfl

end Poincare4D.ActualRetainedWhitneyLensFilling
#print axioms Poincare4D.ActualRetainedWhitneyLensFilling.retainedWhitneyLensFilling_exact
#print axioms Poincare4D.ActualRetainedWhitneyLensFilling.matchedCircleLensFilling_exact
