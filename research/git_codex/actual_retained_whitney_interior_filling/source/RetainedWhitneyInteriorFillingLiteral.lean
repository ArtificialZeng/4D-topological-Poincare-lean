import RetainedWhitneyInteriorFillingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualRetainedWhitneyInteriorFilling
open Poincare4D.WhitneyBoundaryCircle
open ActualWhitneyCircle (ClosedDisk)
open WholeWhitneyCollar (Lens Plane lens lensDiam lensUpper BoundaryComparison)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead matchedCircleWithLensFillingForPairProperty)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

theorem retainedWhitneyInteriorFilling_exact : retainedWhitneyInteriorFillingTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (A B : ℝ → X) (F : C(Lens,X)),
    (∀ t : unitInterval, F (lensDiam t) = A t) →
    (∀ t : unitInterval, F (lensUpper t) = B t) →
    (∀ t : unitInterval, JFour.IsInteriorPoint (A t)) →
    (∀ t : unitInterval, JFour.IsInteriorPoint (B t)) →
    ∃ (F' : C(Lens,X)) (N : Set Plane),
      IsOpen N ∧ frontier lens ⊆ N ∧
      (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
      (∀ z : Lens, z.val ∈ N → F' z = F z) ∧
      (∀ t : unitInterval, F' (lensDiam t) = A t) ∧
      (∀ t : unitInterval, F' (lensUpper t) = B t) ∧
      ∃ H : C(unitInterval × Lens, X),
        (∀ z : Lens, H (0,z) = F z ∧ H (1,z) = F' z) ∧
        (∀ t (z : Lens), z.val ∈ N → H (t,z) = F z)) := Iff.rfl

theorem matchedCircleInteriorFilling_exact : matchedCircleInteriorFillingTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    (∀ p, JFour.IsInteriorPoint (S p)) →
    (∀ y, JFour.IsInteriorPoint (g y)) →
    matchedCircleWithLensFillingForPairProperty S g R E i j →
    matchedCircleWithInteriorLensFillingForPairProperty S g R E i j) := Iff.rfl

end Poincare4D.ActualRetainedWhitneyInteriorFilling
#print axioms Poincare4D.ActualRetainedWhitneyInteriorFilling.retainedWhitneyInteriorFilling_exact
#print axioms Poincare4D.ActualRetainedWhitneyInteriorFilling.matchedCircleInteriorFilling_exact
