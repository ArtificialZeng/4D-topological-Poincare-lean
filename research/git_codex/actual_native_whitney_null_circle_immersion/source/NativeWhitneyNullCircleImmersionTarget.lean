import NativeWhitneyCollarToImmersionTarget
import RetainedWhitneyInteriorFillingCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (loopCircle)
namespace Poincare4D.ActualNativeWhitneyNullCircleImmersion
open ManifoldRelativeImmersion (JFour)
open WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper diam upper planeModel BoundaryComparison)
open WhitneyBoundaryCircle
open ActualWhitneyCircle (ClosedDisk)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)

/-- A genuine relative interior immersion bounded by the unchanged native null circle. -/
def nativeWhitneyNullCircleImmersionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (A B : ℝ → X) (e : C(loopCircle,X)) (C : Plane → X) (U : Set Plane),
    e.Nullhomotopic →
    (∀ t : unitInterval, e (firstHalf t) = A t) →
    (∀ t : unitInterval, e (secondHalf t) = B t) →
    (∀ t : unitInterval, JFour.IsInteriorPoint (A t) ∧ JFour.IsInteriorPoint (B t)) →
    IsOpen U → frontier lens ⊆ U → ContMDiffOn planeModel JFour ∞ C U →
    (∀ z ∈ U, Injective (mfderiv planeModel JFour C z)) →
    IsEmbedding (fun z : U => C z.val) →
    (∀ t ∈ Icc (0:ℝ) 1, C (diam t) = A t ∧ C (upper t) = B t) →
    ∃ (E : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,X)) (F F' : C(Lens,X)),
      BoundaryComparison E ∧
      (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
        e (retainedWhitneyCircleRead z)) ∧
      (∀ z : Lens, F z = D (E z)) ∧ (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
      (∀ z : Lens, z.val ∈ frontier lens → F' z = F z) ∧
      ∃ (d : Plane → X) (W : Set Plane),
        ContMDiff planeModel JFour ∞ d ∧ (∀ z, JFour.IsInteriorPoint (d z)) ∧
        (∀ z ∈ lens, Injective (mfderiv planeModel JFour d z)) ∧
        IsOpen W ∧ frontier lens ⊆ W ∧ W ⊆ U ∧ EqOn d C W ∧
        IsEmbedding (fun z : W => d z.val) ∧
        (∀ t : unitInterval, d (diam t) = e (firstHalf t) ∧ d (upper t) = e (secondHalf t)) ∧
        ∃ H : C(unitInterval × Lens,X),
          (∀ z : Lens, H (0,z) = F' z ∧ H (1,z) = d z.val) ∧
          (∀ p, JFour.IsInteriorPoint (H p)) ∧
          ∀ t (z : Lens), z.val ∈ frontier lens → H (t,z) = F z

end Poincare4D.ActualNativeWhitneyNullCircleImmersion
#print axioms Poincare4D.ActualNativeWhitneyNullCircleImmersion.nativeWhitneyNullCircleImmersionTarget
