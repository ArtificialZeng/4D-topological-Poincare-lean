import RetainedWhitneyInteriorFillingTarget
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyCollarFillingInsertion
open ManifoldRelativeImmersion (JFour)
open WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper)

/-- Insert the actual open frontier collar into the supplied interior filling
while fixing the complete old boundary throughout the interior homotopy. -/
def nativeWhitneyCollarFillingInsertionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (F : C(Lens,X)) (U : Set Plane) (C : Plane → X),
    IsOpen U → frontier lens ⊆ U → ContinuousOn C U →
    (∀ z : Lens, JFour.IsInteriorPoint (F z)) →
    (∀ z : Lens, z.val ∈ frontier lens → C z.val = F z) →
    ∃ (F' : C(Lens,X)) (N : Set Plane),
      IsOpen N ∧ frontier lens ⊆ N ∧ N ⊆ U ∧
      (∀ p ∈ N, JFour.IsInteriorPoint (C p)) ∧
      (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
      (∀ z : Lens, z.val ∈ N → F' z = C z.val) ∧
      (∀ z : Lens, z.val ∈ frontier lens → F' z = F z) ∧
      (∀ t : unitInterval, F' (lensDiam t) = F (lensDiam t)) ∧
      (∀ t : unitInterval, F' (lensUpper t) = F (lensUpper t)) ∧
      ∃ H : C(unitInterval × Lens,X),
        (∀ z : Lens, H (0,z) = F z ∧ H (1,z) = F' z) ∧
        (∀ p, JFour.IsInteriorPoint (H p)) ∧
        ∀ t (z : Lens), z.val ∈ frontier lens → H (t,z) = F z

end Poincare4D.ActualNativeWhitneyCollarFillingInsertion
#print axioms Poincare4D.ActualNativeWhitneyCollarFillingInsertion.nativeWhitneyCollarFillingInsertionTarget
