import GenericDiskInsertion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.CollarFillingInsertion
open WholeWhitneyCollar CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
universe u


theorem actualGenericDiskInsertionConsumer :
∀ (X : Type u) [TopologicalSpace X] (D : C(ClosedDisk,X))
    (U : Set ClosedDisk) (K : ClosedDisk → X),
    IsOpen U → ContinuousOn K U →
    (∀ z : ClosedDisk, ‖z.val‖=1 → z∈U) →
    (∀ z : ClosedDisk, ‖z.val‖=1 → K z=D z) →
    ∃ (b : ℝ) (F : C(ClosedDisk,X)), 0<b ∧ b<1 ∧
      (∀ z : ClosedDisk, b≤‖z.val‖ → z∈U ∧ F z=K z) ∧
      (∀ z : ClosedDisk, ‖z.val‖=1 → F z=D z) := genericDiskInsertionTarget_holds

end Poincare4D.CollarFillingInsertion
#print axioms Poincare4D.CollarFillingInsertion.actualGenericDiskInsertionConsumer
