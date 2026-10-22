import LensFillingTransfer
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.CollarFillingInsertion
open WholeWhitneyCollar CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
universe u

/-- A genuine insertion theorem for an arbitrary topological target. The
collar map is continuous only on its given open source neighborhood, and
agrees with the original disk on the complete unit circle. -/
def genericDiskInsertionTarget : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (D : C(ClosedDisk,X))
    (U : Set ClosedDisk) (K : ClosedDisk → X),
    IsOpen U → ContinuousOn K U →
    (∀ z : ClosedDisk, ‖z.val‖=1 → z∈U) →
    (∀ z : ClosedDisk, ‖z.val‖=1 → K z=D z) →
    ∃ (b : ℝ) (F : C(ClosedDisk,X)), 0<b ∧ b<1 ∧
      (∀ z : ClosedDisk, b≤‖z.val‖ → z∈U ∧ F z=K z) ∧
      (∀ z : ClosedDisk, ‖z.val‖=1 → F z=D z)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- C3's exact original filling shape with the HONEST upstream whole collar
provided as input. No collar producer, nullity, target linear structure, or
extension certificate is hidden among the raw hypotheses. -/
def wholeCollarInsertionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ E : Lens ≃ₜ ClosedDisk, BoundaryComparison E ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆C.neighborhood ∧
        ∀ z : Lens, z.val∈N → F z=C.map z.val

end Poincare4D.CollarFillingInsertion
