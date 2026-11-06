import NativeWhitneyAddedSphereSourceRoomTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)

theorem nativeWhitneyAddedSphereSourceRoom_exact : nativeWhitneyAddedSphereSourceRoomTarget ↔
    (∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (S : CellBoundary 3 → X) (s : CellBoundary 3) (q : X) (hSq : S s = q)
      (r : ℝ) (V : Set X),
      ContMDiff SphereModel JFour ∞ S → Injective (mfderiv SphereModel JFour S s) →
      (∀ p, S p = q → p = s) → 0 < r → IsOpen V → q ∈ V →
      Nonempty (AddedSphereSourceRoom S s q hSq r V)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom
#print axioms Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom.nativeWhitneyAddedSphereSourceRoom_exact
