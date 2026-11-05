import SphereLocalInjectionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)

def sphereLocalInjectionLiteralTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ S →
    ∀ (p : CellBoundary 3), Injective (mfderiv SphereModel JFour S p) →
      ∃ U : Set (CellBoundary 3), IsOpen U ∧ p ∈ U ∧ InjOn S U

theorem sphereLocalInjection_exact : sphereLocalInjectionTarget ↔ sphereLocalInjectionLiteralTarget := Iff.rfl

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereLocalInjection_exact
