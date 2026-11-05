import OriginalGroupLabelMain
import ParametricLocalEmbedding
import LocalSelfPairGeometry

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Actual smooth source-sphere immersion gives a local injective patch.
The ambient manifold may have boundary; no global sphere embedding or
self-transversality is assumed. -/
def sphereLocalInjectionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ S →
    ∀ (p : CellBoundary 3), Injective (mfderiv SphereModel JFour S p) →
      ∃ U : Set (CellBoundary 3), IsOpen U ∧ p ∈ U ∧ InjOn S U

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereLocalInjectionTarget
