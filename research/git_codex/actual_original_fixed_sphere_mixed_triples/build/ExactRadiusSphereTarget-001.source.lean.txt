import OriginalTransverseCapMain
import ProtectedMixedTripleCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open Set Function Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Same explicit sphere projection; its ENTIRE range is the actual original
closed disk, so every sphere point inherits the original collar avoidance. -/
def exactRadiusSphereTarget : Prop :=
  ∀ R : ℝ, 0<R →
    ContMDiff SphereModel IPlane ∞ (fun p : CellBoundary 3 => R • CompressionSphere.sxy p) ∧
    range (fun p : CellBoundary 3 => R • CompressionSphere.sxy p)=closedBall (0:ℂ) R

end Poincare4D.ActualOriginalFixedSphereMixedTriples
#print axioms Poincare4D.ActualOriginalFixedSphereMixedTriples.exactRadiusSphereTarget
