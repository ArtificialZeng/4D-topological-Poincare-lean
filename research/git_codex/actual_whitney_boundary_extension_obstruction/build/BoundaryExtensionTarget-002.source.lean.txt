import WhitneyBoundaryFrameTarget
import DifferentialGeometry.Topology.Homotopy.SphereFilling
noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyBoundaryExtension
open ActualWhitneyBoundaryFraming ActualWhitneyCircle ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualNormalQuotientBundle
/-- Exact unchanged previously frozen obstruction interface; no canonical
Whitney section or zero-obstruction conclusion is assumed. -/
def rawBoundaryExtensionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X],
    boundaryExtensionObstructionTarget (X:=X)
end Poincare4D.ActualWhitneyBoundaryExtension
