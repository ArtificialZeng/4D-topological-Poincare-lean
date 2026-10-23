import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Geometry.Metric.Basic
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
abbrev EFour := EuclideanSpace ℝ (Fin 4)
abbrev JFour := 𝓡∂ 4
abbrev IFour := 𝓘(ℝ, EFour)
variable (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- The literal OPEN set of intrinsic interior points of the original native X. -/
abbrev nativeInteriorOpen : Opens X :=
  DifferentialGeometry.Manifold.intrinsicInterior JFour ∞ (by simp)

/-- Existing full-vector-space interior atlas, on the same open subset topology. -/
abbrev nativeInteriorAtlas : ChartedSpace EFour (nativeInteriorOpen X) :=
  DifferentialGeometry.Manifold.interiorChartedSpace JFour ∞

theorem nativeInteriorIsManifold :
    letI := nativeInteriorAtlas X
    IsManifold IFour ∞ (nativeInteriorOpen X) :=
  DifferentialGeometry.Manifold.interiorIsManifold JFour ∞ (M := nativeInteriorOpen X)

/-- Genuine conversion target; no JFour.Boundaryless or metric success premise.
Second countability supports the already proved sigma-compact metric producer. -/
def nativeInteriorWorkingRegionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour (nativeInteriorOpen X)) ∧
    CompactlyCoherentSpace (nativeInteriorOpen X) ∧
    IsLocalDiffeomorph IFour JFour ∞ (Subtype.val : nativeInteriorOpen X → X)

end Poincare4D.NativeInteriorWorkingRegion
