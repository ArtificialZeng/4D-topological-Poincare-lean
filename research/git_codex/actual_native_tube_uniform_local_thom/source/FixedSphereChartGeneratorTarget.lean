import NativeTubeRoleThomTarget
import SphereChartIndexMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualNativeTubeUniformLocalThom
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex

/-- A fixed actual topological chart reads the globally localized genuine sphere
class with a locally constant unit. The chart itself may be nonsmooth. This does
not assert continuity when the preferred chart is changed with its center. -/
def fixedSphereChartGeneratorTarget : Prop :=
  ∀ (c : OpenPartialHomeomorph Sphere E),
    IsLocallyConstant (fun p : c.source => sphereChartFactor c p.val p.property)

end Poincare4D.ActualNativeTubeUniformLocalThom
#print axioms Poincare4D.ActualNativeTubeUniformLocalThom.fixedSphereChartGeneratorTarget
