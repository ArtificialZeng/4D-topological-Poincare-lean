import ActualDETLevelComponent
import ActualSmoothLevelResident

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualDETLevelComponent
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A real original capped cylinder and coordinate level instantiate the
raw theorem at an actual physical-boundary point. Its hypotheses are consistent. -/
theorem actual_bottom_component_resident :
    ComponentEnvironment (⊤ : Opens Euclidean4) residentFunction 0 actualBottomResident := by
  apply actualDETComponentTarget_holds Euclidean4 (⊤ : Opens Euclidean4)
    residentFunction residentFunction_smooth 0
  · intro w _
    exact residentFunction_native_noncritical w.val
  · intro p _
    exact coordinate_noncritical p
  · intro p _ hc
    apply coordinate_noncritical p.val
    change IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : (⊤ : Opens Euclidean4) => x.val 0) p at hc
    exact (isCriticalPointAt_subtype_iff (I := 𝓘(ℝ,Euclidean4))
      (f := fun x : Euclidean4 => x 0) (x := p) (⊤ : Opens Euclidean4)).mp hc

end Poincare4D.ActualDETLevelComponent
