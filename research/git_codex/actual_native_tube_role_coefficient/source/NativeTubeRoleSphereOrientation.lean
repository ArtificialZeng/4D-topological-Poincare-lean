import NativeTubeFixedNormalTarget
import NativeTubeRoleNormalDictionary
import NativeTubeRoleOrientationAlgebra
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign
open ActualSphereHomologyOutwardComparison ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open ActualOrientedPlumbingSigns TransverseSphereIntersections ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

/-- The already-selected real outward sphere orientation, now with its genuine
preferred-chart smooth locality. No donor sphere orientation is imported. -/
def actualSphereSmoothOutwardOrientation :
    SmoothOrientation 𝓘(ℝ,NativeTwo) CleanSphereArcs.SphereTwo := by
  unfold SmoothOrientation
  rw [show Module.finrank ℝ NativeTwo = 2 by simp [NativeTwo]]
  refine ⟨actualNativeSphereOutwardField,?_⟩
  intro p
  have h := sphereOutwardOrientation_chart_isLocallyConstant 2
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation p
  have heq : (fun x : (chartAt NativeTwo p).source =>
      Orientation.map (Fin 2)
        (preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p x.val x.property).toLinearEquiv
        (actualNativeSphereOutwardField x.val)) =
      (fun x : (chartAt NativeTwo p).source =>
        Orientation.map (Fin 2)
          ((trivializationAt NativeTwo (TangentSpace 𝓘(ℝ,NativeTwo)) p).continuousLinearEquivAt ℝ x.val
            (by simpa only [TangentBundle.trivializationAt_baseSet] using x.property)).toLinearEquiv
          (actualSphereOutwardOrientation x.val)) := by
    funext x
    unfold actualNativeSphereOutwardField
    exact (DifferentialGeometry.VectorBundle.map_orientation_trans_between
      (chartTangentEquiv 𝓘(ℝ,NativeTwo) x.val).toLinearEquiv
      (preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p x.val x.property).toLinearEquiv
      (actualSphereOutwardOrientation x.val)).trans
        (congrArg (fun L : TangentSpace 𝓘(ℝ,NativeTwo) x.val ≃ₗ[ℝ] NativeTwo =>
          Orientation.map (Fin 2) L (actualSphereOutwardOrientation x.val))
          (actual_sphere_trivialization_chart_transport p x.val x.property).symm)
  rw [heq]
  exact h

def actualCellSphereSmoothOutwardOrientation :
    SmoothOrientation 𝓘(ℝ,NativeTwo) (CellBoundary 3) :=
  pullbackSmoothOrientation 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo)
    cellSphereDiffeomorph cellSphereDiffeomorph.contMDiff
    (fun u => (cellSphereDiffeomorph.mfderivToContinuousLinearEquiv (by simp) u).bijective)
    actualSphereSmoothOutwardOrientation


#print axioms actualSphereSmoothOutwardOrientation
#print axioms actualCellSphereSmoothOutwardOrientation
end Poincare4D.ActualNativeTubeRoleCoefficient
