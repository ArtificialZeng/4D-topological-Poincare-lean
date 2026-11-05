import NativeTubeRoleProductOrientation
import NativeTubeRoleCanonicalCoordinates
import NativeTubeRoleOrientationTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec TransverseSphereIntersections

/-- The selected source sphere smooth orientation has precisely the proved
own-point chart image of the real outward tangent orientation. -/
theorem actual_sphere_smooth_orientation_value (p : CleanSphereArcs.SphereTwo) :
    actualSphereSmoothOutwardOrientation.val p =
      (by simpa [NativeTwo] using actualNativeSphereOutwardField p :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) := by
  unfold actualSphereSmoothOutwardOrientation
  let P := fun (k : ℕ) (o : CleanSphereArcs.SphereTwo → Orientation ℝ NativeTwo (Fin k)) =>
    ∀ p : CleanSphereArcs.SphereTwo, IsLocallyConstant (fun x : (chartAt NativeTwo p).source =>
      Orientation.map (Fin k)
        (preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p x.val x.property).toLinearEquiv (o x.val))
  exact actual_orientation_field_cast_apply (V:=NativeTwo)
    (show (2:ℕ) = Module.finrank ℝ NativeTwo by simp [NativeTwo]) P _ p

/-- The SAME equal-set diffeomorphism preserves the native source reading,
from its already-proved actual identity model derivative. -/
theorem actual_cell_sphere_smooth_orientation_value (u : CellBoundary 3) :
    actualCellSphereSmoothOutwardOrientation.val u =
      actualSphereSmoothOutwardOrientation.val (sourceSphere u) := by
  let hb := fun u : CellBoundary 3 =>
    (cellSphereDiffeomorph.mfderivToContinuousLinearEquiv (by simp) u).bijective
  have hD : differentialEquivOfBijective 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) cellSphereDiffeomorph hb u =
      ContinuousLinearEquiv.refl ℝ NativeTwo := by
    apply ContinuousLinearEquiv.ext
    funext z
    change mfderiv 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) cellSphereDiffeomorph u z = z
    rw [actual_cellSphere_mfderiv_eq_id]
    rfl
  change (pullbackSmoothOrientation 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) cellSphereDiffeomorph
    cellSphereDiffeomorph.contMDiff hb actualSphereSmoothOutwardOrientation).val u = _
  rw [pullbackSmoothOrientation_apply,hD]
  change tangentOrientationEquiv (LinearEquiv.refl ℝ NativeTwo)
    (actualSphereSmoothOutwardOrientation.val (sourceSphere u)) = _
  exact tangentOrientationEquiv_refl _

/-- Exact standard normal reading of the genuine open-ball orientation. -/
theorem actual_normal_ball_smooth_orientation_value {s : ℝ} (b : NormalBall s) :
    (actualNormalBallSmoothOrientation s).val b =
      (by simpa [NativeTwo] using actualStandardNormalPlaneBasis.orientation :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) := by
  rfl

#print axioms actual_sphere_smooth_orientation_value
#print axioms actual_cell_sphere_smooth_orientation_value
#print axioms actual_normal_ball_smooth_orientation_value
end Poincare4D.ActualNativeTubeRoleCoefficient
