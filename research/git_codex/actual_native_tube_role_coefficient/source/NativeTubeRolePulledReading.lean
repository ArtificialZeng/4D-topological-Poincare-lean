import NativeTubeRoleProductOrientation
import NativeTubeRoleOrientationTests
import NativeTubeRoleOrientationAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualWhitneyMeetingEndpointSignComparison ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open ActualOrientedPlumbingSigns TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ} (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)

/-- The actual whole-tube differential in the model is its SAME genuine
coordinate tube derivative, using only the two OWN-POINT chart identities. -/
theorem actual_wholeTube_coordinate_differential (w : NormalSphereProduct s) :
    differentialEquivOfBijective NormalProductModel JFour (NormalTubeParallelTransversality.wholeTube Q S)
      (actual_wholeTube_derivative_bijective Q S) w = coordinateTubeDerivativeAt Q S w := by
  apply ContinuousLinearEquiv.ext
  funext z
  change mfderiv NormalProductModel JFour (NormalTubeParallelTransversality.wholeTube Q S) w z =
    coordinateTubeDerivativeAt Q S w z
  rw [←wholeTubeDerivativeAt_eq Q S w]
  unfold wholeTubeDerivativeAt coordinateTubeDerivativeAt
  rw [chartTangentEquiv_eq_model NormalProductModel w,
    chartTangentEquiv_eq_model JFour (NormalTubeParallelTransversality.wholeTube Q S w)]
  rfl

/-- Folding the real whole-tube pullback orientation is exactly the actual
inverse-tube Jacobian image of the given ambient orientation at the SAME point. -/
theorem actual_wholeTube_pulled_fold_value
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (b : NormalBall s) (u : CellBoundary 3) :
    tangentOrientationEquiv productFourEquiv.toLinearEquiv
      ((actualWholeTubePullbackSmoothOrientation oX Q S).val (b,u)) =
      Orientation.map (Fin (Module.finrank ℝ NativeFour)) (tubeAmbientEquiv Q S b u).toLinearEquiv
        ((ambientSmoothOrientation oX).val (normalSlice Q S b u)) := by
  unfold actualWholeTubePullbackSmoothOrientation
  rw [pullbackSmoothOrientation_apply,actual_wholeTube_coordinate_differential Q S (b,u)]
  rw [←tangentOrientationEquiv_trans]
  change tangentOrientationEquiv (tubeAmbientEquiv Q S b u).toLinearEquiv
    ((ambientSmoothOrientation oX).val (normalSlice Q S b u)) = _
  exact tangentOrientationEquiv_self _ _

/-- The pulled-back ambient orientation's actual reference reading retains
both the native ambient correction and genuine C determinant sign. -/
theorem actual_wholeTube_pulled_native_test
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (b : NormalBall s) (u : CellBoundary 3) :
    nativeOrientationTest
      (tangentOrientationEquiv productFourEquiv.toLinearEquiv
        ((actualWholeTubePullbackSmoothOrientation oX Q S).val (b,u))) standardNativeOrientation =
      nativeOrientationCorrection oX (normalSlice Q S b u) * integerSign (tubeAmbientMatrix Q S b u).det := by
  rw [actual_wholeTube_pulled_fold_value Q S oX b u]
  have h := native_orientation_determinant_pushforward
    ((ambientSmoothOrientation oX).val (normalSlice Q S b u)) (tubeAmbientEquiv Q S b u)
  change nativeOrientationCorrection oX (normalSlice Q S b u) *
    integerSign (LinearMap.det (tubeAmbientEquiv Q S b u).toLinearMap) = _ at h
  have hd := actual_ambient_matrix_det_eq (tubeAmbientEquiv Q S b u).toContinuousLinearMap
  change (tubeAmbientMatrix Q S b u).det = LinearMap.det (tubeAmbientEquiv Q S b u).toLinearMap at hd
  rw [←hd] at h
  exact h.symm

#print axioms actual_wholeTube_coordinate_differential
#print axioms actual_wholeTube_pulled_fold_value
#print axioms actual_wholeTube_pulled_native_test
end Poincare4D.ActualNativeTubeRoleCoefficient
