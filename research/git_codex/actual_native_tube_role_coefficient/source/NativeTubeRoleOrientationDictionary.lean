import NativeTubeRoleProductSign
import NativeTubeRolePulledReading

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ManifoldRelativeImmersion ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ} (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)

/-- The computed native correction is the equality sign of the two genuine
smooth orientation fields. Every frame in this identity is the actual
own-point chart or the actual whole-tube differential. -/
theorem actual_native_correction_orientation_dictionary
    (b : NormalBall s) (u : CellBoundary 3) :
    nativeTubeOutwardCorrection oX Q S b u =
      if (actualWholeTubePullbackSmoothOrientation oX Q S).val (b,u) =
        (actualNormalSphereProductSmoothOrientation s).val (b,u) then (1:ℤ) else -1 := by
  let F := tangentOrientationEquiv productFourEquiv.toLinearEquiv
  let op := (actualWholeTubePullbackSmoothOrientation oX Q S).val (b,u)
  let oq := (actualNormalSphereProductSmoothOrientation s).val (b,u)
  have hp := actual_wholeTube_pulled_native_test Q S oX b u
  have hq := actual_product_native_reference_test s b u
  calc
    nativeTubeOutwardCorrection oX Q S b u =
        nativeOrientationTest (F op) standardNativeOrientation *
          nativeOrientationTest (F oq) standardNativeOrientation := by
      rw [hp,hq]
      unfold nativeTubeOutwardCorrection
      ring
    _ = nativeOrientationTest (F op) (F oq) :=
      (native_orientation_test_reference (F op) (F oq)).symm
    _ = if op = oq then (1:ℤ) else -1 := by
      by_cases h : op = oq
      · simp [nativeOrientationTest,h]
      · have hn : F op ≠ F oq := fun he => h (F.injective he)
        simp [nativeOrientationTest,h,hn]

#print axioms actual_native_correction_orientation_dictionary
end Poincare4D.ActualNativeTubeRoleCoefficient
