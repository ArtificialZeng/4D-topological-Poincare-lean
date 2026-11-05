import NativeTubeRoleMetricGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign ActualSheetCoefficients
open ActualSphereHomologyOutwardComparison
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Real outward source convention applied to the actual restricted normal
derivative. This is a computed determinant index, not a homology index label. -/
def nativeNormalDetIndex (u v : CellBoundary 3) : ℤ :=
  outwardChartSign (sourceSphere u) (sourceSphere u)
    (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere u)) *
    integerSign (sourceJacobianMatrix (nativeNormalReadingDerivative O T Q S a b u v)).det

/-- Actual all-hit normal/source sign dictionary. The genuine normal-ball
and inverse-tube coordinate factors remain visible; no compatibility is input. -/
theorem actual_native_normal_sign_dictionary (u v : CellBoundary 3)
    (h : normalSlice O T a u = normalSlice Q S b v) :
    nativeNormalDetIndex O T Q S a b u v =
      outwardChartSign (sourceSphere u) (sourceSphere u)
        (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere u)) *
      integerSign (normalBallMatrix b).det * integerSign (tubeAmbientMatrix Q S b v).det *
      meetingCoefficient (sliceMap O T a) (sliceMap Q S b)
        (sourceSphere u) (sourceSphere v) (sourceMeeting u v h) := by
  unfold nativeNormalDetIndex
  rw [actual_native_normal_reading_det O T Q S a b u v h,integerSign_mul,integerSign_mul]
  change _ = _ * integerSign (jointMatrix _ _).det
  ring

#print axioms nativeNormalDetIndex
#print axioms actual_native_normal_sign_dictionary
end Poincare4D.ActualNativeTubeRoleCoefficient
