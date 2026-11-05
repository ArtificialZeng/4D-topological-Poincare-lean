import NativeTubeRoleThomTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign ActualSheetCoefficients
open ActualNativeOrientationNextSpec ActualSphereHomologyOutwardComparison
abbrev NativeTwo := EuclideanSpace ℝ (Fin 2)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Real coefficient exchange after equality transport into the same physical
ambient tangent fibre. This only supplies the ordered geometric sign leaf. -/
theorem actual_meeting_coefficient_swap
    (f g : C(CleanSphereArcs.SphereTwo,X)) (p q : CleanSphereArcs.SphereTwo)
    (h : f p = g q) : meetingCoefficient f g p q h = meetingCoefficient g f q p h.symm := by
  unfold meetingCoefficient
  rw [secondSheetDerivative_eq_first,secondSheetDerivative_eq_first]
  exact (localSign_swap _ _).symm

/-- Computed ambient/outward coefficient, using both actual sphere source
orientations and the real supplied ambient orientation. -/
def outwardMeetingCoefficient (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (f g : C(CleanSphereArcs.SphereTwo,X)) (p q : CleanSphereArcs.SphereTwo)
    (h : f p = g q) : ℤ :=
  nativeOrientationCorrection oX (f p) *
    outwardChartSign p p (mem_chart_source ActualSphereChartLocalIndex.E p) *
    outwardChartSign q q (mem_chart_source ActualSphereChartLocalIndex.E q) *
    meetingCoefficient f g p q h

theorem actual_outward_meeting_coefficient_swap
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (f g : C(CleanSphereArcs.SphereTwo,X)) (p q : CleanSphereArcs.SphereTwo)
    (h : f p = g q) : outwardMeetingCoefficient oX f g p q h =
      outwardMeetingCoefficient oX g f q p h.symm := by
  unfold outwardMeetingCoefficient
  have hc := congrArg (nativeOrientationCorrection oX) h
  rw [hc,actual_meeting_coefficient_swap]
  ring

variable {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The actual first normal-coordinate row of the first sheet at the SAME hit. -/
def nativeNormalReadingDerivative (u v : CellBoundary 3) : NativeTwo →L[ℝ] NativeTwo :=
  (normalReadCoordinates Q S b v).comp
    (firstSheetDerivative (sliceMap O T a) (sourceSphere u))

/-- True full normal/source determinant dictionary for arbitrary actual hits,
with the genuine normal-ball and inverse-tube Jacobians retained. -/
theorem actual_native_normal_reading_det (u v : CellBoundary 3)
    (h : normalSlice O T a u = normalSlice Q S b v) :
    (sourceJacobianMatrix (nativeNormalReadingDerivative O T Q S a b u v)).det =
      (normalBallMatrix b).det * (tubeAmbientMatrix Q S b v).det *
        (jointMatrix
          (sheetDerivativeMatrix (coordinateDerivative (firstSheetDerivative (sliceMap O T a) (sourceSphere u))))
          (sheetDerivativeMatrix (coordinateDerivative (secondSheetDerivative (sliceMap O T a)
            (sliceMap Q S b) (sourceSphere u) (sourceSphere v) (sourceMeeting u v h))))).det := by
  let A := firstSheetDerivative (sliceMap O T a) (sourceSphere u)
  let B := secondSheetDerivative (sliceMap O T a) (sliceMap Q S b)
    (sourceSphere u) (sourceSphere v) (sourceMeeting u v h)
  let C := (tubeAmbientEquiv Q S b v).toContinuousLinearMap
  have hf : nativeNormalReadingDerivative O T Q S a b u v =
      (normalBallValueDerivative b).toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ NativeTwo NativeTwo).comp
          (productFourEquiv.symm.toContinuousLinearMap.comp
            (C.comp (A.comp (ContinuousLinearMap.id ℝ NativeTwo))))) := by
    unfold nativeNormalReadingDerivative
    rw [normal_read_tube_inverse]
    apply ContinuousLinearMap.ext
    intro z
    change normalBallValueDerivative b _ = normalBallValueDerivative b _
    congr 1
    change ((coordinateTubeDerivativeAt Q S (b,v)).symm (A z)).1 =
      (productFourEquiv.symm (productFourEquiv ((coordinateTubeDerivativeAt Q S (b,v)).symm (A z)))).1
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hf,source_matrix_comp,Matrix.det_mul,
    top_block_det_after_true_vertical A B C (ContinuousLinearMap.id ℝ NativeTwo)
      (actual_second_sheet_vertical u v h),source_matrix_id,Matrix.det_one,mul_one]
  change (normalBallMatrix b).det * ((tubeAmbientMatrix Q S b v).det * _) = _
  ring

#print axioms actual_meeting_coefficient_swap
#print axioms actual_outward_meeting_coefficient_swap
#print axioms actual_native_normal_reading_det
end Poincare4D.ActualNativeTubeRoleCoefficient
