import NativeMeetingReadingFrame
import NativeMeetingMatrixAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open TransverseSphereIntersections ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualSheetCoefficients ActualIntersectionSign
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualLowerWhitneyRepresentative ActualWhitneyEndpointSignedMeeting PrescribedCornerNormalFrame
open ActualOneCornerLowerCoefficient ActualWholeWhitneyBoundarySection ActualTransverseSphereCornerChart
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- The second sheet really becomes the ordered vertical plane under its own tube inverse. -/
theorem actual_second_sheet_vertical (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v) :
    (tubeAmbientEquiv Q S b v).toContinuousLinearMap.comp
      (secondSheetDerivative (sliceMap O T a) (sliceMap Q S b) (sourceSphere u) (sourceSphere v)
        (sourceMeeting u v h)) =
    productFourEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2) := by
  rw [secondSheetDerivative_eq_first,metric_slice_derivative]
  apply ContinuousLinearMap.ext
  intro z
  change productFourEquiv ((coordinateTubeDerivativeAt Q S (b,v)).symm
    ((coordinateTubeDerivativeAt Q S (b,v)) (0,z)))=productFourEquiv (0,z)
  rw [ContinuousLinearEquiv.symm_apply_apply]

omit [T2Space X] in
/-- Exact normal-reading factorisation, retaining the genuine K correction. -/
theorem actual_reading_frame_factor (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3) :
    actualReadingFrame E t v=
      (normalBallValueDerivative b).toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ E2 E2).comp
          (productFourEquiv.symm.toContinuousLinearMap.comp
            ((tubeAmbientEquiv Q S b v).toContinuousLinearMap.comp
              ((firstSheetDerivative (sliceMap O T a) (sourceSphere (γL t))).comp (sourceArcFrame E t))))) := by
  unfold actualReadingFrame
  rw [normal_read_tube_inverse]
  apply ContinuousLinearMap.ext
  intro z
  change normalBallValueDerivative b _=normalBallValueDerivative b _
  congr 1
  change ((coordinateTubeDerivativeAt Q S (b,v)).symm _).1=
    (productFourEquiv.symm (productFourEquiv ((coordinateTubeDerivativeAt Q S (b,v)).symm _))).1
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Full actual determinant identity at the same original meeting, derived from
its true sheet derivatives, original frame and original normal/tube charts. -/
theorem actual_meeting_determinant_identity (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v) :
    forwardNormalDeterminant E t=
      (normalBallMatrix b).det * (tubeAmbientMatrix Q S b v).det *
        (actualJointMatrix E t v h).det * (sourceArcMatrix E t).det := by
  rw [←actualReadingFrame_det E t v h,actual_reading_frame_factor,source_matrix_comp,Matrix.det_mul]
  rw [top_block_det_after_true_vertical _ _ _ _ (actual_second_sheet_vertical (γL t) v h)]
  change (normalBallMatrix b).det * ((tubeAmbientMatrix Q S b v).det *
      (actualJointMatrix E t v h).det * (sourceArcMatrix E t).det)=_
  ring

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_meeting_determinant_identity
