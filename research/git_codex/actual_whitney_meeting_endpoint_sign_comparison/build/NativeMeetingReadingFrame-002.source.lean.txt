import NativeMeetingNormalCoordinates
import NativeMeetingFrameCoordinates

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

omit [T2Space X] in
/-- Actual source and ambient charts cancel only at the same physical meeting. -/
theorem normal_read_first_vector (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (z : TangentSpace 𝓘(ℝ,E2) u) :
    normalReadCoordinates Q S b v
      (firstSheetDerivative (sliceMap O T a) (sourceSphere u)
        ((chartTangentEquiv 𝓘(ℝ,E2) u) z)) =
      mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)
        (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) u z) := by
  rw [metric_slice_represented_derivative]
  unfold normalReadCoordinates
  rw [←h]
  change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (ambientNormal Q S (normalSlice O T a u)))
    (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)
      ((chartTangentEquiv JFour (normalSlice O T a u)).symm
        ((chartTangentEquiv JFour (normalSlice O T a u))
          (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) u
            ((chartTangentEquiv 𝓘(ℝ,E2) u).symm ((chartTangentEquiv 𝓘(ℝ,E2) u) z)))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- True ordered normal readings on the selected original source frame. -/
def actualReadingFrame (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3) : E2 →L[ℝ] E2 :=
  (normalReadCoordinates Q S b v).comp
    ((firstSheetDerivative (sliceMap O T a) (sourceSphere (γL t))).comp (sourceArcFrame E t))

/-- This is the original endpoint determinant, with its actual arc velocity and
canonical native normal. No independent assigned sign or reselected frame is used. -/
theorem actualReadingFrame_det (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v) :
    (sourceJacobianMatrix (actualReadingFrame E t v)).det=forwardNormalDeterminant E t := by
  rw [source_matrix_det_columns]
  unfold actualReadingFrame
  rw [sourceArcFrame_eq_native]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [nativeArcColumns_first E t,nativeArcColumns_second E t]
  rw [normal_read_first_vector (γL t) v h,normal_read_first_vector (γL t) v h]
  unfold forwardNormalDeterminant canonicalSecondNormalReading
  rw [←same_original_left_arc_velocity A E t,←E.edges.F.left_arc t]
  rfl

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actualReadingFrame_det
